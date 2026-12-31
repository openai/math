module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialTwin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalProgramFast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeWireExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Two-pass detuning schedule

Implementation of `Annual`, `Dock`. Vb2.3 and Ve2.2.
Generate two requests per plate:

* `bare` (auxiliary): computed by the formulas here, including
  bank cross-fades. Handles all settings except tilts.
* `publish` (actual): same at live plates, with tilts chosen
  *using the auxiliary pass*: allow an oracle (`Tuner`) providing
  recipes on `bare`, with bounds guaranteed for live years
  on an auxiliary list (`makeDock`).
  As in Vb, the recipe for a given powered year reacts to
  `bare`, including during easing in/out;
  coherence will hold for computable recipes.

Validity (even on the auxiliary list), settings, shrinkage,
and auxiliary-to-actual comparison verified here. Coherence, the last
piece of validity, will follow conveniently in the execution proof,
which starts at 'Operating the annual schedule' below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.YearPlan

set_option autoImplicit false
noncomputable section
open scoped Ultra.Grow Ultra.UPar

section

open Ultra Param Code Cal Stab
open Ultra.Budget (level)

/-! ## Bank cross-fade weights

Two arms (left / false, right / true) engaging two neighboring bank-years.
For the bank that's writing, simply play the current year at full weight.

* Weights 0 (tilts): taper off first and back on last.
* Weights 1 (shifts / dilations).
* 2: if sum < 1, defocusing.
* 3: interpolate scale and slip.

Here we also prove a useful property easing the coherence proof:
if a tilt weight is nonzero, that arm's *shift* weight is 1,
even on the adjacent plate (same-year).
-/

def year (p : Plate) (b : Bool) : Bool → ℕ :=
  if b = Calendar.bank p.yr then fun _ => p.yr
  else fun | false => p.yr - 1 | true => p.yr + 1

lemma year_bank {p : Plate} (hp : 0 < p.yr) (b i : Bool) :
    Calendar.bank (year p b i) = b := by
  unfold year
  split
  · exact Eq.symm ‹_›
  rename_i h
  have t := Calendar.bank_succ (p.yr - 1)
  rw [Nat.sub_add_cancel hp] at t
  cases i
  · rw [t] at h
    simpa only [Bool.not_not] using (Bool.eq_not_of_ne h).symm
  · rw [Calendar.bank_succ]; exact (Bool.eq_not_of_ne h).symm

lemma year_near (p : Plate) (b i : Bool) :
    year p b i ≤ p.yr + 1 ∧ p.yr ≤ year p b i + 1 := by
  unfold year
  split
  · dsimp; omega
  · cases i <;> dsimp <;> omega

section
variable [Device] [UIdx] (p : Plate) (b : Bool)

def phase (k : ℕ) :=
  if b = Calendar.bank p.yr then (0 : ℝ) else cal.phase p k

def w (k : ℕ) : Bool → ℝ
  | false => 1 - phase p b k
  | true => phase p b (6 - k)

def Q := (phase p b 2 - phase p b 4) / p.yr

def mix {E : Type*} [Add E] [SMul ℝ E] (k : ℕ) (f : ℕ → E) :=
  w p b k false • f (year p b false) + w p b k true • f (year p b true)

lemma phase_lo (k) : 0 ≤ phase p b k := by
  unfold phase; split; exact le_rfl; exact cal.phase_nonneg ..

lemma phase_hi (k) : phase p b k ≤ 1 := by
  unfold phase; split; exact zero_le_one; exact cal.phase_le_one ..

lemma phase_order {k l} (h : k < l) : phase p b k = 1 ∨ phase p b l = 0 := by
  unfold phase; split; exact .inr rfl; exact cal.phase_order _ h

lemma lo (k i) : 0 ≤ w p b k i := by
  cases i
  · exact sub_nonneg.mpr (phase_hi ..)
  · exact phase_lo ..

lemma hi (k i) : w p b k i ≤ 1 := by
  cases i
  · exact sub_le_self _ (phase_lo ..)
  · exact phase_hi ..

lemma sum : w p b 3 false + w p b 3 true = 1 := sub_add_cancel ..

lemma Q_lo : 0 ≤ Q p b := by
  refine div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg _)
  rcases phase_order p b (by decide : 2 < 4) with h | h
  · rw [h]; exact phase_hi ..
  · rw [h]; exact phase_lo ..

lemma Q_hi : Q p b ≤ (p.yr : ℝ)⁻¹ := by
  rw [← one_div]
  exact div_le_div_of_nonneg_right ((sub_le_self _ (phase_lo ..)).trans (phase_hi ..))
    (Nat.cast_nonneg _)

variable {p b} {i : Bool} {k l : ℕ}

lemma priority (h : k < l) (hl : l ≤ 3) (e : w p b k i ≠ 0) : w p b l i = 1 := by
  cases i
  · simp only [w, ne_eq, sub_eq_zero] at e ⊢
    rw [(phase_order p b h).resolve_left (Ne.symm e), sub_zero]
  · exact (phase_order _ _ (show 6 - l < 6 - k by omega)).resolve_right e

lemma exclusive (h : k < 3) (e : w p b k i ≠ 0) : w p b k (!i) = 0 := by
  have t := phase_order p b (show k < 6 - k by omega)
  cases i
  · simp only [w, ne_eq, sub_eq_zero] at e
    exact t.resolve_left (Ne.symm e)
  · exact sub_eq_zero.mpr (t.resolve_right e).symm

lemma focus (e : w p b 1 i ≠ 0) : Q p b = 0 := by
  have a := priority (by decide : 1 < 2) (by decide) e
  have f := exclusive (by decide : 2 < 3) (a.symm ▸ one_ne_zero)
  unfold Q
  cases i <;>
    simp [w, sub_eq_zero] at a f <;>
    rw [a]
  · rw [f, sub_self, zero_div]
  · rw [← f, sub_self, zero_div]

lemma either (p b) : (∃ i, w p b 3 i = 1) ∨ Q p b = (p.yr : ℝ)⁻¹ := by
  refine or_iff_not_imp_left.mpr fun e => ?_
  have zero (i) : w p b 2 i = 0 := by
    by_contra g
    exact e ⟨i, priority (by decide) le_rfl g⟩
  rw [Q, show phase p b 2 = 1 from (sub_eq_zero.mp (zero false)).symm,
    show phase p b 4 = 0 from zero true, sub_zero, one_div]

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

lemma mix_single (hk : k ≤ 3) (a : w p b k i = 1) (f : ℕ → E) :
    mix p b k f = f (year p b i) := by
  have z : w p b k (!i) = 0 := by
    rcases lt_or_eq_of_le hk with h | rfl
    · exact exclusive h (a.symm ▸ one_ne_zero)
    · cases i <;> simp <;> linarith [sum p b]
  cases i <;> simp only [Bool.not_false, Bool.not_true] at z <;> simp [mix, a, z]

lemma dominant (p b) (h : k < 3) : ∃ i, w p b k (!i) = 0 := by
  by_cases e : w p b k false = 0
  · exact ⟨true, e⟩
  · exact ⟨false, exclusive h e⟩

lemma mix_half (a : w p b k (!i) = 0) (f : ℕ → E) :
    mix p b k f = w p b k i • f (year p b i) := by
  cases i <;> simp at a <;> simp [mix, a]

lemma span {y} (h : cal.Span y p.yr p.ix) :
    ∃ i, year p (Calendar.bank y) i = y ∧ w p (Calendar.bank y) 0 i = 1 := by
  rcases h with rfl | ⟨rfl, e⟩ | ⟨h, e⟩
  · exact ⟨false, by simp [year], by simp [w, phase]⟩
  · have a : cal.phase p 6 = 1 := by
      rw [cal.phase_one_iff, e]; exact Nat.mul_le_mul_right _ (by decide)
    have n : Calendar.bank (p.yr + 1) ≠ Calendar.bank p.yr := by
      rw [Calendar.bank_succ]; simp
    exact ⟨true, by rw [year, ite_eq_right n], by simp [w, phase, n, a]⟩
  · have n : Calendar.bank y ≠ Calendar.bank p.yr := by
      rw [← h, Calendar.bank_succ]; simp
    have a := (cal.phase_zero_iff (p := p) (j := 0)).mpr (by omega)
    exact ⟨false, by simp only [year, ite_eq_right n]; omega, by simp [w, phase, n, a]⟩

lemma unit_of_full (e : w p b 0 i = 1) (h : k ≤ 3) : w p b k i = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · exact e
  · exact priority pos h (e.symm ▸ one_ne_zero)

lemma both_span (y b) : ∃ z, Calendar.bank z = b ∧
    cal.Span z y (cal.finalPlate y) ∧ cal.Span z (y + 1) 0 := by
  by_cases e : Calendar.bank y = b
  · exact ⟨y, e, .inl rfl, .inr (.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨_, by rw [Calendar.bank_succ]; exact (Bool.eq_not_of_ne (Ne.symm e)).symm,
      .inr (.inl ⟨rfl, rfl⟩), .inl rfl⟩

lemma mix_seam (y b) (h : k ≤ 3) (f : ℕ → E) :
    mix (cal.last y) b k f = mix (Calendar.first (y + 1)) b k f := by
  obtain ⟨z, rfl, s, t⟩ := both_span y b
  obtain ⟨_, a, w⟩ := span (p := cal.last y) s
  obtain ⟨_, a', w'⟩ := span (p := Calendar.first (y + 1)) t
  rw [mix_single h (unit_of_full w h), mix_single h (unit_of_full w' h), a, a']

lemma Q_span {y} (s : cal.Span y p.yr p.ix) : Q p (Calendar.bank y) = 0 := by
  obtain ⟨_, _, w⟩ := span s
  exact focus ((unit_of_full w (by decide : 1 ≤ 3)).symm ▸ one_ne_zero)

lemma Q_seam (y b) : Q (cal.last y) b = Q (Calendar.first (y + 1)) b := by
  obtain ⟨z, rfl, s, t⟩ := both_span y b
  rw [Q_span s, Q_span t]

lemma adj_shift {q : Plate} (h : cal.Adj p q) (hy : p.yr = q.yr)
    (e : w p b 0 i ≠ 0) : w q b 1 i = 1 := by
  have d {p q : Plate} (a : cal.next p = q) (g : p.yr = q.yr) : p.ix + 1 = q.ix := by
    subst q
    unfold Calendar.next at *
    split
    · rfl
    · rename_i n
      rw [ite_eq_right n] at g
      exact absurd g (Ne.symm (Nat.succ_ne_self _))
  have de : p.ix ≤ q.ix + 1 ∧ q.ix ≤ p.ix + 1 := by
    rcases h with rfl | a | a
    · omega
    · rw [← d a hy]; omega
    · rw [← d a hy.symm]; omega
  cases i
  · simp only [w, phase, ne_eq, sub_eq_zero] at e ⊢
    rw [hy] at e
    split_ifs at e ⊢
    · exact sub_zero _
    · rw [cal.phase_zero_iff.mpr ?_, sub_zero]
      have g := mt cal.phase_one_iff.mpr (Ne.symm e)
      rw [hy] at g
      omega
  · simp only [w, phase] at e ⊢
    rw [hy] at e
    split_ifs at e ⊢
    · exact (e rfl).elim
    have g := mt cal.phase_zero_iff.mpr e
    rw [hy] at g
    exact cal.phase_one_iff.mpr (by omega)

end

/-! ## Requested jet increment -/

def increment (f : Focus) (s : Hb.DKey 3) :=
  if s = 0 then f.shift
  else if s = {0} then f.dil
  else if s = {1} then f.lin
  else if s = 1 ::ₘ {1} ∨ s = 2 ::ₘ {2} then 2 * (f.defocus + f.quad)
  else 0

open Taylor in
lemma increment_spec (f : Focus) (s : Hb.DKey 3) :
    Taylor.coeff f.poly s = Taylor.coeff (Focus.poly { D := f.D, m := f.m }) s + increment f s := by
  let keys : Finset (Hb.DKey 3) := {0, {0}, {1}, 1 ::ₘ {1}, 2 ::ₘ {2}}
  have e : f.poly = fun x =>
      Focus.poly { D := f.D, m := f.m } x + poly keys (increment f) x := by
    funext x
    rw [poly]
    dsimp only [keys]
    iterate 4 rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp +decide only [increment, ite_true, ite_false]
    have sq (i : Fin 3) : mon (i ::ₘ {i}) x = 2⁻¹ * (x i) ^ 2 := by
      simp [mon, fact_cons, pow_two]
    simp only [Focus.poly, rad2, mon_empty, mon_singleton, sq, smul_eq_mul,
      show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
    ring
  rw [e, coeff_add]
  · rw [coeff_poly]
    congr 1
    split
    · rfl
    · rename_i h
      simp only [keys, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      simp only [increment, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, or_self, ite_false]
  · unfold Focus.poly focusBase rad2
    fun_prop
  · exact contDiff_poly.contDiffAt

/-! ## Trial formulas -/

section
variable [UIdx] [Device] [Built] [Program]

def N (p : Plate) (b : Bool) := mix p b 3 (fun y => (cal.slip y : ℝ))
def wave (p : Plate) (b : Bool) := mix p b 3 cal.h

def setting (r : Role) (f : ℕ → Wire → ℝ) (y : ℕ) :=
  match r with
  | .operation a => f y a
  | _ => (0 : ℝ)

def motion (p : Plate) (e : Link) (f : ℕ → Wire → ℝ) :=
  mix p e.src.bank 1 (setting (layout.role e) f)

def lens (p : Plate) (z : Link → ℝ × ℝ) (e : Link) : Focus :=
  let b := e.src.bank
  { Trial.reference e with
    shift := motion p e shift
    dil := motion p e dil
    defocus := Q p b
    lin := wave p b ^ (1 - ι) * (z e).1
    quad := wave p b ^ (1 - 2 * ι) * (z e).2 }

def pin (s : Script) (y : ℕ) := (s.b y : ℝ) ^ 2 / max (y : ℝ) 1

def trial (p : Plate) (z : Link → ℝ × ℝ) : Trial where
  req := {
    h := cal.interp cal.h p
    alpha1 := cal.interp (fun y => Program.script.a y) p
    pin := cal.interp (pin Program.script) p
    slip n := (N p n.bank)⁻¹
    tilt := fun | .jet e s => if e ∈ layout.links then increment (lens p z e) s else 0
  }
  wave := wave p
  N := N p
  Q := Q p
  focus := lens p z
  tilt := z

lemma trial_seam (y : ℕ) (z) :
    trial (cal.last y) z = trial (Calendar.first (y + 1)) z := by
  have n : N (cal.last y) = N (Calendar.first (y + 1)) :=
    funext fun _ => mix_seam _ _ le_rfl _
  have v : wave (cal.last y) = wave (Calendar.first (y + 1)) :=
    funext fun _ => mix_seam _ _ le_rfl _
  have m : motion (cal.last y) = motion (Calendar.first (y + 1)) :=
    funext fun _ => funext fun _ => mix_seam _ _ (by decide : 1 ≤ 3) _
  unfold trial lens
  simp only [n, v, m, funext (Q_seam y), Calendar.interp_last,
    Calendar.interp_first]

public def bare (p : Plate) := trial p 0

variable [Tuner]

def tuned (p : Plate) (e : Link) :=
  mix p e.src.bank 0 (fun y => recipe (bare p) y e)

def raw (p : Plate) := trial p (tuned p)

lemma raw_seam (y : ℕ) : raw (cal.last y) = raw (Calendar.first (y + 1)) := by
  have e : tuned (cal.last y) = tuned (Calendar.first (y + 1)) := by
    funext
    simp only [tuned, bare, trial_seam, mix_seam y _ (Nat.zero_le _)]
  rw [raw, raw, trial_seam, e]

end

/-! ## Admission test and convergence

The internal test `Sound` filters the requests before publishing,
to guarantee every published request valid (`IsLate`) and ensure
the sequence of published requests actually converges.
No effectiveness required: we'll show that on live plates
(i.e., whenever effectiveness matters) the test always passes.
-/

open Filter Topology

lemma interp_near (c : Calendar) {f : ℕ → ℝ} {x r : ℝ} (h : Tendsto f atTop (𝓝 x))
    (hr : 0 < r) : ∀ᶠ y in atTop, ∀ p : Plate, p.yr = y → |c.interp f p - x| < r := by
  have e := h.eventually (Metric.ball_mem_nhds x hr)
  filter_upwards [e, (tendsto_add_atTop_nat 1).eventually e] with y a b p h
  subst y
  exact (convex_ball x r) a b (sub_nonneg.mpr (c.age_le_one p))
    (c.age_nonneg p) (sub_add_cancel ..)

lemma b_bound {f : Firmware} {s : Script} (h : f.Allows s) (y : ℕ) :
    0 ≤ (s.b y : ℝ) ∧ (s.b y : ℝ) ≤ 4 := by
  have e : s.b y ∈ Set.Icc 0 4 :=
    ⟨le_trans (by norm_num) (h.b_bound y).1, (h.b_bound y).2.trans (by norm_num)⟩
  exact_mod_cast e

lemma tends_pin {f : Firmware} {s : Script} (h : f.Allows s) :
    Tendsto (pin s) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds (x := (4 : ℝ) ^ 2) |>.div_atTop
      (tendsto_atTop_mono (fun n => le_max_left _ (1 : ℝ)) tendsto_natCast_atTop_atTop))
    (fun _ => by unfold pin; positivity) (fun y => ?_)
  obtain ⟨a, b⟩ := b_bound h y
  unfold pin
  gcongr

def Wide (y : Hy ℕ) : Prop := ¬ Std TicketLvl y

namespace Wide
variable {y : Hy ℕ} (h : Wide y)
include h

lemma near : NearAt TicketLvl atTop y := by
  intro p hp he
  have hs : Std TicketLvl (fun n => ∀ m ≥ n, p m) := by ustd [hp]
  obtain ⟨n, hn, en⟩ := hs.ev_exists.mp (he.mono eventually_atTop.mp)
  filter_upwards [en, not_std_iff.mp h _ hn] with _ e gt using e y gt.le

lemma huge : Huge TicketLvl ↑y := huge_natCast_iff.mpr h

lemma adj {z : Hy ℕ} (e : Ev (y ≤ z + 1)) : Wide z :=
  fun g => h ((g.map (· + 1)).of_le e)

lemma tiny [Device] [DeviceOK] : Huge TicketLvl (cal.h y)⁻¹ := by
  simp only [Calendar.h, inv_inv]
  intro x hx
  exact h.near (fun n => x < cal.H n) (by ustd [hx, std_cal_H.mono YY_le_TicketLvl])
    (.of_forall (cal.tendsto_H.eventually (eventually_gt_atTop x)))

omit h in
lemma of_half (e : Ev (Y ≤ 2 * y)) : Wide y :=
  fun g => late_Y.not_std ((g.map (2 * ·)).of_le e)

end Wide

lemma half {y : Hy ℕ} (h : LateYear y) : Ev (Y ≤ 2 * y) := by
  have g := h
  obtain ⟨n, hn, e⟩ := g
  filter_upwards [e, h.gt (hn.mono YY_le_TicketLvl)] with _ e g using by omega

section
variable [Device] [Program]

def Sound [UIdx] (p : Plate) (q : Req) : Prop :=
  q.ok Λ (Device.fw.P * Real.log 2) ∧
  (∀ j, |q.tilt j| ≤ 8 / p.yr) ∧
  q.h = cal.interp cal.h p ∧
  q.alpha1 = cal.interp (fun y => Program.script.a y) p ∧
  q.pin = cal.interp (pin Program.script) p

lemma shrinking [UIdx] (hs : Device.fw.Allows Program.script) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in atTop, ∀ p : Plate, p.yr = y → ∀ q, Sound p q → ReqBall r q := by
  have t : Tendsto (fun y : ℕ => (8 : ℝ) / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [interp_near cal cal.tendsto_h hr, interp_near cal hs.lim_a hr,
    interp_near cal (tends_pin hs) hr, t.eventually (gt_mem_nhds hr)] with y a b c d
  rintro p rfl q ⟨ok, kt, h, i, j⟩
  exact ⟨ok, by simpa only [sub_zero, h] using a p rfl, by rw [i]; exact b p rfl,
    by simpa only [sub_zero, j] using c p rfl, fun k => (kt k).trans_lt d⟩

lemma sound_late [DeviceOK] [ProgramOK] {p : Hy Plate} {q : Hy Req} (w : Wide p.yr)
    (s : Ev (Sound p q)) : IsLate q := by
  have ball {r : Hy ℝ} (sr : Std TicketLvl r) (hr : Ev (0 < r)) : Ev (ReqBall r q) := by
    have e : Ev (∀ p' : Plate, p'.yr = p.yr → ∀ q', Sound p' q' → ReqBall r q') := by
      apply w.near (fun y => ∀ p' : Plate, p'.yr = y → ∀ q', Sound p' q' → ReqBall r q')
      · have sl : Std TicketLvl Λ := by upar
        change Std TicketLvl (fun y => ∀ p' : Plate, p'.yr = y → ∀ q', Sound p' q' → ReqBall r q')
        unfold Sound ReqBall
        ustd [sr, sl,
          (show Std YY cal.interp from std_cal.map Calendar.interp).mono YY_le_TicketLvl,
          std_cal_h.mono YY_le_TicketLvl, ProgramOK.std_script.mono YY_le_TicketLvl,
          DeviceOK.std_fw.mono YY_le_TicketLvl]
      · filter_upwards [ProgramOK.allows, hr] with _ hs hr using shrinking hs hr
    filter_upwards [e, s] with _ e s using e p rfl q s
  exact ⟨s.mono (·.1),
    Budget.infinitesimal_level_iff.mpr fun _ sr hr => (ball sr hr).mono (·.2.1),
    Budget.infinitesimal_level_iff.mpr fun _ sr hr => (ball sr hr).mono (·.2.2.1),
    Budget.infinitesimal_level_iff.mpr fun _ sr hr => (ball sr hr).mono (·.2.2.2.1),
    fun _ => Budget.infinitesimal_level_iff.mpr fun _ sr hr =>
      (ball sr hr).mono (·.2.2.2.2 _)⟩

variable [Built] [Tuner]

open Classical in
public def publish [UIdx] (p : Plate) :=
  if Y ≤ 2 * p.yr ∧ Sound p (raw p).req then raw p
  else { (default : Trial) with req := baseReq }

lemma publish_converges [ProgramOK] : Ev (∀ r : ℝ, 0 < r → ∀ᶠ y in atTop,
    ∀ p : Plate, p.yr = y → cal.Valid p → ReqBall r (publish p).req) := by
  filter_upwards [ProgramOK.allows] with _ hs r hr
  filter_upwards [shrinking hs hr] with y e p py _
  unfold publish
  split
  · exact e p py _ ‹_ ∧ _›.2
  · simpa [ReqBall, baseReq, Req.base, Req.ok] using hr

lemma publish_late [DeviceOK] [ProgramOK] (p : Hy Plate) : IsLate (publish p).req := by
  by_cases h : Ev (Y ≤ 2 * p.yr ∧ Sound p (raw p).req)
  · exact Trial.late_congr (sound_late (Wide.of_half h.left) h.right) (h.mono (by
      intro _ h
      rw [publish, ite_eq_left h]))
  · exact Trial.late_congr late_baseReq ((ev_not.mpr h).mono (by
      intro _ h
      rw [publish, ite_eq_right h]))

end

/-! ## Scale estimates

We make the auxiliary list generous (starting before late-years),
so here we need estimates as in `AliveYear` but on a wider range.
-/

open Ultra.Budget

lemma log_shift {x y : Hy ℝ} (e : x ≐[level YY] y)
    (hx : Ev (0 < x)) (hy : Ev (0 < y)) :
    Real.log x⁻¹ - Real.log y⁻¹ ≲[level YY] 1 := by
  refine Bound.trans (.of_abs_le ?_) (show x / y + y / x ≲[level YY] 1 by ugrow [e, hx, hy])
  filter_upwards [hx, hy] with _ hx hy
  rw [Real.log_inv, Real.log_inv, neg_sub_neg, abs_sub_comm]
  apply le_trans _ (le_abs_self _)
  rw [abs_sub_le_iff, ← Real.log_div hx.ne' hy.ne', ← Real.log_div hy.ne' hx.ne']
  exact ⟨(Real.log_le_sub_one_of_pos (div_pos hx hy)).trans
      ((sub_le_self _ zero_le_one).trans (le_add_of_nonneg_right (by positivity))),
    (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans
      ((sub_le_self _ zero_le_one).trans (le_add_of_nonneg_left (by positivity)))⟩

lemma convex [Scale] {a b x u : Hy ℝ} (ex : x ≐[level YY] hh) (eu : u ≐[level YY] hh)
    (hx : Ev (0 ≤ x)) (hu : Ev (0 ≤ u))
    (ha : Ev (0 ≤ a)) (hb : Ev (0 ≤ b)) (e : Ev (a + b = 1)) :
    a * x + b * u ≐[level YY] hh := by
  have s : Ev ((x ≤ a * x + b * u ∧ a * x + b * u ≤ u) ∨
      (u ≤ a * x + b * u ∧ a * x + b * u ≤ x)) := by
    filter_upwards [ha, hb, e] with _ ha hb e
    rcases le_total x u with h | h
    · exact .inl (convex_Icc x u ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ ha hb e)
    · exact .inr (convex_Icc u x ⟨h, le_rfl⟩ ⟨le_rfl, h⟩ ha hb e)
  have n : Ev (0 ≤ a * x + b * u) := by
    filter_upwards [ha, hb, hx, hu] with _ ha hb hx hu
    positivity
  rcases ev_or.mp s with h | h
  · exact ⟨Bound.trans (.of_le n h.right) eu.1, ex.2.trans (.of_le hx h.left)⟩
  · exact ⟨Bound.trans (.of_le n h.right) ex.1, eu.2.trans (.of_le hu h.left)⟩

variable [Device]

lemma wave_pos [UIdx] (p b) : 0 < wave p b :=
  convex_Ioi (0 : ℝ) (cal.h_pos _) (cal.h_pos _) (lo ..) (lo ..) (sum ..)

lemma N_pos [UIdx] (p b) : 0 < N p b :=
  convex_Ioi (0 : ℝ) (Nat.cast_pos.mpr (cal.slip_pos _))
    ((Nat.cast_pos (α := ℝ)).mpr (cal.slip_pos (year p b true)))
    (lo ..) (lo ..) (sum ..)

lemma interp_pos [UIdx] (p) : 0 < cal.interp cal.h p :=
  convex_Ioi (0 : ℝ) (cal.h_pos _) (cal.h_pos _)
    (sub_nonneg.mpr (cal.age_le_one p)) (cal.age_nonneg p) (sub_add_cancel ..)

lemma weight (p : Hy Plate) (b : Hy Bool) (k : Hy ℕ) (i : Hy Bool) :
    w p b k i ≲[level YY] 1 :=
  .of_le (.of_forall (lo ..)) (.of_forall (hi ..))

/-- Also adapted to the auxiliary list. -/
structure Fit [Scale] (y : Hy ℕ) : Prop where
  huge : Huge TicketLvl hh⁻¹
  wide : Wide y
  same : cal.h y ≐[level YY] hh

lemma Wide.fit [DeviceOK] {y : Hy ℕ} (h : Wide y) :
    @Fit _ ⟨cal.h y⟩ y :=
  letI : Scale := ⟨cal.h y⟩
  ⟨h.tiny, h, .rfl, .rfl⟩

namespace Fit

variable [Scale] {y : Hy ℕ}

lemma of_alive [DeviceOK] (h : AliveYear y) : Fit y :=
  ⟨h.huge_ticket, h.late.not_std, h.same⟩

variable (h : Fit y)
include h

lemma ok : Scale.Ok :=
  h.huge.of_level YY_le_TicketLvl

lemma L_diff : cal.L y - L ≲[level YY] 1 := by
  simpa only [Calendar.h, inv_inv] using! log_shift h.same (.of_forall (cal.h_pos y)) h.ok.pos

variable [DeviceOK]

lemma adj {z : Hy ℕ} (e : Ev (z ≤ y + 1 ∧ y ≤ z + 1)) : Fit z :=
  ⟨h.huge, h.wide.adj e.right,
    (AliveYear.h_bound (.const 1) e.right).trans h.same.1,
    h.same.2.trans (AliveYear.h_bound (.const 1) e.left)⟩

lemma same_year : ↑y ≐[level YY] L := by
  let d : Hy ℝ := 256 * cal.b * Real.log 2
  have hs : Std YY d := by unfold d; ustd [std_cal_b]
  have dp : Ev (0 < d) := .of_forall (mul_pos
    (mul_pos (by norm_num) (Nat.cast_pos.mpr cal.b_pos)) (Real.log_pos one_lt_two))
  have f : d * y - L ≲[level YY] 1 := by simpa only [Calendar.L_eq] using h.L_diff
  ugrow [f, dp, hs.level_bound, (hs.map Inv.inv).level_bound, h.ok.one_strict_L]

lemma duration : cal.slip y * cal.P - t * L ≲[level YY] 1 := by
  have e : cal.slip y * cal.P - t * cal.L y ≲[level YY] 1 :=
    Bound.trans (.of_le (.of_forall (sub_nonneg.mpr (cal_slip_time y).1.le))
      (.of_forall (sub_le_iff_le_add'.mpr (cal_slip_time y).2)))
      std_cal_P.level_bound
  have ht : Std YY t := by upar
  simpa only [mul_sub, sub_add_sub_cancel] using e.add (ht.level_bound.mul_left h.L_diff)

end Fit

namespace Fit
variable [Scale] {p : Hy Plate} (h : Fit p.yr)
variable [DeviceOK]
include h

lemma arm (b i : Hy Bool) : Fit (year p b i) :=
  h.adj (.of_forall (year_near ..))

lemma wavelength (b : Hy Bool) : wave p b ≐[level YY] hh :=
  convex (h.arm _ _).same (h.arm _ _).same
    (.of_forall (cal.h_pos _).le) (.of_forall (cal.h_pos _).le)
    (.of_forall (lo ..)) (.of_forall (lo ..)) (.of_forall (sum ..))

lemma wavepow (b : Hy Bool) {a : Hy ℝ} (ha : Std YY a) :
    wave p b ^ a ≐[level YY] hh ^ a :=
  (h.wavelength b).rpow (level_powers _) ha (.of_forall (wave_pos ..)) h.ok.pos

lemma interp : cal.interp cal.h p ≐[level YY] hh :=
  convex h.same (h.adj (.of_forall (by intro; constructor <;> omega))).same
    (.of_forall (cal.h_pos _).le) (.of_forall (cal.h_pos _).le)
    (.of_forall (sub_nonneg.mpr (cal.age_le_one p)))
    (.of_forall (cal.age_nonneg p)) (.of_forall (sub_add_cancel ..))

lemma duration_N (b : Hy Bool) : N p b * cal.P - t * L ≲[level YY] 1 := by
  refine Bound.trans (.of_ev_eq (.of_forall ?_))
    (((weight p b 3 false).mul_left (h.arm b false).duration).add
      ((weight p b 3 true).mul_left (h.arm b true).duration))
  intro
  simp only [N, mix, smul_eq_mul, mul_sub]
  rw [sub_add_sub_comm, ← add_mul _ _ (_ * L), sum, one_mul,
      add_mul, mul_assoc, mul_assoc]

lemma defocus (b : Hy Bool) : Q p b ≺[level YY] 1 := by
  have e : Q p b ≲[level YY] (p.yr : ℝ)⁻¹ :=
    .of_le (.of_forall (Q_lo ..)) (.of_forall (Q_hi ..))
  ugrow [e, h.same_year, h.ok.one_strict_L]

lemma off (b : Hy Bool) :
    Ev ((∃ n : ℕ, N p b = n) ∨ 1 / L ^ 2 < Q p b) := by
  have e : Ev (1 / L ^ 2 < (p.yr : ℝ)⁻¹) := by
    ugrow [h.same_year, h.ok.one_strict_L, h.wide.huge.pos]
  filter_upwards [e] with _ e
  rcases either p b with ⟨i, f⟩ | a
  · exact .inl ⟨_, mix_single le_rfl f _⟩
  · exact .inr (a.symm ▸ e)

lemma den (b : Hy Bool) : Ev (Λ * (N p b * cal.P) ∈ Set.Icc (L / 2) L) := by
  have hs : Std YY Λ := by upar
  have e : Ev (|Λ * (N p b * cal.P - t * L)| < L / 8) := by
    ugrow [hs.level_bound, h.duration_N b, h.ok.one_strict_L, h.ok.L_pos]
  have ht : Ev (0.7 ≤ Λ * t ∧ Λ * t ≤ 0.8) := by upar
  filter_upwards [e, ht, h.ok.L_pos] with _ e g p
  rw [mul_sub, ← mul_assoc Λ t, abs_lt] at e
  constructor
  · linarith only [e.1, p, mul_le_mul_of_nonneg_right g.1 p.le]
  · linarith only [e.2, p, mul_le_mul_of_nonneg_right g.2 p.le]

lemma req_ok [Program] [Built] (z : Hy (Link → ℝ × ℝ)) :
    Ev ((trial p z).req.ok Λ (Device.fw.P * Real.log 2)) := by
  have e : Real.log (cal.interp cal.h p)⁻¹ - L ≲[level YY] 1 :=
    log_shift h.interp (.of_forall (interp_pos p)) h.ok.pos
  have e' : Ev (|Real.log (cal.interp cal.h p)⁻¹ - L| < L / 2) := by
    ugrow [e, h.ok.one_strict_L, h.ok.L_pos]
  have d : Ev (∀ b, Λ * (N p b * cal.P) ∈ Set.Icc (L / 2) L) := ev_forall.mpr h.den
  filter_upwards [e', d, cal_P] with _ e d hp
  rw [abs_lt] at e
  rw [← hp]
  right
  constructor
  · have f := e.1
    rw [Real.log_inv] at f
    exact ⟨interp_pos p, (Real.log_neg_iff (interp_pos p)).mp (by linarith only [e, f])⟩
  intro n
  change (N p n.bank)⁻¹ * Real.log (cal.interp cal.h p)⁻¹ / cal.P ∈ _
  rw [inv_mul_eq_div, div_div]
  have dpos := mul_pos (N_pos p n.bank) cal.P_pos
  rcases d n.bank with ⟨a, b⟩
  exact ⟨(le_div_iff₀ dpos).mpr (by linarith only [b, e]), (div_le_iff₀ dpos).mpr
    (by linarith only [a, e])⟩

end Fit

/-! ## Lens settings -/

public def Full [UIdx] (p : Plate) (y : ℕ) : Prop :=
  ∃ i, year p (Calendar.bank y) i = y ∧ w p (Calendar.bank y) 1 i = 1

lemma span_full [UIdx] {p y} (s : cal.Span y p.yr p.ix) : Full p y :=
  let ⟨i, e, t⟩ := span s
  ⟨i, e, unit_of_full t (by decide)⟩

lemma year_full [UIdx] {p : Plate} {b i} (hp : 0 < p.yr) (e : w p b 1 i = 1) :
    Full p (year p b i) :=
  ⟨i, by rw [year_bank hp]; exact ⟨rfl, e⟩⟩

lemma full_near [UIdx] {p y} (f : Full p y) :
    p.yr ≤ y + 1 ∧ y ≤ p.yr + 1 := by
  obtain ⟨i, r, _⟩ := f
  simpa only [r] using (year_near p (Calendar.bank y) i).symm

variable [Built]

def Window [UIdx] (y : ℕ) :=
  (∀ a ∈ layout.wires, |shift y a| ≤ cal.h y ^ σR) ∧
  (∀ a ∈ layout.wires, |dil y a| ≤ cal.h y ^ (0.8 : ℝ))

lemma Wide.window [DeviceOK] [BuiltOK] [WireOK] {y : Hy ℕ} (h : Wide y) : Ev (Window y) := by
  apply h.near Window
  · apply Std.mono _ YY_le_TicketLvl
    have hs : Std YY σR := by upar
    change Std YY (fun y => Window y)
    unfold Window
    ustd [hs, std_cal_h, BuiltOK.std_shift, BuiltOK.std_layout, BuiltOK.std_dil]
  · have g : Ev (∀ n ≥ Y, Window n) := by
      rw [ev_forall]
      intro n
      rw [ev_imp]
      intro e
      have t := late_Y.mono e
      exact (WireOK.shift_le t).and (WireOK.dil_le t)
    exact g.mono (eventually_atTop.mpr ⟨Y, ·⟩)

lemma motion_spec [UIdx] {p : Plate} {e : Link}
    (v : layout.Valid) (he : e ∈ layout.links)
    (win : ∀ i, Window (year p e.src.bank i))
    (nb : ∀ y a, shift y a = 0 ∨ dil y a = 0) :
    |motion p e shift| ≤ wave p e.src.bank ^ σR ∧
    |motion p e dil| ≤ wave p e.src.bank ^ (0.8 : ℝ) ∧
    (motion p e shift = 0 ∨ motion p e dil = 0) ∧
    (motion p e shift ≠ 0 ∨ motion p e dil ≠ 0 → ∃ a, layout.role e = .operation a) := by
  obtain ⟨i, ei⟩ := dominant p e.src.bank (by decide : 1 < 3)
  unfold motion
  rw [mix_half ei, mix_half ei, smul_eq_mul, smul_eq_mul]
  have wp (a : ℝ) : 0 ≤ wave p e.src.bank ^ a :=
    Real.rpow_nonneg (wave_pos ..).le _
  by_cases z : w p e.src.bank 1 i = 0
  · simp [z, wp]
  by_cases o : ∃ a, layout.role e = .operation a
  · obtain ⟨a, ha⟩ := o
    have m := v.role_spec he
    rw [ha] at m ⊢
    have cap (x : ℝ) : |w p e.src.bank 1 i * x| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg (lo ..)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hi ..)
    rw [wave, mix_single le_rfl (priority (by decide : 1 < 3) le_rfl z)]
    exact ⟨(cap _).trans ((win i).1 _ m.1), (cap _).trans ((win i).2 _ m.1),
      (nb _ a).imp (mul_eq_zero_of_right _) (mul_eq_zero_of_right _), fun _ => ⟨a, rfl⟩⟩
  · have t (f y) : setting (layout.role e) f y = 0 := by
      unfold setting
      split
      · exact (o ⟨_, ‹_›⟩).elim
      · rfl
    simp [t, wp]

structure Settle [Scale] (p : Hy Plate) (z : Hy (Link → ℝ × ℝ)) : Prop where
  fit : Fit p.yr
  tilt (e : Hy Link) : Ev (e ∈ layout.links) → ‖z e‖ ≲[level YY] 1
  role : Ev (∀ e ∈ layout.links, z e ≠ 0 → Trial.tiltable (layout.role e))

namespace Settle

variable [Scale] {p : Hy Plate} {z : Hy (Link → ℝ × ℝ)}

lemma zero (f : Fit p.yr) : Settle p 0 :=
  ⟨f, fun _ _ => by simpa using (show 0 ≲[level YY] 1 by ugrow []), .of_forall (by simp)⟩

variable (h : Settle p z)
include h

variable [DeviceOK]

lemma cap_lin {e : Hy Link} (he : Ev (e ∈ layout.links)) :
    Ev (|(lens p z e).lin| ≤ hh ^ (0.98 : ℝ) ∧ |2 * (lens p z e).quad| ≤ hh ^ (0.98 : ℝ)) := by
  let b : Hy Bool := e.src.bank
  have f : Ev (|(z e).1| ≤ ‖z e‖) := .of_forall (norm_fst_le (z e))
  have g : Ev (|(z e).2| ≤ ‖z e‖) := .of_forall (norm_snd_le (z e))
  have a₁ : Std YY (1 - ι) := by upar
  have a₂ : Std YY (1 - 2 * ι) := by upar
  rw [ev_and]
  simp only [lens]
  constructor
  · ugrow [level_le_sub, h.tilt e he, f, h.fit.wavepow b a₁,
      (h.fit.ok.rpow_lt_rpow a₁ (.const 0.98)).mpr (by upar), h.fit.ok.rpow_pos 0.98]
  · ugrow [level_le_sub, h.tilt e he, g, h.fit.wavepow b a₂,
      (h.fit.ok.rpow_lt_rpow a₂ (.const 0.98)).mpr (by upar), h.fit.ok.rpow_pos 0.98]

variable [Program]

lemma links [BuiltOK] [WireOK] : Ev (∀ e ∈ layout.links, (trial p z).Lens e) := by
  have w : Ev (∀ b i, Window (year p b i)) :=
    ev_forall.mpr fun b => ev_forall.mpr fun i => (h.fit.arm b i).wide.window
  filter_upwards [w, h.role, BuiltOK.valid, BuiltOK.no_both] with _ w role v nb e he
  obtain ⟨s, d, n, o⟩ := motion_spec v he (w _) nb
  refine ⟨rfl, rfl, rfl, s, d, n, o, rfl, rfl, role e he, fun j => ?_⟩
  simp only [trial, he, ite_true]
  exact increment_spec _ _

lemma twist : Ev ((bare p).Twist (trial p z) (hh ^ (0.98 : ℝ))) := by
  have c : Ev (∀ e ∈ layout.links, |(lens p z e).lin| ≤ hh ^ (0.98 : ℝ) ∧
      |2 * (lens p z e).quad| ≤ hh ^ (0.98 : ℝ)) :=
    ev_forall.mpr fun _ => ev_imp.mpr (fun m => h.cap_lin m)
  filter_upwards [c, h.fit.ok.rpow_pos 0.98] with _ c r
  refine ⟨rfl, ?_, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  rintro ⟨e, j⟩
  simp only [bare, trial]
  split
  · obtain ⟨c, d⟩ := c e ‹_›
    simp only [increment, lens, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
    split_ifs
    · simpa only [sub_self, abs_zero] using r.le
    · simpa only [sub_self, abs_zero] using r.le
    · rw [sub_zero]; exact c
    · rw [mul_add, add_sub_cancel_left]; exact d
    · simpa only [sub_self, abs_zero] using r.le
  · simpa only [sub_self, abs_zero] using r.le

variable [BuiltOK] [WireOK]

omit h in
lemma bare_cap (f : Fit p.yr) : Ev (∀ j, |(bare p).req.tilt j| ≤ 2 / p.yr) := by
  have cap {a : Hy ℝ} (ha : Std YY a) (hp : Ev (0 < a)) :
      Ev (∀ b, wave p b ^ a ≤ 2 / p.yr) := by
    rw [ev_forall]
    intro b
    ugrow [level_le_sub, f.same_year, f.wide.huge.pos, f.ok.L_sub,
      f.wavepow b ha, f.ok.strict_rpow ha hp]
  have s := cap (a := σR) (by upar) (by upar)
  have d := cap (.const 0.8) (by upar)
  filter_upwards [s, d, (zero f).links] with _ s d l
  rintro ⟨e, j⟩
  simp only [bare, trial]
  have z : |(0 : ℝ)| ≤ 2 / p.yr := by rw [abs_zero]; positivity
  split
  · have l := l e ‹_›
    simp only [increment, lens, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
    split_ifs
    · exact l.shift.trans (s _)
    · exact l.dil.trans (d _)
    · exact z
    · rw [abs_of_nonneg (mul_nonneg zero_le_two (Q_lo ..)), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (Q_hi ..) zero_le_two
    · exact z
  · exact z

lemma sound : Ev (Sound p (trial p z).req) := by
  have c : Ev (hh ^ (0.98 : ℝ) ≤ 6 / p.yr) := by
    ugrow [level_le_sub, h.fit.same_year, h.fit.wide.huge.pos, h.fit.ok.L_sub,
      h.fit.ok.strict_rpow (.const 0.98) (by upar)]
  filter_upwards [h.fit.req_ok z, h.twist, bare_cap h.fit, c] with _ ok t g c
  refine ⟨ok, fun j => ?_, rfl, rfl, rfl⟩
  rw [← sub_add_cancel ((trial p z).req.tilt j) ((bare p).req.tilt j)]
  apply (abs_add_le ..).trans
  exact (add_le_add ((t.diff j).trans c) (g j)).trans (by rw [← add_div]; norm_num)

variable [ProgramOK]

lemma live : Trial.Live (trial p z) :=
  ⟨h.fit.ok, h.fit.huge, sound_late h.fit.wide h.sound,
    .of_forall (interp_pos p), h.fit.interp, fun _ => .of_forall (wave_pos ..), h.fit.wavelength,
    fun _ => .of_forall (N_pos ..), h.fit.duration_N, .of_forall (fun _ => rfl),
    h.fit.defocus, fun _ => .of_forall (Q_lo ..), h.fit.off,
    fun m => h.tilt _ m, h.links⟩

end Settle

lemma settle_bare [DeviceOK] [Scale] {p : Hy Plate} (hp : AlivePlate p) : Settle p 0 :=
  .zero (.of_alive hp.year)

variable [Program]

lemma bare_idle (p : Hy Plate) : Trial.Idle (bare p) := .of_forall rfl

section
variable [Tuner]

lemma seam [UIdx] {p q} (hp : cal.Valid p) (hq : cal.Valid q)
    (a : cal.Adj p q) (e : p.yr ≠ q.yr) :
    bare p = bare q ∧ raw p = raw q := by
  have step {p : Plate} (h : cal.Valid p) (e : p.yr ≠ (cal.next p).yr) :
      bare p = bare (cal.next p) ∧ raw p = raw (cal.next p) := by
    unfold Calendar.next at e
    split at e
    · exact (e rfl).elim
    rename_i g
    have t : p = cal.last p.yr := Plate.ext rfl (le_antisymm h (not_lt.mp g))
    rw [t, Calendar.next_last]
    exact ⟨trial_seam _ 0, raw_seam _⟩
  rcases a with rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact step hp e
  · exact ⟨(step hq e.symm).1.symm, (step hq e.symm).2.symm⟩

/-- Remaining same-year coherence task. -/
def Coherent :=
  ∀ [Scale] {p q : Hy Plate}, AlivePlate p → AlivePlate q →
    Ev (cal.Adj p q) → Ev (p.yr = q.yr) →
    Trial.Close (bare p) (bare q) ∧ Trial.Close (raw p) (raw q)

lemma extend (h : Coherent) [Scale] {p q : Hy Plate}
    (hp : AlivePlate p) (hq : AlivePlate q) (a : Ev (cal.Adj p q)) :
    Trial.Close (bare p) (bare q) ∧ Trial.Close (raw p) (raw q) := by
  by_cases e : Ev (p.yr = q.yr)
  · exact h hp hq a e
  obtain ⟨c, d⟩ := h hp hp (.of_forall (cal.adj_refl p)) (.of_forall rfl)
  have t : Ev (bare p = bare q ∧ raw p = raw q) := by
    filter_upwards [hp.valid, hq.valid, a, ev_not.mpr e] with _ hp hq a e using seam hp hq a e
  exact ⟨c.congr (.of_forall rfl) t.left, d.congr (.of_forall rfl) t.right⟩

end

variable [DeviceOK]
variable [ProgramOK] [BuiltOK] [WireOK]

lemma Settle.on [Scale] {p : Hy Plate} {z : Hy (Link → ℝ × ℝ)}
    (h : Settle p z) {y : Hy ℕ} (f : Ev (Full p y)) :
    Trial.On (trial p z) y := by
  refine ⟨h.live, ?_, ?_, ?_, ?_⟩ <;>
    filter_upwards [f] with _ f <;>
    obtain ⟨i, r, t⟩ := f
  · simp only [trial, wave]
    rw [mix_single le_rfl (priority (by decide : 1 < 3) le_rfl (t.symm ▸ one_ne_zero)), r]
  · simp only [trial, N]
    rw [mix_single le_rfl (priority (by decide : 1 < 3) le_rfl (t.symm ▸ one_ne_zero)), r]
  · exact focus (t.symm ▸ one_ne_zero)
  · intro e _ b a o
    simp only [trial, lens, motion, b, o, mix_single (by decide : 1 ≤ 3) t, r]
    exact ⟨rfl, rfl⟩

/-! ## Starting list and publication

Whitelist on the auxiliary list whenever the shifts are at full power
for that year. Thus on a live plate any recipe read at positive weight
is covered by `TunerOK` (see `tune_cap`).
-/

@[instance_reducible, expose] public def makeDock : Dock where
  listed t y := Y ≤ 2 * y ∧ ∃ p, bare p = t ∧ Full p y

attribute [local instance] makeDock

public theorem makeDockOK : DockOK where
  mem t y m := by
    change Ev (Y ≤ 2 * y ∧ ∃ p, bare p = t ∧ Full p y) at m
    let : Scale := ⟨cal.h y⟩
    obtain ⟨p, e⟩ := ev_exists.mp m.right
    have f := (Wide.of_half m.left).fit.adj (e.right.mono full_near)
    exact ⟨(bare_idle p).congr e.left,
      ((Settle.zero f).on e.right).congr e.left (.of_forall rfl)⟩

section
variable [Scale] {p : Hy Plate} (hp : AlivePlate p)
include hp

lemma records {y : Hy ℕ} (f : Ev (Full p y)) :
    AliveYear y ∧ Trial.On (bare p) y ∧ Ev (listed (bare p) y) := by
  have g := hp.year.year_adj (f.mono full_near)
  refine ⟨g, (settle_bare hp).on f, ?_⟩
  filter_upwards [half g.late, f] with _ h f using ⟨h, _, rfl, f⟩

variable [Tuner] [TunerOK]

lemma tune_cap {e : Hy Link} (m : Ev (e ∈ layout.links)) :
    ‖tuned p e‖ ≲[level YY] 1 ∧
      Ev (tuned p e ≠ 0 → Trial.tiltable (layout.role e)) := by
  let b : Hy Bool := e.src.bank
  have ex : Ev (∃ i, w p b 0 (!i) = 0) := .of_forall (dominant p b (by decide))
  obtain ⟨i, r⟩ := ev_exists.mp ex
  let y : Hy ℕ := year p b i
  have t : Ev (tuned p e = w p b 0 i • recipe (bare p) y e) :=
    r.mono (fun z => mix_half z _)
  by_cases z : Ev (w p b 0 i = 0)
  · have e' : Ev (tuned p e = 0) := by
      filter_upwards [t, z] with _ t z
      rw [t, z, zero_smul]
    exact ⟨.of_abs_le (e'.mono (by intro _ a; simp [a])),
      e'.mono (fun a n => (n a).elim)⟩
  have f : Ev (Full p y) := by
    filter_upwards [hp.year.pos, ev_not.mpr z] with _ h z
    exact year_full h (priority (by decide : 0 < 1) (by decide) z)
  obtain ⟨a, o, l⟩ := records hp f
  obtain ⟨d, r⟩ := TunerOK.tilt (bare_idle p) o a l e
    (m.and (hp.year.pos.mono (fun h => (year_bank h b i).symm)))
  constructor
  · refine Bound.trans (.of_ev_eq ?_) ((weight p b 0 i).mul_left d)
    filter_upwards [t] with _ t
    rw [t, norm_smul, Real.norm_of_nonneg (lo ..)]
  · filter_upwards [t, r] with _ t r n
    exact r (fun h => n (by rw [t, h, smul_zero]))

lemma settle : Settle p (tuned p) :=
  ⟨.of_alive hp.year, fun _ m => (tune_cap hp m).1,
    ev_forall.mpr (fun _ => ev_imp.mpr fun m => (tune_cap hp m).2)⟩

lemma success : Ev (raw p = publish p) := by
  filter_upwards [half hp.year.late, (settle hp).sound] with _ h s
  rw [publish, ite_eq_left (show Y ≤ _ ∧ Sound p (raw p).req from ⟨h, s⟩)]

end

variable [Tuner] [TunerOK]

@[instance_reducible, expose] public def makeAnnual : Annual := ⟨bare, publish⟩
attribute [local instance] makeAnnual

public theorem makeAnnualTuned : AnnualTuned where
  dock := by
    intro _ p hp y f
    exact (records hp (f.mono span_full)).2.2
  recipe := by
    intro _ p hp y f
    change Ev (∀ e ∈ layout.links, _ → (publish p).tilt e = recipe (bare p) y e)
    filter_upwards [success hp, f] with _ h f e _ b
    rw [← h]
    simp only [raw, trial, tuned]
    obtain ⟨i, r, t⟩ := span f
    rw [b, mix_single (by decide : 0 ≤ 3) t, r]

theorem annualOK (h : Coherent) : AnnualOK where
  late := publish_late
  shrink := publish_converges
  live hp := (settle hp).live.congr (success hp)
  aux_live hp := (settle_bare hp).live
  idle _ := bare_idle _
  aux_near := by
    intro _ p hp
    filter_upwards [(settle hp).twist, success hp] with _ t e
    change (bare p).Twist (publish p) _
    rw [← e]
    exact t
  h hp := (success hp).mono (fun e => congrArg (·.req.h) e.symm)
  alpha1 hp := (success hp).mono (fun e => congrArg (·.req.alpha1) e.symm)
  pin hp := (success hp).mono (fun e => congrArg (·.req.pin) e.symm)
  on := by
    intro _ p hp y f
    exact ((settle hp).on (f.mono span_full)).congr (success hp) (.of_forall rfl)
  aux_on := by
    intro _ p hp y f
    exact (settle_bare hp).on (f.mono span_full)
  close hp hq a := (extend h hp hq a).2.congr (success hp) (success hq)
  aux_close hp hq a := (extend h hp hq a).1

end

/-!
## Operating the annual schedule

Execute both passes in FEAS for `PlateHere` workload. Prove coherence
of each across adjacent plates via the same execution proof.

One subtlety: the tuner is not promised anything off the years where
the shifts have full weight. The ramp might assign a tiny but positive
*tilt* weight, so rather than say that we can tell this from knowing
weights to high precision, we include selectors (see below). For
calendar execution these are available from the exact stage data; for
coherence we give a common selector for the two plates in question.

See Vb2.3, Ve2.2, Vn–Vo.
-/

section
open scoped FilterAll
open Ultra Feas Param Code Cal Stab

variable [Device]

/-! ## Information about the plate -/

section
variable [Session]

structure Stance (W : Work) (p : Var Plate) : Prop where
  yr : YearHere W p.yr
  valid : Here W (cal.Valid p)
  stages (j : ℕ) (k : Precision) : Comp (plan k) W (cal.phase p j)
  selector (b : Hy Bool) (i : Bool) :
    ∃ r : Var Prop, Flag model W r ∧
      Here W (r → w p b 1 i = 1) ∧
      Here W (¬r → w p b 0 i = 0)

variable {W : Work} {p : Var Plate}

lemma writing {y : Var ℕ} (h : YearHere W y) (b : Hy Bool) :
    Flag model W (b = Calendar.bank y) := by
  obtain ⟨c, e⟩ := exists_constant b
  exact (h.bank c).congr (here_all by dsimp only; rw [¡e, eq_comm])

variable [DeviceOK]

lemma plate (hp : PlateHere W p) : Stance W p := by
  refine ⟨hp.year, hp.valid, fun j _ => hp.phase (.const j), fun b i => ?_⟩
  have e (j : ℕ) : ExactRat model W (phase p b j) :=
    .ite (writing hp.year b) .zero (hp.exact_phase (.const j))
  have x : ExactRat model W (w p b 0 i) := by
    cases i
    · exact .sub .one (e 0)
    · exact e 6
  exact ⟨_, (x.eq .zero).not,
    .of_all (priority (by decide) (by decide)),
    .of_all not_not.mp⟩

namespace Stance
variable (h : Stance W p)
include h

lemma arm (b : Hy Bool) (i : Bool) : YearHere W (year p b i) := by
  apply YearHere.branch (writing h.yr b)
  · exact (h.yr.mono (.cut _)).congr (here_all by dsimp only; rw [year, ite_eq_left ¿(here_cut _)])
  · cases i
    · exact (h.yr.prev.mono (.cut _)).congr
        (here_all by dsimp only; rw [year, ite_eq_right ¿(here_cut _)])
    · exact (h.yr.next.mono (.cut _)).congr
        (here_all by dsimp only; rw [year, ite_eq_right ¿(here_cut _)])

omit [DeviceOK] in
lemma alive [Point] (a : Active W) : AlivePlate p := ⟨h.yr.alive a, h.valid.ev a⟩

variable {k : Precision}

omit [DeviceOK] in
lemma phaseC (b : Hy Bool) (j : ℕ) : Comp (plan k) W (phase p b j) :=
  .ite (writing h.yr b) .zero (h.stages j k)

omit [DeviceOK] in
lemma weightC (b : Hy Bool) (j : ℕ) (i : Bool) : Comp (plan k) W (w p b j i) := by
  cases i
  · exact .sub .one (h.phaseC b j)
  · exact h.phaseC b _

lemma Qc (b : Hy Bool) : Comp (plan k) W (Q p b) :=
  ((h.phaseC b 2).sub (h.phaseC b 4)).div h.yr.comp (fun a =>
    .of_le (.of_forall zero_le_one)
      ((h.yr.alive a).pos.mono fun hy => by exact_mod_cast hy))

lemma mixC (b : Hy Bool) (j : ℕ) (f : Hy (ℕ → ℝ))
    (c : ∀ {y : Var ℕ}, YearHere W y → Comp (plan k) W (f y)) :
    Comp (plan k) W (mix p b j f) :=
  ((h.weightC b j false).mul (c (h.arm b false))).add ((h.weightC b j true).mul (c (h.arm b true)))

lemma Nc (b : Hy Bool) : Comp (plan k) W (N p b) :=
  h.mixC b 3 _ (fun hy => hy.slip)

lemma waveC (b : Hy Bool) : Comp (plan k) W (wave p b) :=
  h.mixC b 3 _ (fun hy => hy.wavelength)

lemma interpC (f : Hy (ℕ → ℝ)) (c : ∀ {y : Var ℕ}, YearHere W y → Comp (plan k) W (f y)) :
    Comp (plan k) W (cal.interp f p) :=
  ((Comp.one.sub (h.stages 7 k)).mul (c h.yr)).add ((h.stages 7 k).mul (c h.yr.next))

section
omit h

lemma room {y : Var ℕ} (hy : YearHere W y) (d : Hy ℕ) (sd : Std YY d) :
    Safe model W (2 ^ ((y + d) ^ d)) := by
  have t := sd.mono YY_le_TicketLvl
  refine safe_two_pow ((hy.safe.add (.std t)).pow t) (fun a => ?_)
  simp only [Nat.cast_pow, Nat.cast_add]
  exact sub_powers sd ((hy.bound a).add
    (((sd.map fun d => (d : ℝ)).level_bound).mono level_le_sub))

variable [Program] [ProgramOK] [ProgramFast]

lemma aC {y : Var ℕ} (hy : YearHere W y) : Comp (plan k) W (E := ℝ) (Program.script.a y) := by
  have s := ProgramOK.std_script.map Script.a
  refine (hy.safe.fast YY_le_TicketLvl (room hy) s ProgramFast.a).computes fun _ => ?_
  have e : Ev ((Device.fw.lo : ℝ) ≤ Program.script.a y ∧
      (Program.script.a y : ℝ) ≤ Device.fw.hi) := by
    filter_upwards [ProgramOK.allows] with i h
    exact_mod_cast h.a_bound y
  ugrow [e, (DeviceOK.std_fw.map fun d => (d.lo : ℝ)).level_bound,
    (DeviceOK.std_fw.map fun d => (d.hi : ℝ)).level_bound, level_le_sub, k.sub_le]

lemma pinC {y : Var ℕ} (hy : YearHere W y) : Comp (plan k) W (pin Program.script y) := by
  have s := ProgramOK.std_script.map Script.b
  have c : Comp (plan k) W (E := ℝ) (Program.script.b y) := by
    refine (hy.safe.fast YY_le_TicketLvl (room hy) s ProgramFast.b).computes fun _ => ?_
    ugrow [ProgramOK.allows.mono (fun g => b_bound g y)]
  exact (c.pow 2).div (hy.comp.max .one)
    fun _ => .of_le (.of_forall zero_le_one) (.of_forall (le_max_right _ _))

end

lemma power (b : Hy Bool) {a : Hy ℝ} (s : Std ReaderLvl a) (c : Comp (plan k) W a) :
    Comp (plan k) W (wave p b ^ a) := by
  refine (h.waveC b).rpow c (.of_all (wave_pos _ _)) (fun g => ?_) (fun g => ?_)
  · ugrow [(Fit.of_alive (h.yr.alive g)).wavelength b, level_le_sub, k.sub_le, k.hh_same]
  · ugrow [(Fit.of_alive (h.yr.alive g)).wavepow b (s.mono (by decide)), level_le_sub, k.sub_le,
      k.hh_rpow (s.mono k.min)]

omit h [Device] [DeviceOK] in
lemma iotaC : Comp (plan k) W ι :=
  (Comp.nat_std (show Std TicketLvl D by upar)).inv
    (fun _ => .of_le (.of_forall zero_le_one) (by upar))

/-! ## Computing each jet slot -/

omit h [Device] [DeviceOK] in
lemma settingC {r : Hy Role} (s : Std YY r) (f : Hy (ℕ → Wire → ℝ)) (y : Var ℕ)
    (c : ∀ a : Hy Wire, Std YY a → Comp (plan k) W (f y a)) :
    Comp (plan k) W (setting r f y) := by
  by_cases t : Ev (∃ a, r = .operation a)
  · obtain ⟨a, sa, e⟩ := (s.map (fun r a => r = .operation a)).ev_exists.mp t
    exact (c a sa).congr (here_all by dsimp only; rw [¡e]; rfl)
  · rw [← ev_not] at t
    exact Comp.zero.congr (here_all by
      dsimp only [setting]
      split
      · exact False.elim ((¡t) ⟨_, by assumption⟩)
      all_goals rfl)

variable [Built] [BuiltOK] {e : Hy Link}

lemma motionC (m : Ev (e ∈ layout.links)) (f : Hy (ℕ → Wire → ℝ))
    (c : ∀ {y : Var ℕ}, YearHere W y → ∀ {a : Hy Wire}, Std YY a → Comp (plan k) W (f y a)) :
    Comp (plan k) W (motion p e f) :=
  h.mixC e.src.bank 1 (setting (layout.role e) f)
    (fun hy => settingC (BuiltOK.std_layout.map₂ (std_link m) _) _ _ (fun _ => c hy))

variable [WireExec]
variable {z : Var (Link → ℝ × ℝ)}

lemma slot (m : Ev (e ∈ layout.links)) (c : Comp (plan k) W (z e)) (s : Hy (Hb.DKey 3)) :
    Comp (plan k) W (increment (lens p z e) s) := by
  have l : Comp (plan k) W (lens p z e).lin :=
    (h.power e.src.bank (a := 1 - ι) (by upar) (.sub .one iotaC)).mul c.fst
  have q : Comp (plan k) W (lens p z e).quad :=
    (h.power e.src.bank (a := 1 - 2 * ι) (by upar) (.sub .one (.mul .ofNat iotaC))).mul c.snd
  refine .ite (.fixed _) (h.motionC m shift WireExec.shift) ?_
  refine .ite (.fixed _) (h.motionC m dil WireExec.dil) ?_
  exact .ite (.fixed _) l (.ite (.fixed _) (.mul .ofNat ((h.Qc e.src.bank).add q)) .zero)

variable [Program]

lemma jetC (c : ∀ {e : Hy Link}, Ev (e ∈ layout.links) → Comp (plan k) W (z e))
    (j : Hy Hb.TiltKey) : Comp (plan k) W ((trial p z).req.tilt j) := by
  obtain ⟨e, s, rfl⟩ : ∃ (e : Hy Link) (s : Hy (Hb.DKey 3)), @j = (fun [UIdx] => .jet e s) := by
    exact ⟨(match j with | .jet e _ => e), (match j with | .jet _ s => s), rfl⟩
  by_cases m : Ev (e ∈ layout.links)
  · exact (h.slot m (c m) s).congr (here_all (ite_eq_left ¡m).symm)
  · rw [← ev_not] at m
    exact Comp.zero.congr (here_all (ite_eq_right ¡m).symm)

/-! ## Feasibility -/

variable [ProgramOK] [ProgramFast] (en : k.Enabled)
include en

lemma feasible (v : ∀ [Point], Active W → Trial.Live (trial p z))
    (c : ∀ {e : Hy Link}, Ev (e ∈ layout.links) → Comp (plan k) W (z e)) :
    Trial.Feasible k W (trial p z) where
  live := v
  req := {
    enabled := en
    tiny a := (v a).tiny
    positive a := (v a).h_pos
    big a := (v a).big
    wide a := (v a).wide
    h := h.interpC cal.h (fun hy => hy.wavelength)
    alpha1 := h.interpC (fun y => Program.script.a y) aC
    pin := h.interpC (pin Program.script) pinC
    slip n := (h.Nc n.bank).inv (fun a => (((v a).costs .high).N n.bank).2)
    tilt := h.jetC c
  }
  wave := h.waveC
  N := h.Nc
  Q := h.Qc
  shift m := h.motionC m shift WireExec.shift
  dil m := h.motionC m dil WireExec.dil
  tilt := c

variable [WireOK]

lemma aux : Trial.Feasible k W (bare p) :=
  h.feasible en (fun a => (settle_bare (h.alive a)).live) (fun _ => .zero)

attribute [local instance] makeDock
variable [Tuner] [TunerExec]

lemma recipeC (m : Ev (e ∈ layout.links)) (i : Bool) :
    Comp (plan k) W
      (w p e.src.bank 0 i • recipe (bare p) (year p e.src.bank i) e) := by
  obtain ⟨r, d, hr, hn⟩ := h.selector e.src.bank i
  have bank : Here W (e.src.bank = Calendar.bank (year p e.src.bank i)) :=
    h.yr.pos.map (fun hp => (year_bank hp _ _).symm)
  have full : Here (cut W r) (Full p (year p e.src.bank i)) := by
    apply Here.of
    intro _ a
    have g : Active W := a.up (Ref.cut (M := model) _)
    filter_upwards [h.yr.pos.ev g, hr.ev g, (here_cut r).ev a]
      with _ hp hr hr' using year_full hp (hr hr')
  have elig [Point] (a : Active (cut W r)) :=
    records (h.alive (a.up (Ref.cut (M := model) _))) (full.ev a)
  apply Comp.branch (P := plan k) d
  · refine ((h.weightC (k := k) e.src.bank 0 i).mono (.cut _)).smul ?_
    exact TunerExec.tilt ((h.aux en).mono (.cut _)) ((h.arm e.src.bank i).mono (.cut _))
      (fun a => ⟨bare_idle _, (elig a).2.1⟩) (.of fun a => (elig a).2.2) m
      (bank.mono (Ref.cut (M := model) _))
  · exact Comp.zero.congr (here_all by
      dsimp only
      rw [(¿(hn.mono (Ref.cut (M := model) _))) ¿(here_cut _), zero_smul])

variable [TunerOK]

lemma tuned_run : Trial.Feasible k W (raw p) :=
  h.feasible en (fun a => (settle (h.alive a)).live)
    (fun m => (h.recipeC en m false).add (h.recipeC en m true))

lemma run : Trial.Feasible k W (publish p) :=
  (h.tuned_run en).congr (.of fun a => success (h.alive a))

end Stance
end

variable [DeviceOK]

/-! ## Comparing two plates of the same year -/

omit [DeviceOK] in
lemma gap [UIdx] {p q} (a : cal.Adj p q) (e : p.yr = q.yr) (j : ℕ) :
    |cal.phase p j - cal.phase q j| ≤ (cal.divisions p.yr : ℝ)⁻¹ := by
  have g {p} (e : p.yr = (cal.next p).yr) : p.ix < cal.finalPlate p.yr := by
    by_contra n
    rw [Calendar.next, ite_eq_right n] at e
    exact Nat.ne_of_lt (Nat.lt_succ_self _) e
  rcases a with (rfl | rfl | rfl)
  · rw [sub_self, abs_zero]; positivity
  · rw [abs_sub_comm]
    exact cal.phase_gap (g e) _
  · rw [e]
    exact cal.phase_gap (g e.symm) _

omit [DeviceOK] in
lemma off [UIdx] {p : Bool → Plate} (a : cal.Adj (p false) (p true))
    (e : (p false).yr = (p true).yr) {b i} (n : ¬∀ c, w (p c) b 1 i = 1) (s : Bool) :
    w (p s) b 0 i = 0 := by
  by_contra h
  apply n
  intro c
  cases s <;> cases c
  · exact adj_shift (.inl rfl) rfl h
  · exact adj_shift a e h
  · exact adj_shift a.symm e.symm h
  · exact adj_shift (.inl rfl) rfl h

section
variable [Scale]

lemma pair (p : Hy (Bool → Plate)) (hp : AlivePlate (p false)) (hq : AlivePlate (p true))
    (a : Ev (cal.Adj (p false) (p true))) (e : Ev ((p false).yr = (p true).yr)) :
    letI := Session.twin hp.year.huge_ticket; Stance blank (p side) := by
  let := Session.twin hp.year.huge_ticket
  refine ⟨hp.year.yearHere.congr ?_, .of (fun _ => (hp.atSide (p := p) hq).valid),
    fun j k => ?_, fun b i => ?_⟩
  · exact here_all by
      have eq := (¡e)
      dsimp only
      cases side
      · rfl
      · exact eq
  · have b {B : Budget} (s : Hy Bool) : cal.phase (p s) j ≲[B] 1 :=
      .of_le (.of_forall (cal.phase_nonneg ..)) (.of_forall (cal.phase_le_one ..))
    have d : Ev (|cal.phase (p false) j - cal.phase (p true) j| ≤
        (cal.divisions (p false).yr : ℝ)⁻¹) := by
      filter_upwards [a, e] with _ a e using gap a e j
    refine (twin_put_real hp.year.huge_ticket (fun s => cal.phase (p s) j) (b _) ?_).demote_real
      k (fun _ => b side)
    ugrow [d, hp.year.inv_divisions]
  · exact ⟨_, .fixed (∀ c, w (p c) b 1 i = 1), .of_all (fun h => h side),
      here_all fun n => off ¡a ¡e n side⟩

omit [DeviceOK] in
lemma get [Built] [Program] (h : Huge TicketLvl hh⁻¹) (t : Hy (Bool → Trial))
    (c : letI := Session.twin h; Trial.Feasible .high blank (t side)) :
    Trial.Close (t false) (t true) := by
  let := Session.twin h
  exact {
    h := twin_get_real h (fun b => (t b).req.h) c.req.h
    alpha1 := twin_get_real h (fun b => (t b).req.alpha1) c.req.alpha1
    pin := twin_get_real h (fun b => (t b).req.pin) c.req.pin
    slip n := twin_get_real h (fun b => (t b).req.slip n) (c.req.slip n)
    reqTilt i := twin_get_real h (fun b => (t b).req.tilt i) (c.req.tilt i)
    wave u := twin_get_real h (fun b => (t b).wave u) (c.wave u)
    N u := twin_get_real h (fun b => (t b).N u) (c.N u)
    Q u := twin_get_real h (fun b => (t b).Q u) (c.Q u)
    shift {e} m := twin_get_real h (fun b => ((t b).focus e).shift) (c.shift m)
    dil {e} m := twin_get_real h (fun b => ((t b).focus e).dil) (c.dil m)
    tilt {e} m := twin_get h (fun b => (t b).tilt e) (c.tilt m) }

end

attribute [local instance] makeDock makeAnnual
variable [Program] [ProgramOK] [ProgramFast] [Built] [BuiltOK] [WireOK] [WireExec]
  [Tuner] [TunerOK] [TunerExec]

lemma coherent : Coherent := by
  intro _ p q hp hq a e
  let v : Hy (Bool → Plate) := fun | false => p | true => q
  let h := hp.year.huge_ticket
  let := Session.twin h
  have en : Precision.high.Enabled := fun _ => Session.twin_full h
  have s := pair v hp hq a e
  exact ⟨get h (fun b => bare (v b)) (s.aux en), get h (fun b => raw (v b)) (s.tuned_run en)⟩

public theorem makeAnnualOK : AnnualOK := annualOK coherent

public theorem makeAnnualExec : AnnualExec where
  feasible s _ en := (plate s).run en
  feasible_aux s _ en := (plate s).aux en

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.YearPlan.makeDock SmoothBranching.CPU.YearPlan.makeDockOK
  SmoothBranching.CPU.YearPlan.makeAnnual SmoothBranching.CPU.YearPlan.makeAnnualTuned
  SmoothBranching.CPU.YearPlan.makeAnnualOK SmoothBranching.CPU.YearPlan.makeAnnualExec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.YearPlan
