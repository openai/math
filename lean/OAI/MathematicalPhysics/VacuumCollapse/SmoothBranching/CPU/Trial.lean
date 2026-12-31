module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeBuilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeCalendarAlive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUPathsLensLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Trial tickets: contract

Realization of Vb2.3, Vb3.2, Ve2.2 and interfaces for
the station factory. Facts about what the
station factory does (actual solvability, comparison estimates,
convergence etc.) are separate. When applying those facts:

* current request → `(actual p).req`, ticket → `ticket p`;
* `hp : AlivePlate p` gives `hp.live`, hence `hp.live.late` and `hp.live.tiny`;
* `hp.close ...` (and the execution contracts) for negligible variation;
* `AnnualOK.late p` even at early plates, for mere validity;
* `AnnualOK.shrink` for genuine convergence even with Engine in scope.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
noncomputable section

open scoped Ultra.Grow Ultra.UPar

open Stab Code Param Ultra
open Ultra.Budget (level)

/-! ## Trial validity -/

namespace Trial

variable [Built]

def tiltable : Role → Prop
  | .coeff _ | .sensor _ | .polarizer .. => True
  | _ => False

variable [UIdx]

def reference (e : Link) : Focus :=
  { D := D, m := apM (layout.lens e) }

structure Lens (t : Trial) (e : Link) : Prop where
  D : (t.focus e).D = D
  m : (t.focus e).m = apM (layout.lens e)
  defocus : (t.focus e).defocus = t.Q e.src.bank
  shift : |(t.focus e).shift| ≤ t.wave e.src.bank ^ σR
  dil : |(t.focus e).dil| ≤ t.wave e.src.bank ^ (0.8 : ℝ)
  no_both : (t.focus e).shift = 0 ∨ (t.focus e).dil = 0
  operation : (t.focus e).shift ≠ 0 ∨ (t.focus e).dil ≠ 0 →
    ∃ w, layout.role e = .operation w
  lin : (t.focus e).lin = t.wave e.src.bank ^ (1 - ι) * (t.tilt e).1
  quad : (t.focus e).quad = t.wave e.src.bank ^ (1 - 2 * ι) * (t.tilt e).2
  role : t.tilt e ≠ 0 → tiltable (layout.role e)
  jet (s : Multiset (Fin 3)) :
    Taylor.coeff (t.focus e).poly s = Taylor.coeff (reference e).poly s +
      t.req.tilt (.jet e s)

end Trial

variable [Cal.Device] [Cal.Program] [Built]

section
variable [Scale]

/-- Trial validity in this window. -/
structure Trial.Live (t : Hy Trial) : Prop where
  ok : Scale.Ok
  huge_ticket : Huge TicketLvl hh⁻¹
  late : IsLate t.req
  h_pos : Ev (0 < t.req.h)
  h : t.req.h ≐[level YY] hh
  wave_pos (b : Hy Bool) : Ev (0 < t.wave b)
  wave (b : Hy Bool) : t.wave b ≐[level YY] hh
  pos (b : Hy Bool) : Ev (0 < t.N b)
  duration (b : Hy Bool) : t.N b * cal.P - Param.t * L ≲[level YY] 1
  slip : Ev (∀ n, t.req.slip n = (t.N n.bank)⁻¹)
  defocus (b : Hy Bool) : t.Q b ≺[level YY] 1
  nonneg (b : Hy Bool) : Ev (0 ≤ t.Q b)
  off (b : Hy Bool) : Ev ((∃ n : ℕ, t.N b = n) ∨ 1 / L ^ 2 < t.Q b)
  tilt {e : Hy Link} : Ev (e ∈ layout.links) → ‖t.tilt e‖ ≲[level YY] 1
  links : Ev (∀ e ∈ layout.links, t.Lens e)

lemma Trial.Live.tiny {t : Hy Trial} (ht : Trial.Live t) : IsTiny t.req := ht.late.tiny

def Trial.Idle (t : Hy Trial) : Prop := Ev (t.tilt = 0)

/-- Full slip, wavelength, shift and dilation settings for this year.
No additional condition on tilt. -/
structure Trial.On (t : Hy Trial) (y : Hy ℕ) : Prop where
  live : Trial.Live t
  wave : Ev (t.wave (Calendar.bank y) = cal.h y)
  N : Ev (t.N (Calendar.bank y) = cal.slip y)
  Q : Ev (t.Q (Calendar.bank y) = 0)
  operation : Ev (∀ e ∈ layout.links, e.src.bank = Calendar.bank y →
    ∀ w, layout.role e = .operation w →
      (t.focus e).shift = shift y w ∧ (t.focus e).dil = dil y w)

/-- Negligible differences (coherence across plates). -/
structure Trial.Close (t u : Hy Trial) : Prop where
  h : t.req.h - u.req.h ≺[powb] 1
  alpha1 : t.req.alpha1 - u.req.alpha1 ≺[powb] 1
  pin : t.req.pin - u.req.pin ≺[powb] 1
  slip (n : Hy Node) : t.req.slip n - u.req.slip n ≺[powb] 1
  reqTilt (i : Hy Hb.TiltKey) : t.req.tilt i - u.req.tilt i ≺[powb] 1
  wave (b : Hy Bool) : t.wave b - u.wave b ≺[powb] 1
  N (b : Hy Bool) : t.N b - u.N b ≺[powb] 1
  Q (b : Hy Bool) : t.Q b - u.Q b ≺[powb] 1
  shift {e : Hy Link} : Ev (e ∈ layout.links) →
    (t.focus e).shift - (u.focus e).shift ≺[powb] 1
  dil {e : Hy Link} : Ev (e ∈ layout.links) →
    (t.focus e).dil - (u.focus e).dil ≺[powb] 1
  tilt {e : Hy Link} : Ev (e ∈ layout.links) → ‖t.tilt e - u.tilt e‖ ≺[powb] 1

end

/-- Comparison of auxiliary and actual trials. -/
structure Trial.Twist (t u : Trial) (r : ℝ) : Prop where
  update : u.req = { t.req with tilt := u.req.tilt }
  diff (i : Hb.TiltKey) : |u.req.tilt i - t.req.tilt i| ≤ r
  wave : u.wave = t.wave
  N : u.N = t.N
  Q : u.Q = t.Q
  shift : ∀ e, (u.focus e).shift = (t.focus e).shift
  dil : ∀ e, (u.focus e).dil = (t.focus e).dil

/-! ## Tuner -/

/-- Internal list covering all auxiliary trials / years where we need
to program tilt settings. The list may contain cases even before the
relevant late years. Thus, for quantities bounded whenever `On` holds,
there's a single bound across this list; this is useful in selecting
a large normalization as in Co2. -/
class Dock where
  listed : Hy (Trial → ℕ → Prop)
export Dock (listed)

class DockOK [Dock] : Prop where
  mem (t : Hy Trial) (y : Hy ℕ) : Ev (listed t y) →
    Trial.Idle t ∧ (letI : Scale := ⟨cal.h y⟩; Trial.On t y)

/-- Requirements from the tuner for annual use. -/
class TunerOK [Dock] [Tuner] : Prop where
  tilt [Scale] {t : Hy Trial} {y : Hy ℕ} :
    Trial.Idle t → Trial.On t y → AliveYear y → Ev (listed t y) →
    ∀ e : Hy Link, Ev (e ∈ layout.links ∧ e.src.bank = Calendar.bank y) →
    ‖recipe t y e‖ ≲[level YY] 1 ∧
      Ev (recipe t y e ≠ 0 → Trial.tiltable (layout.role e))

/-! ## Operating the calendar -/

open Filter Topology

/-- Internal neighborhood test as in `IsLate`. -/
def ReqBall [UIdx] (r : ℝ) (q : Req) : Prop :=
  q.ok Λ (Cal.Device.fw.P * Real.log 2) ∧ |q.h| < r ∧
  |q.alpha1 - Cal.Program.script.lim| < r ∧ |q.pin| < r ∧ ∀ i, |q.tilt i| < r

class AnnualOK [Annual] : Prop where
  /-- Early fallback doesn't compromise validity. -/
  late (p : Hy Plate) : IsLate (actual p).req
  /-- True convergence of requests. -/
  shrink : Ev (∀ r : ℝ, 0 < r → ∀ᶠ y in atTop,
    ∀ p : Plate, p.yr = y → cal.Valid p → ReqBall r (actual p).req)
  live [Scale] {p : Hy Plate} : AlivePlate p → Trial.Live (actual p)
  aux_live [Scale] {p : Hy Plate} : AlivePlate p → Trial.Live (aux p)
  idle [Scale] {p : Hy Plate} : AlivePlate p → Trial.Idle (aux p)
  aux_near [Scale] {p : Hy Plate} : AlivePlate p →
    Ev ((aux p).Twist (actual p) (hh ^ (0.98 : ℝ)))
  h [Scale] {p : Hy Plate} : AlivePlate p →
    Ev ((actual p).req.h = cal.interp cal.h p)
  alpha1 [Scale] {p : Hy Plate} : AlivePlate p →
    Ev ((actual p).req.alpha1 = cal.interp (fun y => Cal.Program.script.a y) p)
  pin [Scale] {p : Hy Plate} : AlivePlate p →
    Ev ((actual p).req.pin = cal.interp
      (fun y => (Cal.Program.script.b y : ℝ) ^ 2 / max (y : ℝ) 1) p)
  on [Scale] {p : Hy Plate} : AlivePlate p →
    ∀ {y : Hy ℕ}, Ev (cal.Span y p.yr p.ix) → Trial.On (actual p) y
  aux_on [Scale] {p : Hy Plate} : AlivePlate p →
    ∀ {y : Hy ℕ}, Ev (cal.Span y p.yr p.ix) → Trial.On (aux p) y
  close [Scale] {p q : Hy Plate} : AlivePlate p → AlivePlate q → Ev (cal.Adj p q) →
    Trial.Close (actual p) (actual q)
  aux_close [Scale] {p q : Hy Plate} : AlivePlate p → AlivePlate q → Ev (cal.Adj p q) →
    Trial.Close (aux p) (aux q)

class AnnualTuned [Dock] [Tuner] [Annual] : Prop where
  dock [Scale] {p : Hy Plate} : AlivePlate p →
    ∀ {y : Hy ℕ}, Ev (cal.Span y p.yr p.ix) → Ev (listed (aux p) y)
  recipe [Scale] {p : Hy Plate} : AlivePlate p →
    ∀ {y : Hy ℕ}, Ev (cal.Span y p.yr p.ix) →
      Ev (∀ e ∈ layout.links, e.src.bank = Calendar.bank y →
        (actual p).tilt e = recipe (aux p) y e)

namespace AlivePlate
export AnnualOK (live aux_live idle aux_near h alpha1 pin on aux_on close aux_close)
export AnnualTuned (dock recipe)
end AlivePlate

/-! ## Promotion to genuine convergence -/

namespace AnnualOK

variable [Cal.DeviceOK] [Cal.ProgramOK]
variable [Annual] [AnnualOK]
variable {α : Type*}

/-- Promote behavior on late requests to ordinary convergence across cycles. -/
lemma promoteAt [Cal.Running] {f : Hy (Req → α)} {l : Hy (Filter α)}
    (hf : Std TicketLvl f) (hl : Std TicketLvl l)
    (h : ∀ q : Hy Req, IsLate q → NearAt TicketLvl l (f q)) :
    Ev (Tendsto (fun i : ℤ => f (actual (cal.label i)).req) atTop l) := by
  have std : Std TicketLvl ReqBall := by
    have : Std TicketLvl Λ :=
      (std_giant (k := 1120) (by decide)).mono (by decide) |>.map Nat.cast
    change Std TicketLvl (fun r q => ReqBall r q)
    dsimp only [ReqBall]
    ustd [this, Cal.DeviceOK.std_fw.mono YY_le_TicketLvl,
      Cal.ProgramOK.std_script.mono YY_le_TicketLvl]
  have small {q : Hy Req} (e : Ev (ReqBall (Y : ℝ)⁻¹ q)) : IsLate q := by
    have f {x : Hy ℝ} (he : Ev (|x| < (Y : ℝ)⁻¹)) : x ≺[level TicketLvl] 1 :=
      Budget.infinitesimal_level_iff.mpr fun ε hε hp => by
        filter_upwards [he, hp, late_Y.huge _ (hε.map (·⁻¹)), late_Y.huge.pos]
          with _ he hp hy py using he.trans ((inv_lt_comm₀ py hp).mpr hy)
    exact ⟨e.mono (·.1), f (e.mono (·.2.1)), f (e.mono (·.2.2.1)),
      f (e.mono (·.2.2.2.1)), fun _ => f (e.mono (·.2.2.2.2 _))⟩
  have basis : Ev (∀ s ∈ l, ∃ r : ℝ, 0 < r ∧ ∀ q, ReqBall r q → f q ∈ s) := by
    rw [Std.ev_forall (k := TicketLvl)]
    · intro s hs
      rw [ev_imp]
      intro he
      have : Ev (∀ q, ReqBall (Y : ℝ)⁻¹ q → f q ∈ s) := by
        rw [ev_forall]
        intro q
        rw [ev_imp]
        intro hq
        exact h q (small hq) s hs he
      filter_upwards [this, late_Y.huge.pos] with _ e hp using ⟨_, inv_pos.mpr hp, e⟩
    · ustd [std, hf, hl]
  filter_upwards [basis, AnnualOK.shrink] with _ e shr
  intro s hs
  obtain ⟨r, hp, hr⟩ := e s hs
  exact (cal.tendsto_yearOfCycle.eventually (shr r hp)).mono fun i hi =>
    hr _ (hi _ rfl (cal.valid_label i))

lemma promote [Cal.Running] {f : Hy (Req → ℝ)} (hf : Std TicketLvl f)
    (h : ∀ q : Hy Req, IsLate q → f q ≺[level TicketLvl] 1) :
    Ev (Tendsto (fun i : ℕ => f (actual (cal.label i)).req) atTop (𝓝 0)) := by
  have late (q : Hy Req) (hq : IsLate q) : NearAt TicketLvl (𝓝 0) (f q) := by
    rw [nearAt_real_iff (.const _)]
    simpa only [sub_zero] using h q hq
  exact (promoteAt hf (.const _) late).mono fun t => t.comp tendsto_natCast_atTop_atTop

end AnnualOK

/-! ## Some consequences -/

omit [Cal.Device] [Cal.Program] [Built] in
private lemma std_nonzero {x : Hy ℝ} (hx : Std YY x) (hp : Ev (0 < x)) : x ≐[level YY] 1 := by
  ugrow [hp, hx.level_bound, (hx.map (·⁻¹)).level_bound]

omit [Cal.Device] [Cal.Program] [Built] in
lemma trial_apM : Ev (∀ a, 2 ≤ apM a ∧ 2 * apM a ≤ D) := by
  let good (x : Hy ℕ) := Ev (2 ≤ x ∧ 2 * x ≤ D)
  have hw : good mW := by unfold good; upar
  have hi : good mI := by unfold good; upar
  have hr : good mR := by unfold good; upar
  have hs : good mS := by unfold good; upar
  have hf : good mF := by unfold good; upar
  have he : good mE := by unfold good; upar
  unfold good at *
  filter_upwards [hw, hi, hr, hs, hf, he] with _ _ _ _ _ _ _ a
  cases a <;> assumption

namespace Trial.Live

variable [Scale] {t : Hy Trial} (ht : Trial.Live t)
include ht

lemma ticket_le_sub : Budget.level TicketLvl ≤ sub :=
  (Budget.level_le_subpow _ _).trans (ht.huge_ticket.subpow_anti YY_le_TicketLvl)

lemma N [Cal.DeviceOK] (b : Hy Bool) : t.N b ≐[level YY] L := by
  have hs : Std YY Param.t := by upar
  ugrow [std_nonzero hs (.of_forall atom_t_pos), ht.duration b, ht.ok.one_strict_L,
    std_nonzero std_cal_P (.of_forall cal.P_pos)]

lemma wave_rpow (b : Hy Bool) {a : Hy ℝ} (ha : Std YY a) :
    t.wave b ^ a ≐[level YY] hh ^ a :=
  (ht.wave b).rpow (Budget.level_powers _) ha (ht.wave_pos b) ht.ok.pos

lemma h_rpow {a : Hy ℝ} (ha : Std YY a) : t.req.h ^ a ≐[level YY] hh ^ a :=
  ht.h.rpow (Budget.level_powers _) ha ht.h_pos ht.ok.pos

variable {e : Hy Link} (he : Ev (e ∈ layout.links))
include he

lemma lens : Ev (t.Lens e) := by
  filter_upwards [ht.links, he] with _ h m using h _ m

lemma shift : (t.focus e).shift ≲[level YY] hh ^ σR := by
  ugrow [(ht.lens he).mono Lens.shift, ht.wave_rpow e.src.bank (show Std YY σR by upar)]

lemma dil : (t.focus e).dil ≲[level YY] hh ^ (0.8 : ℝ) := by
  ugrow [(ht.lens he).mono Lens.dil, ht.wave_rpow e.src.bank (.const 0.8)]

lemma lin : (t.focus e).lin ≲[level YY] hh ^ (1 - ι) := by
  have hs : Std YY (1 - ι) := by upar
  have he' : Ev (|(t.tilt e).1| ≤ ‖t.tilt e‖) := .of_forall (norm_fst_le (t.tilt e))
  ugrow [he', ht.tilt he, (ht.lens he).mono Lens.lin, ht.wave_rpow e.src.bank hs]

lemma quad : (t.focus e).quad ≲[level YY] hh ^ (1 - 2 * ι) := by
  have hs : Std YY (1 - 2 * ι) := by upar
  have he' : Ev (|(t.tilt e).2| ≤ ‖t.tilt e‖) := .of_forall (norm_snd_le (t.tilt e))
  ugrow [he', ht.tilt he, (ht.lens he).mono Lens.quad, ht.wave_rpow e.src.bank hs]

lemma shapeOK : ShapeOK (t.focus e) where
  degree := (ht.lens he).mono Lens.D
  two_le := by
    filter_upwards [ht.lens he, trial_apM] with _ h e using h.m.symm ▸ (e _).1
  two_mul_le := by
    filter_upwards [ht.lens he, trial_apM] with _ h e using h.m.symm ▸ (e _).2
  lin := ht.lin he
  quad := ht.quad he
  defocus_nonneg := by
    filter_upwards [ht.lens he, ht.nonneg e.src.bank] with _ h e using h.defocus.symm ▸ e
  defocus := by
    ugrow [(ht.lens he).mono Lens.defocus, ht.defocus e.src.bank]
  dil := by
    intro h
    exact ht.ok.strict_rpow (.const 0.8) (by upar)
      ((h.trans (ht.dil he)).mono level_le_sub)
  shift := by
    intro h
    exact ht.ok.strict_rpow (show Std YY σR by upar) (by upar)
      ((h.trans (ht.shift he)).mono level_le_sub)

end Trial.Live

/-! ## Congruence -/

namespace Trial

section
omit [Cal.Device] [Cal.Program] [Built]
variable {x y z : Hy ℝ} {b : Budget}

private lemma cb (h : x ≲[b] y) (e : Ev (x = z)) : z ≲[b] y :=
  (.trans (.of_ev_eq (e.mono Eq.symm)) h)

private lemma cs (h : x ≺[b] y) (e : Ev (x = z)) : z ≺[b] y :=
  fun g => h (g.trans (.of_ev_eq (e.mono Eq.symm)))

private lemma ce (h : x ≐[b] y) (e : Ev (x = z)) : z ≐[b] y :=
  ⟨cb h.1 e, h.2.trans (.of_ev_eq e)⟩

private lemma cp {p q : Hy Prop} (h : Ev p) (e : Ev (p = q)) : Ev q := by
  filter_upwards [h, e] with _ h e
  exact Eq.mp e h

end

variable {t u : Hy Trial}

omit [Cal.Device] [Cal.Program] [Built] in
lemma Idle.congr (h : Idle t) (e : Ev (t = u)) : Idle u :=
  cp h (e.mono (by intro _ he; simp only [he]))

omit [Built] in
lemma late_congr {p q : Hy Req} (h : IsLate p) (e : Ev (p = q)) : IsLate q := by
  refine ⟨cp h.ok ?_, cs h.h ?_, cs h.alpha1 ?_, cs h.pin ?_, fun i => cs (h.tilt i) ?_⟩ <;>
    exact e.mono (by intro _ he; simp only [he])

variable [Scale]

lemma Live.congr (h : Live t) (e : Ev (t = u)) : Live u := by
  refine ⟨h.ok, h.huge_ticket, late_congr h.late ?_, cp h.h_pos ?_, ce h.h ?_,
    fun b => cp (h.wave_pos b) ?_, fun b => ce (h.wave b) ?_, fun b => cp (h.pos b) ?_,
    fun b => cb (h.duration b) ?_, cp h.slip ?_, fun b => cs (h.defocus b) ?_,
    fun b => cp (h.nonneg b) ?_, fun b => cp (h.off b) ?_, fun g => cb (h.tilt g) ?_,
    cp h.links ?_⟩ <;>
    exact e.mono (by intro _ he; simp only [he])

lemma On.congr {y z : Hy ℕ} (h : On t y) (e : Ev (t = u)) (d : Ev (y = z)) : On u z := by
  refine ⟨h.live.congr e, cp h.wave ?_, cp h.N ?_, cp h.Q ?_, cp h.operation ?_⟩ <;>
    exact (e.and d).mono (by rintro _ ⟨h₁, h₂⟩; simp only [h₁, h₂])

omit [Cal.Device] [Cal.Program] in
lemma Close.congr {s v : Hy Trial} (h : Close t s) (e : Ev (t = u)) (d : Ev (s = v)) :
    Close u v := by
  refine ⟨cs h.h ?_, cs h.alpha1 ?_, cs h.pin ?_, fun i => cs (h.slip i) ?_,
    fun i => cs (h.reqTilt i) ?_, fun b => cs (h.wave b) ?_, fun b => cs (h.N b) ?_,
    fun b => cs (h.Q b) ?_, fun g => cs (h.shift g) ?_, fun g => cs (h.dil g) ?_,
    fun g => cs (h.tilt g) ?_⟩ <;>
    exact (e.and d).mono (by rintro _ ⟨h₁, h₂⟩; simp only [h₁, h₂])

end Trial

variable [Annual] [AnnualOK] [Scale]

namespace AliveCycle

variable {i : Hy ℤ} (h : AliveCycle i)
include h

lemma live : Trial.Live (actual (cal.label i)) := h.plate.live

lemma on {y : Hy ℕ} (e : Ev (cal.active y i)) : Trial.On (actual (cal.label i)) y :=
  h.plate.on e

lemma gateH_pos (g : Hy Gate) : Ev (0 < gateH g i) := h.live.wave_pos _

lemma gateH_same (g : Hy Gate) : gateH g i ≐[level YY] hh := h.live.wave _

lemma gateH_eq {y : Hy ℕ} {g : Hy Gate} (e : Ev (cal.active y i))
    (b : Ev (g.bank = Calendar.bank y)) : Ev (gateH g i = cal.h y) := by
  filter_upwards [(h.on e).wave, b] with _ w b
  simpa only [gateH, b] using w

end AliveCycle

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
