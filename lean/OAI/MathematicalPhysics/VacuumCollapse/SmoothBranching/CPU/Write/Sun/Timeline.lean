module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun.Dialect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TonesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.LaunchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PulseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.ShellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Listen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUWordJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecLocal

/-!
# Pulse timeline (Cl, Cs)

The launch pulse will be made from the derivatives of a turn-on ramp
and a pair of word polynomials (`Lines`). Exact normalization also
includes mixed coefficient and change of amplitude and frequency between
the start and the pulse time.

Here we derive:

* cost and depth bounds (`fires`) on the resulting column;
* `charge_bill`: if through some order our words are a single impulse,
  the projected time integral through slightly lower order charges as
  that impulse at the start;
* execution;
* linearization in the normalized reader field and first-order
  bill, including in a dark column.

The ramp transition is short (positive-cost duration), enabling
simple error estimates for the charge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Ultra.Grow Ultra.UPar
open Bridge Low Ultra Cal Weyl Param Feas Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed Weyl.Fast

/-- Ramp and its two derivatives. -/
def step (s : ℝ) := Real.smoothTransition (s-1)
def tick (s : ℝ) := deriv Real.smoothTransition (s-1)
def tock (s : ℝ) := iteratedDeriv 2 Real.smoothTransition (s-1)

lemma step_smooth : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma tick₀ : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2

lemma tick_smooth : ContDiff ℝ ∞ tick :=
  tick₀.comp (by fun_prop)

lemma tock_smooth : ContDiff ℝ ∞ tock := by
  unfold tock
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (contDiff_infty_iff_deriv.mp tick₀).2.comp (by fun_prop)

lemma step_zero {s} (hs : s ≤ 1) : step s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

lemma step_one {s} (hs : 2 ≤ s) : step s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma step_deriv (s) : HasDerivAt step (tick s) s :=
  ((contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).1 _).hasDerivAt.comp_sub_const _ _

lemma tick_deriv (s) : HasDerivAt tick (tock s) s := by
  unfold tock
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiff_infty_iff_deriv.mp tick₀).1 _).hasDerivAt.comp_sub_const _ _

def slit := Set.Icc (1:ℝ) 2

lemma slit_closed : IsClosed slit := isClosed_Icc

lemma tick_zero {s} (hs : s ∉ slit) : tick s = 0 := by
  rw [← (step_deriv _).deriv]
  rcases lt_or_ge s 1 with h|h
  · have he : step =ᶠ[𝓝 s] fun _ => 0 :=
      (gt_mem_nhds h).mono fun _ hx => step_zero hx.le
    simp [he.deriv_eq]
  · have he : step =ᶠ[𝓝 s] fun _ => 1 :=
      (lt_mem_nhds (lt_of_not_ge fun h' => hs ⟨h,h'⟩)).mono fun _ hx => step_one hx.le
    simp [he.deriv_eq]

lemma tock_zero {s} (hs : s ∉ slit) : tock s = 0 := by
  have he : tick =ᶠ[𝓝 s] fun _ => 0 :=
    (slit_closed.isOpen_compl.eventually_mem hs).mono fun _ hx => tick_zero hx
  simp [← (tick_deriv s).deriv, he.deriv_eq]

/-- Polynomial colors: first line for `tick`, second for `tock`. -/
abbrev Lines := Bool → ℕ → Shot

/-- Read at scaled time. -/
def Lines.chime (d : ℕ) (q : Lines) (s : ℝ) : Shot :=
  tick s • Dict.say d (q false) s + tock s • Dict.say d (q true) s

namespace Lines

lemma chime_add (d) (p q : Lines) (s : ℝ) :
    chime d (p+q) s = chime d p s + chime d q s := by
  simp only [chime, Dict.say, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

lemma chime_sub (d) (p q : Lines) (s : ℝ) :
    chime d (p-q) s = chime d p s - chime d q s :=
  eq_sub_of_add_eq <| (chime_add ..).symm.trans (by rw [sub_add_cancel])

lemma chime_smul (d) (p : Lines) (c s : ℝ) :
    chime d (c • p) s = c • chime d p s := by
  simp only [chime, Dict.say, Pi.smul_apply, smul_add, ← Finset.smul_sum,
    smul_comm _ c]

lemma chime_off (d) (p : Lines) {s} (hs : s ∉ slit) :
    chime d p s = 0 := by simp [chime, tick_zero hs, tock_zero hs]

def head (v : Shot) : Lines := fun b n => if b = false ∧ n = 0 then v else 0

lemma chime_head (d) (v : Shot) (s) : chime d (head v) s = tick s • v := by
  simp [chime, Dict.say, head]

lemma head_smul (c : ℝ) (v : Shot) : head (c • v) = c • head v := by
  funext b n
  simp [head]

lemma depth {d m : ℕ} {q : Lines} (h : ∀ b n, n ≤ d → (q b n).depth ≤ m) (s) :
    (chime d q s).depth ≤ m := by
  have on (b : Bool) : (Dict.say d (q b) s).depth ≤ m :=
    WOp.depth_sum_le fun n hn => (WOp.depth_smul ..).trans (h b n (by simpa using hn))
  exact WOp.depth_add_le ((WOp.depth_smul ..).trans (on false))
    ((WOp.depth_smul ..).trans (on true))

variable [Scale] {d : Hy ℕ} {a : Hy ℝ} {q : Hy Lines}

/-- Throughout the finite box of coefficients. -/
def Pays (d : Hy ℕ) (a : Hy ℝ) (q : Hy Lines) :=
  ∀ (b : Hy Bool) (n : Hy ℕ), Ev (n ≤ d) → Cost a (q b n)

lemma Pays.smul [Fact Scale.Ok] {c e : Hy ℝ}
    (h : Pays d a q) (hc : Cost e c) : Pays d (e+a) (c • q) :=
  fun b n hn => hc.smul (h b n hn)

lemma Pays.mono [Fact Scale.Ok] {a' : Hy ℝ} (h : Pays d a q) (ha : Ev (a' ≤ a)) :
    Pays d a' q := fun b n hn => (h b n hn).mono ha

lemma Pays.head {v : Hy Shot} (h : Cost a v) : Pays d a (head v) :=
  fun _ _ _ => h.of_norm_le (.of_forall (by intro; dsimp only [Lines.head]; split <;> simp))

variable [Fact Scale.Ok]

private lemma say_typed {s : Hy ℝ} (hd : Std YY d) (h : Pays d a q) (b : Hy Bool)
    (hs : Warm (fun _ => True) s) : Typed 0 a (Dict.say d (q b)) s := by
  have size : Cost (E := ℝ) 0 ↑(Finset.range (d+1)).card := Cost.std (by ustd [hd])
  refine (Typed.sum (f := fun n x => x^n • q b n) ?_ size.real).congr_cost (.of_forall (add_zero _))
  intro n hn
  have le : Ev (n ≤ d) := hn.mono fun h => Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
  have pw : Typed 0 0 (fun x => x^n) s :=
    hs.typed (by ustd [hd.of_le le]) (.of_forall (by intros; fun_prop))
  exact (pw.smul (.const (h b n le))).congr_cost (.of_forall (zero_add _))

lemma Pays.typed (hd : Std YY d) (h : Pays d a q) (s : Hy ℝ) :
    Typed 0 a (chime d q) s := by
  by_cases hs : Ev (s ∈ slit)
  · have hm : Warm (fun _ => True) s :=
      (Warm.of_compact (.const slit) (.of_forall (by intro; exact isCompact_Icc)) hs).mono
        (.of_forall (fun _ _ => trivial))
    have ht := hm.typed (.const tick) (.of_forall (fun _ _ => tick_smooth.contDiffAt))
    have hu := hm.typed (.const tock) (.of_forall (fun _ _ => tock_smooth.contDiffAt))
    exact ((ht.smul (say_typed hd h false hm)).add
      (hu.smul (say_typed hd h true hm))).congr_cost (.of_forall (zero_add _))
  exact Typed.zero.congr ((ev_not.mpr hs).mono fun hs =>
    (slit_closed.isOpen_compl.eventually_mem hs).mono fun _ hx => chime_off d q hx)

end Lines

section

variable {P : Plan} {W : Work}

lemma Lines.chime_comp {d : Hy ℕ} {q : Var Lines} (hd : Std P.k d)
    (h : ∀ (b : Hy Bool) (n : Hy ℕ), Ev (n ≤ d) → CompW P W (q b n))
    {s : Var ℝ} (hs : Comp P W s) :
    CompW P W (Lines.chime d q s) := by
  have say (b : Hy Bool) : CompW P W (Dict.say d (q b) s) := by
    refine CompW.sum_range_std (f := fun n => s^n • q b n) ?_ ?_
    · exact (hd.map (· + 1)).mono P.early.le
    · intro n hn
      have le : Ev (n ≤ d) := hn.mono Nat.lt_succ_iff.mp
      exact (h b n le).smul (hs.pow_std (hd.of_le le))
  exact ((say false).smul ((hs.sub .one).deriv_transition)).add
    ((say true).smul ((hs.sub .one).iter_transition (.const _)))

end

namespace Timeline

variable [Device]

/-- Duration of ramp. -/
def span : Hy (ℤ → ℝ) := fun i => h i ^ ρ

lemma span_pos [UIdx] (i) : 0 < span i := Real.rpow_pos_of_pos (h_pos i) _

lemma span_exact [Scale] {i : Hy ℤ} (hi : AliveStack i) : ExactCost ρ (span i) :=
  let e := h_same_rpow hi (a := ρ) (by upar)
  ⟨.of_forall (span_pos _), e.1.mono level_le_sub, e.2.mono level_le_sub⟩

/-- Ramp coordinate (g = gate time, t = absolute observation time). -/
def coord : Hy (ℤ → ℝ → ℝ → ℝ) :=
  fun i g t => (span i)⁻¹ * (t - g)

lemma coord_deriv [UIdx] (i g t) : HasDerivAt (coord i g) (span i)⁻¹ t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).sub_const g).const_mul (span i)⁻¹

lemma coord_eq [UIdx] (i g t) : coord i g t = (t - g) / span i :=
  (div_eq_inv_mul ..).symm

variable [Playback] [RedRead]

/-- Exponent for ramp normalization, equal to `(1-m)*κ`. -/
def drift : Hy (ℤ → ℝ) := fun i =>
  let r := rates (cal.labelStack i)
  r.κ - (1 - (r.b 0 + r.b 1) / 2)

/-- Instantaneous factor. -/
def factor : Hy (ℤ → ℝ → ℝ → ℝ) :=
  fun i g t => (RedRead.mixed (cal.labelStack i) t)⁻¹ * Real.exp (drift i * (t-g))

lemma factor_at [UIdx] (i g) : factor i g g = (RedRead.mixed (cal.labelStack i) g)⁻¹ := by
  simp [factor]

/-- The launch column for given word polynomials (including all
scalar charges). -/
def pulse : Hy (ℤ → ℝ → ℕ → Lines →ₗ[ℝ] (ℝ → Shot)) :=
  fun i g d =>
    { toFun := fun q t => (span i)⁻¹ • factor i g t • Lines.chime d q (coord i g t)
      map_add' := fun p q => funext fun _ => by
        dsimp only [Pi.add_apply]; rw [Lines.chime_add, smul_add, smul_add]
      map_smul' := fun c p => funext fun _ => by
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        rw [Lines.chime_smul, smul_comm _ c, smul_comm _ c] }

lemma pulse_apply [UIdx] (i g d q t) :
    pulse i g d q t = (span i)⁻¹ • factor i g t • Lines.chime d q (coord i g t) := rfl

lemma pulse_off [UIdx] {i g t} (d q) (h : coord i g t ∉ slit) :
    pulse i g d q t = 0 := by rw [pulse_apply, Lines.chime_off d q h, smul_zero, smul_zero]

lemma pulse_depth [UIdx] (i g t) {d m} {q : Lines} (h : ∀ b n, n ≤ d → (q b n).depth ≤ m) :
    (pulse i g d q t).depth ≤ m :=
  (WOp.depth_smul ..).trans ((WOp.depth_smul ..).trans (Lines.depth h _))

end Timeline

namespace Timeline

lemma warm_ne {x : Hy ℝ} (hx : x ≐[Budget.level YY] 1) : Warm (· ≠ 0) x := by
  obtain ⟨y,hy,-,dy⟩ := Warm.of_lim (x := x) hx.1.abs
  refine ⟨y,hy,ev_not.mpr (fun h => ?_),dy⟩
  have he : Ev (dist x y = ‖x‖) := h.mono fun h => by dsimp only at h; rw [h, dist_zero_right]
  refine dy ?_
  ugrow [he,hx]

variable [Scale] [Device] {i : Hy ℤ} {g t : Hy ℝ}

lemma coord_mic (hi : AliveStack i) (h : Lim (coord i g t)) : Mic ρ g t := by
  have := hi.ok.fact
  have c : Cost 0 (coord i g t) := .of_real_one (h.mono level_le_sub)
  exact Mic.of_pos (by upar) (by upar)
    (((span_exact hi).cost.mul_right c).congr (.of_forall
      (mul_inv_cancel_left₀ (span_pos _).ne' _)))

lemma coord_typed (hi : AliveStack i) (g t : Hy ℝ) :
    Typed ρ 0 (fun u => coord i g u - coord i g t) t := by
  have := hi.ok.fact
  refine ((Typed.id_sub (p := ρ) (x := t)).const_smul_cost (span_exact hi).inv.upper).congr_cost
    (.of_forall (neg_add_cancel _)) |>.congr (.of_forall ?_)
  intro
  exact .of_forall (fun u => by simp only [coord, ← mul_sub, sub_sub_sub_cancel_right, smul_eq_mul])

variable [Playback] [RatesOk]

lemma drift_eq (hi : AliveStack i) :
    Ev (drift i = (1 - (rates (cal.labelStack i)).m) * (rates (cal.labelStack i)).κ) :=
  (RatesOk.valid hi.plate).mono fun h => by
    dsimp only [drift]; rw [← h.κ_mul_m]; ring

lemma drift_lim (hi : AliveStack i) : Lim (drift i) := by
  let f : Frame.Rates → ℝ := fun r => r.κ - (1 - (r.b 0 + r.b 1)/2)
  have hf : Continuous f := by unfold f Frame.Rates.κ Frame.Rates.b; fun_prop
  have h : Lim ‖drift i‖ :=
    (Warm.of_lim (RatesOk.bound hi.plate)).limited (.const f)
      (.of_forall (fun _ _ => hf.continuousAt))
  unfold Lim at *
  ugrow [h]

variable [RedRead] [RedOK]

lemma factor_jet (hi : AliveStack i) (ht : Lim (t-g)) :
    Jet pulseJets 0 0 (factor i g) t := by
  have := hi.ok.fact
  have sk : Std YY pulseJets := by upar
  have red := RedOK.geom hi.plate
  have warm := warm_ne (red.mixed t)
  have left := (warm.jet (.const (·⁻¹)) sk (.of_forall (fun _ h => contDiffAt_inv ℝ h))).comp
    ((red.mixed_jet t).of_le (by upar)) sk
  have hd := drift_lim hi
  have right := (Warm.of_lim (x := drift i * (t-g)) (hd.mul_left ht).abs).jet
    (.const Real.exp) sk (.of_forall (fun _ _ => Real.contDiff_exp.contDiffAt))
  have affine : Jet pulseJets 0 0 (fun u => drift i * (u-g) - drift i * (t-g)) t :=
    ((Jet.id_sub (p := 0) (x := t)).const_smul (hd.mono level_le_sub)).congr
      (.of_forall (.of_forall (fun _ => by
        simp only [← mul_sub, sub_sub_sub_cancel_right, smul_eq_mul])))
  exact (left.mul (right.comp_centered (f := fun u => drift i * (u-g)) affine sk) sk).congr_cost
    (.of_forall (zero_add _))

omit [Playback] [RatesOk] [RedRead] [RedOK] in
lemma mic_of_slit (hi : AliveStack i) (h : Ev (coord i g t ∈ slit)) : Mic ρ g t :=
  coord_mic hi <|
    (Budget.Bound.of_le (h.mono fun h => zero_le_one.trans h.1)
      (h.mono fun h => h.2)).trans (.const 2)

variable {d : Hy ℕ} {q : Hy Lines} {a : Hy ℝ}

lemma pulse_jet (hi : AliveStack i) (hd : Std YY d)
    (hp : Lines.Pays d a q) (g t : Hy ℝ) :
    Jet pulseJets ρ (a-ρ) (pulse i g d q) t := by
  have := hi.ok.fact
  by_cases h : Ev (coord i g t ∈ slit)
  · have jp : Std YY pulseJets := by upar
    have j := (hp.typed hd _).comp_centered (f := coord i g) (coord_typed hi g t)
    have k := (factor_jet hi (mic_of_slit hi h).lim).mono_p (q := ρ) (by upar)
    exact ((k.smul (j _ jp) jp).const_smul_cost (span_exact hi).inv.upper).congr_cost
      (.of_forall (by intro; ring))
  refine Jet.zero.congr ?_
  filter_upwards [ev_not.mpr h] with _ hx
  exact ((coord_deriv ..).continuousAt.eventually (slit_closed.isOpen_compl.eventually_mem hx)).mono
    fun _ ht => pulse_off d q ht

theorem fires [Pulse] (l : Hy Lane) (hi : AliveStack i) (hd : Std YY d)
    (depth : Ev (∀ b n, n ≤ d → (q b n).depth ≤ pulseDepth)) (hp : Lines.Pays d a q) :
    Fires i l a (pulse i (Pulse.mark i l 0) d q) where
  depth _ := depth.mono (fun h => pulse_depth _ _ _ h)
  jet := pulse_jet hi hd hp _
  pin h := mic_of_slit hi (h.mono fun h => by_contra fun hc => h (pulse_off d q hc))

end Timeline

namespace Timeline

/-! ## Charge -/

open intervalIntegral

variable [Device]

section
open scoped FilterAll

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Device] in
private lemma window_integral {a b u v : ℝ} {f : ℝ → E} (hu : a ≤ u) (hv : v ≤ b)
    (h : Continuous f) (hz : ∀ t, t ≤ u ∨ v ≤ t → f t = 0) :
    (∫ t in a..b, f t) = ∫ t in u..v, f t := by
  have left : (∫ t in a..u, f t) = 0 := by
    have : Set.EqOn f (fun _ => 0) (Set.uIcc a u) := by
      rw [Set.uIcc_of_le hu]; exact fun _ ht => hz _ (.inl ht.2)
    simp [integral_congr this]
  have right : (∫ t in v..b, f t) = 0 := by
    have : Set.EqOn f (fun _ => 0) (Set.uIcc v b) := by
      rw [Set.uIcc_of_le hv]; exact fun _ ht => hz _ (.inr ht.1)
    simp [integral_congr this]
  rw [← integral_add_adjacent_intervals (h.intervalIntegrable a v) (h.intervalIntegrable _ _),
    right, add_zero, ← integral_add_adjacent_intervals (h.intervalIntegrable a u)
      (h.intervalIntegrable _ _), left, zero_add]

variable [CompleteSpace E]

private lemma tick_error [UIdx] {i g} {a b : ℝ} {f : ℝ → E}
    (ha : a ≤ g) (hb : g + 3*span i ≤ b)
    (h : Continuous f) (hz : ∀ t, coord i g t ∉ slit → f t = 0) (v : E) :
    (∫ t in a..b, f t) - v =
      ∫ t in g..g+3*span i, f t - (tick (coord i g t) * (span i)⁻¹) • v := by
  let D := fun t => (tick (coord i g t) * (span i)⁻¹) • v
  have der (t) : HasDerivAt (fun t => step (coord i g t) • v) (D t) t :=
    ((step_deriv _).comp t (coord_deriv ..)).smul_const _
  have c : Continuous (coord i g) :=
    continuous_iff_continuousAt.mpr (fun _ => (coord_deriv ..).continuousAt)
  have dc : Continuous D :=
    ((tick_smooth.continuous.comp c).mul continuous_const).smul continuous_const
  rw [integral_sub (h.intervalIntegrable ..) (dc.intervalIntegrable ..),
    integral_eq_sub_of_hasDerivAt (fun t _ => der t) (dc.intervalIntegrable ..),
    step_one (by
      rw [coord_eq, le_div_iff₀ (span_pos _)]
      linarith [span_pos i]), step_zero (by simp [coord]), one_smul, zero_smul, sub_zero]
  congr 1
  apply window_integral ha hb h
  intro t ht
  refine hz t (fun hh => ?_)
  rw [coord_eq] at hh
  have lo := (le_div_iff₀ (span_pos i)).mp hh.1
  have hi := (div_le_iff₀ (span_pos i)).mp hh.2
  rcases ht with h|h <;> linarith only [h,lo,hi,span_pos i]

private lemma charged [Scale] {i : Hy ℤ} {g a b r : Hy ℝ} {f : Hy (ℝ → E)} {v : Hy E}
    (range : Ev (a ≤ g ∧ g + 3*span i ≤ b))
    (c : Ev (Continuous f)) (off : Ev (∀ t, coord i g t ∉ slit → f t = 0))
    (h : ∀ t : Hy ℝ, Ev (coord i g t ∈ slit) →
      Cost r (span i • f t - tick (coord i g t) • v)) :
    Cost r ((∫ t in a..b, f t) - v) := by
  refine Cost.of_eq (.intervalIntegral ?_)
    (filter_all _ => tick_error (¡range).1 (¡range).2 ¡c ¡off v)
  intro t _
  have e : Cost r (span i • f t - tick (coord i g t) • v) := by
    by_cases hs : Ev (coord i g t ∈ slit)
    · exact h t hs
    apply Cost.of_zero
    filter_upwards [off,ev_not.mpr hs] with _ off hs
    simp [off t hs, tick_zero hs]
  apply ((Cost.const (3:ℝ)).mul_left e.norm).of_eq
  apply Ev.of_forall
  intro
  rw [add_sub_cancel_left, abs_of_pos (mul_pos (by norm_num) (span_pos i)), mul_assoc]
  congr 1
  rw [← Real.norm_of_nonneg (span_pos i).le, ← norm_smul]
  -- Distribute the scalar
  rw [Real.norm_of_nonneg (span_pos i).le, smul_sub, smul_smul, mul_left_comm,
    mul_inv_cancel₀ (span_pos i).ne', mul_one]

end

variable [Scale]

omit [Device] in
private lemma mm {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fact Scale.Ok] {a b : Hy ℝ} {x : Hy (Matrix I J ℝ)} {y : Hy (Matrix J K ℝ)}
    (hx : Cost a x) (hy : Cost b y) : Cost (a+b) (x*y) :=
  (((Cost.const (E := ℝ) _).mul_left hx.norm).mul hy.norm).of_le
    (.of_forall (matrixMulB.le_opNorm₂ x y))

omit [Device] in
private lemma continuous_of_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Hy ℕ} {p a : Hy ℝ} {f : Hy (ℝ → E)} (h : ∀ t : Hy ℝ, Jet k p a f t) :
    Ev (Continuous f) := by
  simp only [continuous_iff_continuousAt]
  exact ev_forall.mpr fun t => (h t).cd.mono fun h => h.continuousAt

variable [Playback] [RatesOk] [RedRead] [Motor] [MotorOK]

omit [Scale] [RatesOk] [Motor] [MotorOK] in
private def load := fun [UIdx] (i : ℤ) (g t : ℝ) =>
  factor i g t • Bridge.proj (cal.labelStack i) (origin i) t

private lemma proj_jet {i : Hy ℤ} (hi : AliveStack i) (t : Hy ℝ) :
    Jet pulseJets 0 0 (Bridge.proj (cal.labelStack i) (origin i)) t := by
  have := hi.ok.fact
  have sk : Std YY pulseJets := by upar
  have sl := ((MotorOK.run hi.plate).slow_jet t).of_le (j := pulseJets)
    (.of_forall (Nat.le_add_right ..))
  have r := bound_rate_ω (u := sub) (rates (cal.labelStack i))
  have rot : Jet pulseJets 0 0 (fun u => (rates (cal.labelStack i)).rot (origin i - u)) t := by
    refine jet_rot ?_ ?_ sk
    · exact (Cost.of_one (r.trans ((RatesOk.bound hi.plate).mono level_le_sub))).real_one
    · exact Jet.id_sub.neg.congr (.of_forall (.of_forall (fun _ => by dsimp only; abel)))
  have j := Jet.bilinear matrixMulB rot sl sk
  exact j.congr_cost (.of_forall (zero_add _))

variable [RedOK]

private lemma load_jet {i : Hy ℤ} (hi : AliveStack i) {g t : Hy ℝ} (ht : Mic ρ g t) :
    Jet 1 0 0 (load i g) t := by
  have := hi.ok.fact
  exact (((factor_jet hi ht.lim).smul (proj_jet hi t) (by upar)).congr_cost
    (.of_forall (zero_add _))).of_le (by upar)

/-- A nearly single-tick pulse bills through order `r`. -/
theorem charge_bill {i : Hy ℤ} {g r : Hy ℝ} {d : Hy ℕ} {v : Hy Shot} {q : Hy Lines}
    (hi : AliveStack i) (range : Ev (start i ≤ g ∧ g + 3*span i ≤ stop i))
    (hd : Std YY d)
    (hv : Cost (r-ρ) v)
    (hp : Lines.Pays d r (q - Lines.head v)) (z : Hy Mono) :
    Cost r (charge i (pulse i g d q) z -
      (RedRead.mixed (cal.labelStack i) g)⁻¹ •
        (Bridge.proj (cal.labelStack i) (origin i) g * v.coeff z)) := by
  have := hi.ok.fact
  refine charged range ?_ ?_ ?_
  · have paid : Lines.Pays d (r-ρ) q := fun b n hn =>
      (Lines.Pays.head hv b n hn).of_diff ((hp b n hn).mono
        ((show Ev (0 ≤ ρ) from by upar).mono fun h => sub_le_self _ h))
    exact ((continuous_of_jets (pulse_jet hi hd paid g)).and
      (continuous_of_jets (proj_jet hi))).mono fun h =>
        h.2.matrix_mul ((WOp.coeffL z).continuous.comp h.1)
  · exact .of_forall (fun t ht => by simp [pulse_off d q ht])
  intro t ht
  have mic := mic_of_slit hi ht
  have load_cost : Cost 0 (load i g t) := (load_jet hi mic).val
  have load_err : Cost ρ (load i g t - load i g g) :=
    (mic.of_jet (fun _ hx => load_jet hi hx)
      (b := ρ) (by upar) (by upar) (by upar)).2
  have cv := (Lines.Pays.head (d := d) hv).typed hd (coord i g t)
  have cq := hp.typed hd (coord i g t)
  have get {a : Hy ℝ} {w : Hy Shot} (h : Cost a w) : Cost a (w.coeff z) :=
    h.of_norm_le (.of_forall (w.norm_coeff_le z))
  have tail := mm load_cost (get cq.val)
  have bill := mm load_err (get cv.val)
  refine ((tail.mono (b := r) (.of_forall (zero_add _).symm.le)).add
    (bill.mono (.of_forall (add_sub_cancel ..).symm.le))).congr (.of_forall ?_)
  intro
  rw [Lines.chime_sub, WOp.coeff_sub, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel,
    Lines.chime_head, WOp.coeff_smul, Matrix.mul_smul]
  simp only [load, factor_at, pulse_apply, WOp.coeff_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_inv_smul₀ (span_pos i).ne']

end Timeline

namespace Timeline

private def clamp (s : ℝ) := min (max s 1) 2

private lemma clamp_ok (s : ℝ) : clamp s ∈ slit :=
  ⟨le_min (le_max_right ..) (by norm_num), min_le_right ..⟩

variable [Device]

private def touch : Hy (ℤ → ℝ → ℝ → ℝ) :=
  fun i g t => g + span i * clamp (coord i g t)

private lemma touch_slit [UIdx] (i g t) : coord i g (touch i g t) ∈ slit := by
  rw [touch,coord,add_sub_cancel_left,inv_mul_cancel_left₀ (span_pos _).ne']
  exact clamp_ok _

private lemma touch_eq [UIdx] {i g t} (h : coord i g t ∈ slit) : touch i g t = t := by
  rw [touch,clamp,max_eq_left h.1,min_eq_left h.2,coord,mul_inv_cancel_left₀ (span_pos _).ne',
    add_sub_cancel]

variable [Session] {W : Work} {i : Var ℤ}

section
variable [DeviceOK] [RpowAPI]

lemma span_comp (hi : PrintHere W i) : Comp (plan .low) W (span i) := by
  have st : Std TicketLvl (giant 1140) := by upar
  refine h_pow_comp hi (.mono (by upar) Precision.low.min) ((Comp.nat_std st).inv ?_)
  exact fun _ => .of_le (.of_forall zero_le_one) (by upar)

lemma span_inv_comp (hi : PrintHere W i) : Comp (plan .low) W (span i)⁻¹ := by
  refine (span_comp hi).inv fun h => ?_
  have eq := span_exact (hi.alive h)
  exact (Precision.low.hh_rpow (.mono (by upar) Precision.low.min)).2.trans
    (eq.lower.mono Precision.low.sub_le)

end

variable [Playback] [RatesExec]

lemma drift_comp (hi : PrintHere W i) : Comp (plan .low) W (drift i) := by
  have c := RatesExec.run hi.plate
  exact c.κ.sub (.sub .one (((c.b_rate.app 0).add (c.b_rate.app 1)).div .ofNat
    fun _ => .of_le (.of_forall zero_le_one) (.of_forall (by intro; norm_num))))

variable [RatesOk] [DeviceOK] [RpowAPI] [RedRead] [RedOK]

theorem pulse_comp (hi : PrintHere W i) {d : Hy ℕ} (hd : Std (plan .low).k d)
    {q : Var Lines} (hq : ∀ (b : Hy Bool) (n : Hy ℕ),
      Ev (n ≤ d) → CompW (plan .low) W (q b n))
    {g t : Var ℝ} (ht : Comp (plan .low) W (t-g))
    (mix : ∀ u : Var ℝ, Comp (plan .low) W (u-g) → Here W (coord i g u ∈ slit) →
      Comp (plan .low) W (RedRead.mixed (cal.labelStack i) u)) :
    CompW (plan .low) W (pulse i g d q t) := by
  have ci := span_inv_comp hi
  have cc : Comp (plan .low) W (coord i g t) := ci.mul ht
  let u : Var ℝ := touch i g t
  have cu : Comp (plan .low) W (u-g) :=
    ((span_comp hi).mul ((cc.max .one).min .ofNat)).congr (.of_all (add_sub_cancel_left ..).symm)
  have m := mix u cu (.of_all (touch_slit ..))
  have cm := m.inv fun h =>
    ((RedOK.geom (hi.alive h).plate).mixed u).2.mono (level_le_sub.trans Precision.low.sub_le)
  have cf : Comp (plan .low) W (factor i g u) := by
    refine cm.mul (((drift_comp hi).mul cu).exp fun h => ?_)
    have hm := mic_of_slit (hi.alive h) (g := g) (t := u) (.of_forall (touch_slit ..))
    have bw := Warm.of_lim (x := drift i * (u-g))
      ((drift_lim (hi.alive h)).mul_left hm.lim).abs
    have be := bw.limited (.const Real.exp)
      (.of_forall (fun _ _ => Real.continuous_exp.continuousAt))
    refine Budget.Bound.mono ?_ (level_le_sub.trans Precision.low.sub_le)
    unfold Lim at be
    ugrow [be]
  refine (((Lines.chime_comp hd hq cc).smul cf).smul ci).congr (.of_all ?_)
  intro _ _
  rw [pulse_apply]
  dsimp only [u]
  by_cases h : coord i g t ∈ slit
  · rw [touch_eq h]
  · rw [Lines.chime_off d q h, smul_zero, smul_zero, smul_zero, smul_zero]

end Timeline

/-! ## Reading these pulses

We take a score in two colors depending polynomially on the normalized
reader field. Assemble the column and first variation. In dark columns,
the first bill comes via linearization of a leading term
(proportional to telemetry on the normalized input).
-/

abbrev Score := Fld → Lines

namespace Score

open Timeline

section

variable [Device]

/-- Nominal and variation at the writing job; still in polynomial form. -/
def nom (f : Score) : Lines := f 0

def var : Hy (ℤ → Lane → Score → Fld →ₗ[ℝ] Lines) :=
  fun i l f => LinearMap.pi fun b => LinearMap.pi fun n =>
    (readAD (fun m => f m b n)).comp (rd i l)

variable [Playback] [RedRead]

def castNom : Hy (ℤ → ℝ → ℕ → Score → ℝ → Shot) :=
  fun i g d f => pulse i g d (nom f)

def castVar : Hy (ℤ → Lane → ℝ → ℕ → Score → Fld →ₗ[ℝ] (ℝ → Shot)) :=
  fun i l g d f => (pulse i g d).comp (var i l f)

/-- Turn a collection of jobs into a pulse package. -/
@[instance_reducible]
def castAll (mark : Hy (ℤ → Lane → V 4)) (d : Hy ℕ) (f : Hy (ℤ → Lane → Score)) :
    Pulse where
  mark := mark
  nom := fun i l => castNom i (mark i l 0) d (f i l)
  var := fun i l => castVar i l (mark i l 0) d (f i l)

end

section
variable [Scale] {d : Hy ℕ} {f : Hy Score}

/-- Unit tests. -/
structure Good (d : Hy ℕ) (f : Hy Score) : Prop where
  depth : Ev (∀ m b n, n ≤ d → (f m b n).depth ≤ pulseDepth)
  poly (b : Hy Bool) (n : Hy ℕ) : Ev (n ≤ d) → ReadPoly (fun m => f m b n)
  pays (m : Hy Fld) : ReadCost 0 m → Lines.Pays d 0 (f m)

lemma Good.nom_depth (hf : Good d f) : Ev (∀ b n, n ≤ d → (nom f b n).depth ≤ pulseDepth) :=
  hf.depth.mono fun h => h 0

lemma Good.nom_price (hf : Good d f) : Lines.Pays d 0 (nom f) :=
  hf.pays _ .zero

/-- Polynomial test can be verified entrywise at finite standard depth. -/
lemma poly_shot {w : Hy (Fld → Shot)}
    (depth : Ev (∀ m, (w m).depth ≤ pulseDepth))
    (coeff : ∀ z : Hy Mono, Ev (z.depth ≤ pulseDepth) →
      ReadPoly (fun m => (w m).coeff z)) :
    ReadPoly w := by
  intro m hm
  let g : Hy (Mono → ℝ → Shot) :=
    fun z t => WOp.single z ((w (m t)).coeff z)
  have hp : APoly (fun t => ∑ z ∈ Mono.box pulseDepth, g z t) :=
    APoly.sum (f := g) (fun z hz => (coeff z (hz.mono Mono.mem_box.mp) _ hm).map (WOp.singleₗ z))
  exact hp.congr fun t _ => depth.mono (fun h => WOp.sum_box (h _))

private lemma ad_depth [Fact Scale.Ok] {w : Hy (Fld → Shot)}
    (hd : Ev (∀ m, (w m).depth ≤ pulseDepth)) (hp : ReadPoly w)
    {m : Hy Fld} {a : Hy ℝ} (hm : ReadCost a m) :
    Ev ((readAD w m).depth ≤ pulseDepth) := by
  obtain ⟨u,hu,he⟩ := hm.factor scaleOk
  let cut : Hy (Shot →ₗ[ℝ] Shot) := WOp.cut fun z => z.depth ≤ pulseDepth
  filter_upwards [hd,he,hp.ad hu,(hp.ray hu).coeff_map cut 1] with _ depth e ad eq
  have c : (fun t : ℝ => cut (w (t • u))) = (fun t => w (t • u)) :=
    funext (fun t => (WOp.depth_le.mp (depth _)).cut_eq)
  rw [c] at eq
  rw [e,map_smul,ad,eq]
  exact (WOp.depth_smul ..).trans (WOp.depth_le.mpr (WOp.on_cut _ _))

variable [Device] [Meter] [ListenAPI] {i : Hy ℤ} {l : Hy Lane} {n : Hy Fld} {a : Hy ℝ}

lemma Good.var_depth (hf : Good d f) (hj : Job i l) (hn : Reads i l a n) :
    Ev (∀ b j, j ≤ d → (var i l f n b j).depth ≤ pulseDepth) := by
  have := hj.year.ok.fact
  exact ev_forall.mpr fun b => ev_forall.mpr fun j => ev_imp.mpr fun h =>
    ad_depth ((hf.depth.and h).mono fun ⟨hd,hle⟩ m => hd m b j hle)
      (hf.poly b j h) (ListenAPI.rd_cost hj hn)

lemma Good.var_price (hf : Good d f) (hj : Job i l) (hn : Reads i l a n) :
    Lines.Pays d (a-1) (var i l f n) := by
  intro b j h
  simpa only [mul_one] using!
    (hf.poly b j h).ad_bound hj.year.ok (fun m hm => (hf.pays m hm b j h).bound_one)
      (ListenAPI.rd_cost hj hn)

variable [Playback] [RatesOk] [RedRead] [RedOK]

/-- In actual replay we may use the nonlinear score. -/
lemma Good.compare (hf : Good d f) (hd : Std YY d) (hj : Job i l) (hn : ValidN n)
    (g t : Hy ℝ) :
    Cost (2*(nCost-1)-ρ)
      (pulse i g d (f (rd i l n)) t - (castNom i g d f t + castVar i l g d f n t)) := by
  let m : Hy Fld := rd i l n
  have pay : Lines.Pays d (2*(nCost-1)) (f m - nom f - var i l f n) := by
    intro b j h
    refine ((hf.poly b j h).quadratic hj.year.ok
      (fun u hu => (hf.pays u hu b j h).bound_one)
      (by upar)
      (ListenAPI.rd_cost hj (ListenAPI.valid_reads hn))).trans (.of_ev_eq ?_)
    exact hj.year.ok.pos.mono (fun hp => by dsimp only; rw [mul_one, two_mul, Real.rpow_add hp, sq])
  exact (Cost.of_bound (pulse_jet hj.year hd pay g t).val).congr
    (.of_forall (by intro; rw [sub_add_eq_sub_sub, map_sub, map_sub]; rfl))

end

/-! ### Linear term for dark columns -/

private lemma ap_linear (w : Shot) :
    apCoeff (fun t : ℝ => t • w) 1 = w := by
  simpa using apCoeff_formula (d := 1) (f := fun t : ℝ => t • w)
    (fun j => if j = 1 then w else 0) (.of_forall (fun _ => by simp)) 1

section
variable [Scale]

private lemma ad_err {w : Hy (Fld → Shot)} {r : Hy ℝ} (hp : ReadPoly w)
    {m : Hy Fld} (hm : ReadCost 0 m)
    {v : Hy Shot} (c : ∀ t : Hy ℝ, Arc t → Cost r (w (t • m) - t • v)) :
    Cost r (readAD w m - v) := by
  have lin : APoly (fun t : ℝ => t • v) := APoly.id.smul (.const _)
  have res := (hp.ray hm).sub lin
  refine (Cost.of_bound (res.coeff_bound level_le_sub c 1)).congr ?_
  filter_upwards [hp.ad hm, res.coeff_add lin 1] with _ ad had
  simp only [sub_add_cancel, ap_linear] at had
  rw [ad, had, add_sub_cancel_right]

variable [Device] [Meter]

/-- Leading column. In a dark lane we test the nonlinear reader on
a discounted ball. Polynomiality on rays will give us the variation
on a larger ball. -/
structure Tuned (d : Hy ℕ) (i : Hy ℤ) (l : Hy Lane) (f : Hy Score) (v : Hy Shot)
    : Prop extends Good d f where
  base : Cost 0 v
  ordinary : Ev (l.2 = none) → Lines.Pays d ρ (nom f - Lines.head v)
  dark : Ev (l.2 ≠ none) →
    ∀ m : Hy Fld, ReadCost (0.4 * ι) m →
      Lines.Pays d (1 + 0.4 * ι + ρ) (f m - Lines.head ((h i * listen i l m) • v))

variable [ListenAPI] {d : Hy ℕ} {i : Hy ℤ} {l : Hy Lane} {f : Hy Score} {v : Hy Shot}
  {n : Hy Fld} {a : Hy ℝ}

omit [Meter] [ListenAPI] in
private lemma h_cost (hi : AliveStack i) : Cost 1 (h i) :=
  .of_real (by simp only [Real.rpow_one]; exact (h_same hi).1.mono level_le_sub)

lemma hear_cost (hj : Job i l) (hdark : Ev (l.2 ≠ none)) (hn : Reads i l a n) :
    Cost a (hear i l n) := by
  have := hj.year.ok.fact
  exact (((h_cost hj.year).mul (.of_real (ListenAPI.listen_cost hj hdark
    (ListenAPI.rd_cost hj hn)))).mono (.of_forall (add_sub_cancel ..).symm.le)).of_eq
      (ListenAPI.hear_listen hj hdark n)

lemma Tuned.var_dark (hf : Tuned d i l f v) (hj : Job i l)
    (hdark : Ev (l.2 ≠ none)) (hn : Reads i l a n) :
    Lines.Pays d (a + ρ) (var i l f n - Lines.head (hear i l n • v)) := by
  have := hj.year.ok.fact
  intro b j hle
  let s : Hy ℝ := hh ^ (0.4*ι - (a-1))
  have cs : ExactCost (0.4*ι - (a-1)) s := .base _
  let m : Hy Fld := s • rd i l n
  have cm : ReadCost (0.4*ι) m := (ListenAPI.rd_cost hj hn).smul_to scaleOk cs.upper
  let w : Hy Shot := Lines.head (hear i l n • v) b j
  have small : Cost (1 + 0.4 * ι + ρ)
      (readAD (fun x => f x b j) m - s • w) := by
    refine ad_err (hf.poly b j hle) (cm.mono scaleOk (by upar)) (fun t ht => ?_)
    refine (hf.dark hdark _ (cm.smul_unit (ht.bound sub)) b j hle).congr ?_
    filter_upwards [ListenAPI.listen_smul hj hdark t m,
      ListenAPI.listen_smul hj hdark s (rd i l n), ListenAPI.hear_listen hj hdark n] with _ ht hs he
    have hk : h i * listen i l (t • m) = t * (s * hear i l n) := by
      change listen i l m = _ at hs
      rw [ht,hs,he]; ring
    dsimp only [Pi.sub_apply]
    rw [hk,mul_smul,mul_smul,Lines.head_smul, Lines.head_smul]; rfl
  refine (((cs.inv.cost).smul small).mono (.of_forall ?_)).congr ?_
  · intro; exact le_of_eq (by ring)
  · filter_upwards [cs.pos] with _ hp
    dsimp only [m]
    rw [map_smul, ← smul_sub, inv_smul_smul₀ hp.ne']
    rfl

lemma Tuned.nom_price (hf : Tuned d i l f v) (hj : Job i l) :
    Lines.Pays d (nomPrice l) (nom f) := by
  have := hj.year.ok.fact
  by_cases h : Ev (l.2 = none)
  · exact hf.toGood.nom_price.mono (h.mono fun h => (ite_eq_left h).le)
  have dark := ev_not.mpr h
  have e := (hf.dark dark 0 .zero).mono (a' := nomPrice l) <| by
    have hr : Ev (1 + 10*q0 ≤ 1 + 0.4*ι + ρ) := by upar
    exact (dark.and hr).mono fun ⟨hd,hr⟩ => le_trans (ite_eq_right hd).le hr
  intro b j hj'
  refine (e b j hj').congr ?_
  filter_upwards [ListenAPI.listen_smul hj dark 0 0] with _ h
  simp only [zero_smul, zero_mul] at h
  simp [h,Lines.head,nom]

lemma Tuned.var_price (hf : Tuned d i l f v) (hj : Job i l)
    (hn : Reads i l 0 n) : Lines.Pays d (varPrice l) (var i l f n) := by
  have := hj.year.ok.fact
  by_cases h : Ev (l.2 = none)
  · refine (hf.toGood.var_price hj hn).mono ?_
    have hr : Ev (-1 - q0 / 10 ≤ 0 - 1) := by upar
    exact (h.and hr).mono fun ⟨hd,hr⟩ => le_trans (ite_eq_left hd).le hr
  have dark := ev_not.mpr h
  suffices Lines.Pays d 0 (var i l f n) from this.mono (dark.mono fun h => (ite_eq_right h).le)
  intro b j hj'
  exact (Lines.Pays.head ((hear_cost hj dark hn).smul_left hf.base) b j hj').of_diff
    ((hf.var_dark hj dark hn b j hj').mono (by upar))

variable [Playback] [RatesOk] [RedRead] [RedOK]

lemma Tuned.fires_nom [Pulse] (hf : Tuned d i l f v) (hj : Job i l) (hd : Std YY d) :
    Fires i l (nomPrice l) (castNom i (Pulse.mark i l 0) d f) :=
  fires l hj.year hd hf.nom_depth (hf.nom_price hj)

lemma Tuned.fires_var [Pulse] (hf : Tuned d i l f v) (hj : Job i l) (hd : Std YY d)
    (hn : Reads i l 0 n) :
    Fires i l (varPrice l) (castVar i l (Pulse.mark i l 0) d f n) :=
  fires l hj.year hd (hf.var_depth hj hn) (hf.var_price hj hn)

variable [Motor] [MotorOK] {g : Hy ℝ}

/-- Leading projected coefficient for the launched impulse. -/
def invoice : Hy (ℤ → ℝ → Shot → Mono → Matrix TT Unit ℝ) :=
  fun i g v z =>
    (RedRead.mixed (cal.labelStack i) g)⁻¹ •
      (Bridge.proj (cal.labelStack i) (origin i) g * v.coeff z)

omit [ListenAPI] in
lemma Tuned.nom_bill (hf : Tuned d i l f v) (hj : Job i l) (hd : Std YY d)
    (range : Ev (start i ≤ g ∧ g + 3*span i ≤ stop i)) (ho : Ev (l.2 = none)) (z : Hy Mono) :
    Cost (10*q0) (charge i (castNom i g d f) z - invoice i g v z) := by
  have := hj.year.ok.fact
  exact (charge_bill hj.year range hd (hf.base.mono (by upar)) (hf.ordinary ho) z).mono (by upar)

lemma Tuned.var_bill (hf : Tuned d i l f v) (hj : Job i l) (hd : Std YY d)
    (range : Ev (start i ≤ g ∧ g + 3*span i ≤ stop i)) (hdk : Ev (l.2 ≠ none))
    (hn : Reads i l (-q0) n) (z : Hy Mono) :
    Cost (10*q0) (charge i (castVar i l g d f n) z - hear i l n • invoice i g v z) := by
  have := hj.year.ok.fact
  have cv := (hear_cost hj hdk hn).smul_right hf.base
  refine ((charge_bill hj.year range hd (cv.mono (by upar)) (hf.var_dark hj hdk hn) z).mono
    (by upar)).congr (.of_forall ?_)
  intro
  rw [invoice,WOp.coeff_smul,Matrix.mul_smul, smul_comm _ (hear i l n)]
  rfl

end

/-! ## Execution with AD

The nonlinear algorithm outputs word coefficients over reader samples.
We linearly extract the AD word (one matrix coefficient at a time).
-/

section

variable [Device] [Session]
  {d : Hy ℕ} {W : Work} {i : Var ℤ} {f : Var Score}

/-- Score box computable at low execution precision. -/
structure Runs (d : Hy ℕ) (W : Work) (i : Var ℤ) (f : Var Score) : Prop where
  good [Point] : Active W → Good d f
  eval {m : Var Fld} : ReadExec .low W (start i) m →
    ∀ (b : Hy Bool) (n : Hy ℕ), Ev (n ≤ d) →
    CompW (plan .low) W (f m b n)

variable [ReaderExecAPI]

lemma Runs.ad (hf : Runs d W i f) {m : Var Fld} (hm : ReadExec .low W (start i) m)
    (b : Hy Bool) {j : Hy ℕ} (hj : Ev (j ≤ d)) :
    CompW (plan .low) W (readAD (fun x => f x b j) m) := by
  let w : Var (Fld → Shot) := fun x => f x b j
  have poly [Point] (h : Active W) : ReadPoly w := (hf.good h).poly b j hj
  refine ⟨fun h => ?_,fun z _ => ?_⟩
  · have := session_ok.fact
    have deep : Ev (∀ x, (w x).depth ≤ pulseDepth) :=
      ((hf.good h).depth.and hj).mono fun ⟨hd,hj⟩ x => hd x b j hj
    exact (show Std ReaderLvl pulseDepth by upar).of_le
      (ad_depth deep (poly h) (hm.unit h))
  let L := fun [UIdx] => (WOp.coeffL (m := EAlg.SymIx) (n := Unit) z).toLinearMap
  let path : Var (ℝ → Matrix EAlg.SymIx Unit ℝ) := fun t => L (w (t • m))
  have c : Comp (plan .low) W (apCoeff path 1) := by
    refine comp_apCoeff (f := path)
      (fun h => ((poly h).ray (hm.unit h)).map L) (fun t a ct => ?_) 1
    exact (hf.eval ⟨hm.comp.smul ct,fun h => (hm.unit h).smul_unit (a.bound sub)⟩ b j hj).coeff z
  exact c.congr (.of fun h => by
    filter_upwards [(poly h).ad (hm.unit h), ((poly h).ray (hm.unit h)).coeff_map L 1]
      with _ ad eq
    exact eq.trans (congrArg L ad.symm))

variable [DeviceOK] [Meter] [ListenAPI]

lemma Runs.var_comp (hf : Runs d W i f) (hi : PrintHere W i) {l : Hy Lane}
    (hl : Ev (l ∈ active)) {n : Var Fld} (hn : FieldExec W (start i) n)
    (b : Hy Bool) (j : Hy ℕ) (hj : Ev (j ≤ d)) :
    CompW (plan .low) W (var i l f n b j) := by
  have c := hf.ad (ListenAPI.rd_exec hi hl hn) b hj
  have inv : Comp (plan .low) W (h i)⁻¹ := (h_comp hi).inv fun a =>
    Precision.low.hh_same.2.trans
      ((h_same (hi.alive a)).2.mono (level_le_sub.trans Precision.low.sub_le))
  refine (c.smul inv).congr (.of_all ?_)
  intro _ _
  rw [map_smul, inv_smul_smul₀ (h_pos _).ne']
  rfl

end

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun
