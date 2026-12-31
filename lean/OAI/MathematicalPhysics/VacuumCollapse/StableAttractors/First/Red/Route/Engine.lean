module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Integrals
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Energy for cocycle transport

[V] C1.4: the abstract smooth regime set up in `Rig`.
Main result: `Engine.run`; application-ready forms: `Engine.static`,
`tail_decay`.

The storage function (`tank`) evolves by a differential inequality IN
physical space (on the packing space `Y`); integrate it to estimate on
each side without ever changing variables across a hitting set. Then
prolong the entire setup to a gradient, trading in a unit of decay
budget and lowering the target Sobolev order by one; this handles all
higher orders by induction.

Only after the base case pass from classical uniform estimates to
sequence notation: then read `ℋ` as sequences, `Ev` as "eventually"
(ultrafilter), and `O k j u b` as the period Sobolev norm of order
`j` controlled by a standard constant times `b`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route

set_option autoImplicit false

open scoped Accelerate FastCLM

open Filter Topology Function
open Gear hiding norm C

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {d : ℕ}

section Base

variable {k : ℕ} {a : Rig E} {y : Y}

variable {u : X d → E} in
theorem Fine.has [FiniteDimensional ℝ E] (h : Fine k u) (s : ℝ) : Has k s u :=
  (show Gear.C ⊤ u from ⟨h.zero, h.reg⟩).has_top (funext h.per)

/-! ## Pointwise energy identity -/

/-- Smooth history of fields supported in the strip. -/
structure Play (k : ℕ) (u : ℝ → Y → E) : Prop where
  band (t) : Band k (u t)
  joint (t y) : y ≠ 0 → Joint u t y

/-- Equation at an instant (the `σ`-equation on a neighborhood of
the corresponding half). Use this for the static problem; also,
taking zero source `f`, for evolving data supported away from launch
(take decreasing `t` for outgoing evolution). -/
structure Tick (k : ℕ) (a : Rig E) (u : ℝ → Y → E) (t : ℝ) (f : Y → E) : Prop where
  band : Band k f
  eq (σ : ℝ) (sign : |σ| = 1) (y : Y) (hy : y ≠ 0) (side : 0 ≤ σ * y 0) :
    ∀ᶠ z in 𝓝 y, a.P (u t) z - σ • dt u t z = f z

theorem play_of_shell {u : ℝ → Y → E} (zero : ∀ t, u t 0 = 0)
    (off : ∀ t y, y ∉ strip → u t y = 0) (per : ∀ t, DSS.Per k (u t))
    (joint : ∀ t y, y ∈ Ω → Joint u t y) : Play k u := by
  have reg t y (hy : y ≠ 0) : Joint u t y := by
    by_cases h : y ∈ strip
    · exact joint _ _ (here hy h)
    have e : uncurry u =ᶠ[𝓝 (t, y)] (fun _ => 0) :=
      ((continuousAt_snd (p := (t, y))).eventually (away h)).mono fun _ => off _ _
    exact contDiffAt_const.congr_of_eventuallyEq e
  exact ⟨fun t => ⟨⟨zero t, fun y hy => (reg t y hy).space, per t⟩, off t⟩, reg⟩

namespace Storage

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Energy stored at a point: see what the vector `w` there will
contribute after flowing outwards for time `t`. Measure in an
auxiliary Hilbert norm (`Q`); account for volume change and include
an extra `exp t` weight. -/
def saved (a : Rig E) (Q : E ≃L[ℝ] H) (σ t : ℝ) (y : Y) (w : E) : ℝ :=
  Real.exp t * (a.J (σ*t) y * ‖Q (a.M (σ*t) y w)‖^2)

variable (Q : E ≃L[ℝ] H) {u : ℝ → Y → E} {σ t K : ℝ} {f : Y → E}

theorem saved_le (hd : Decay 0 K a) (hσ : |σ| = 1) (ht : 0 ≤ t)
    (hy : y ∈ Ω) (side : 0 ≤ σ * y 0) (w) :
    saved a Q σ t y w ≤ Real.exp (-t) * (K * ‖(Q : E →L[ℝ] H)‖^2) * ‖w‖^2 := by
  have j : 0 ≤ a.J (σ*t) y := abs_nonneg _
  let C := ‖(Q : E →L[ℝ] H)‖
  have h := hd y hy (σ*t) (by rw [mul_right_comm]; positivity)
  simp only [abs_mul, abs_of_nonneg ht, hσ, one_mul, mul_zero, pow_zero, mul_one] at h
  calc
    _ ≤ Real.exp t * (a.J (σ*t) y * (C * (‖a.M (σ*t) y‖ * ‖w‖))^2) := by
      unfold saved
      gcongr
      exact ((Q : E →L[ℝ] H).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((a.M _ _).le_opNorm _) (norm_nonneg _))
    _ ≤ _ := by
      rw [show -t = t + (-2*t) by ring, Real.exp_add]
      unfold C
      linear_combination (Real.exp t * C^2 * ‖w‖^2) * h

def tank (a : Rig E) (Q : E ≃L[ℝ] H) (u : ℝ → Y → E) (σ : ℝ) (t : ℝ) (y : Y) :=
  saved a Q σ t y (u t y)

theorem play (h : Law k a) (hu : Play k u) (σ) : Play k (tank a Q u σ) := by
  apply play_of_shell
  · intro t
    simp [tank, saved, (hu.band t).zero]
  · intro t y hy
    simp [tank, saved, (hu.band t).off y hy]
  · intro t y
    unfold tank saved
    rw [(hu.band t).per]
    by_cases ym : y ∈ Ω
    · rw [h.perJ ym, h.perM ym]
    simp [(hu.band t).elsewhere ym]
  · intro t y ym
    have c : CAt ⊤ (fun z => (σ*z.1, z.2)) (t, y) := by unfold CAt; fun_prop
    let p (z : ℝ × Y) := (σ*z.1, z.2)
    have m := ((h.jointM ym (σ*t)).comp (f := p) _ c).clm_apply (hu.joint t y (neHere ym))
    have j := (h.jointJ ym (σ*t)).comp (f := p) _ c
    exact contDiffAt_fst.exp.mul (j.mul ((Q.contDiff.contDiffAt.comp _ m).norm_sq ℝ))

/-- Value at `t+s` after a reverse-flow step, transported back here. -/
def pulled (a : Rig E) (u : ℝ → Y → E) (σ t : ℝ) (y : Y) (s : ℝ) :=
  a.M (σ*s) (a.F (-σ*s) y) (u (t+s) (a.F (-σ*s) y))

/-- Two ways to store that value: flow it directly for `t+s`,
or pull back first (`s`), then flow for `t`. -/
theorem pull_id (h : Law k a) (hy : y ∈ Ω) (s : ℝ) :
    a.J (-σ*s) y * tank a Q u σ (t+s) (a.F (-σ*s) y) =
      Real.exp s * saved a Q σ t y (pulled a u σ t y s) := by
  have b := h.inF hy (-σ*s)
  have e : a.F (σ*s) (a.F (-σ*s) y) = y := by rw [← h.addF hy]; simp [h.zeroF hy]
  have j : a.J (σ*t) y = a.J (σ*(t+s)) (a.F (-σ*s) y) * a.J (-σ*s) y := by
    rw [← h.addJ hy, show σ*(t+s) + -σ*s = σ*t by ring]
  unfold tank saved pulled
  rw [j, mul_add, h.addM b, e, ContinuousLinearMap.comp_apply, Real.exp_add]
  ring

theorem step_d {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {v : F} (d : HasDerivAt g v 0) (r : ℝ) :
    HasDerivAt (fun s => g (r*s)) (r • v) 0 := by
  simpa using! d.scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul r) (by simp)

theorem pull_d (h : Law k a) (hy : y ∈ Ω) (hu : Joint u t y) (σ : ℝ) :
    HasDerivAt (pulled a u σ t y) (dt u t y - σ • a.P (u t) y) 0 := by
  have d := step_d (h.derivF hy) (-σ)
  have e : a.F (-σ*0) y = y := by rw [mul_zero, h.zeroF hy]
  have m : a.M 0 =ᶠ[𝓝 y] fun _ => .id ℝ E := (nhds_here hy).mono fun _ => h.zeroM
  convert! ((h.jointM hy 0).path (mul_zero σ) e
      ((hasDerivAt_id' _).const_mul σ) d).clm_apply
    (hu.path (add_zero t) e ((hasDerivAt_id' _).const_add t) d) using 1
  rw [m.fderiv_eq]
  simp only [Rig.P, grad, smul_apply, dt, mul_one, (h.derivM hy).deriv, fderiv_fun_const,
    Pi.zero_apply, zero_apply, add_zero, mul_zero, h.zeroF hy, h.zeroM hy, one_smul, map_smul,
    ContinuousLinearMap.id_apply, smul_zero]
  module

/-- Completing the square in the derivative; the extra exponential
lets us pay only for `v` itself (this will be the source). -/
theorem saved_d {w : ℝ → E} {v : E} (d : HasDerivAt w v 0) :
    ∃ r : ℝ, -saved a Q σ t y v ≤ r ∧
      HasDerivAt (fun s => Real.exp s * saved a Q σ t y (w s)) r 0 := by
  unfold saved
  refine ⟨_, ?_, (Real.hasDerivAt_exp _).mul ((((Q.hasFDerivAt.comp_hasDerivAt _
    ((a.M _ _).hasFDerivAt.comp_hasDerivAt _ d)).norm_sq).const_mul _).const_mul _)⟩
  have j : 0 ≤ a.J (σ*t) y := abs_nonneg _
  have e := sq_nonneg ‖Q (a.M (σ*t) y (w 0)) + Q (a.M (σ*t) y v)‖
  rw [norm_add_sq_real] at e
  simp only [Real.exp_zero, one_mul, comp_apply, ContinuousLinearEquiv.coe_coe]
  linear_combination (Real.exp t * a.J (σ*t) y) * e

/-- Divergence of `r ℓ v`. -/
def advect (a : Rig E) (r : Y → ℝ) (y : Y) :=
  fluxDiv a.v y * r y + grad r y (a.v y)

/-- Along the reverse-flow curve, the transported vector has derivative
`-σ f`. Differentiating `pull_id` and using the extra exponential weight. -/
theorem energy (h : Law k a) (hu : Play k u) (ht : Tick k a u t f)
    (hσ : |σ| = 1) (hy : y ≠ 0) (side : 0 ≤ σ * y 0) :
    σ * advect a (tank a Q u σ t) y - saved a Q σ t y (-σ • f y) ≤
      dt (tank a Q u σ) t y := by
  have w := play Q h hu σ
  by_cases hs : y ∈ strip
  · have ym := here hy hs
    have d := (step_d (h.derivJ ym) (-σ)).mul ((w.joint t y hy).path (add_zero t)
      (by simp [h.zeroF ym]) ((hasDerivAt_id' _).const_add t) (step_d (h.derivF ym) (-σ)))
    have b := pull_d h ym (hu.joint t y hy) σ
    have rhs : dt u t y - σ • a.P (u t) y = -σ • f y := by
      rw [← (ht.eq _ hσ _ hy side).self_of_nhds, neg_smul, smul_sub, smul_smul, ← sq,
        ← sq_abs, hσ, one_pow, one_smul, neg_sub]
    rw [rhs] at b
    obtain ⟨r, l, b⟩ := saved_d (a := a) (σ := σ) (t := t) (y := y) Q b
    rw [← d.unique (b.congr_of_eventuallyEq (Eventually.of_forall fun _ => pull_id Q h ym _))] at l
    simp only [add_zero, mul_zero, h.zeroF ym, h.zeroJ ym, map_smul, smul_eq_mul] at l
    simp only [advect, grad, smul_apply]
    linear_combination l
  · simp [advect, dt, (w.band _).off y hs, (w.band t).grad.off y hs, saved, ht.band.off y hs]

/-! ## Half-period energy balance -/

abbrev half (k : ℕ) := @DSS.periodHalf 6 k
abbrev whole (k : ℕ) := DSS.periodIntegral (d := d) (E := ℝ) k
abbrev Good (f : X d → ℝ) := ∀ x, x ≠ 0 → ContinuousAt f x

theorem adv_ibp (h : Law k a) {r : Y → ℝ} (hr : Fine k r) (hσ : |σ| = 1) :
    Good (advect a r) ∧ half k σ (advect a r) =
      -σ * whole k (launch (fun y => a.v y 0 * r y)) := by
  let f (i : Fin 7) (y) := a.v y i * r y
  have fine (i) : Fine k (f i) :=
    (h.speed.clm (.proj i)).bilin hr (ContinuousLinearMap.mul ℝ ℝ)
  let F i y := DSS.rpd i (f i) y - (6:ℕ) * (y i / len y) * f i y
  have c (i) : Good (F i) := by
    intro y hy
    have a : CAt ⊤ (fun y => grad (f i) y (axis Y i)) y :=
      ((fine i).grad.reg _ hy).clm_apply contDiffAt_const
    have ratio : ContinuousAt (fun y : Y => y i / len y) y := by
      fun_prop (disch := exact len_ne_zero.mpr hy)
    exact a.continuousAt.sub ((continuousAt_const.mul ratio).mul ((fine i).reg _ hy).continuousAt)
  have e : advect a r = ∑ i, F i := by
    ext y
    rw [Finset.sum_apply]
    by_cases hy : y = 0
    · simp [hy, F, advect, hr.zero, DSS.rpd]
    have d (i) : DifferentiableAt ℝ (fun y => a.v y i) y :=
      differentiableAt_pi.mp (h.speed.diff hy) i
    simp only [advect, F, fluxDiv, DSS.rpd, f, grad, pd_mul _ (d _) (hr.diff hy),
      smul_apply]
    rw [fderiv_eq_sum r]
    rw [Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_apply i (h.speed.diff hy) i]
    simp only [Pi.smul_apply, smul_eq_mul, Axes.coord_pi, StableAttractors.pd, Nat.cast_ofNat]
    ring
  rw [e]
  constructor
  · intro y hy
    have : ∀ i, ContinuousAt (F i) y := fun i => c i y hy
    rw [Finset.sum_fn]
    fun_prop
  · have j (i) : @DSS.periodHalf 6 k σ (F i) =
        if i = 0 then -σ * whole k (launch (f i)) else 0 :=
      DSS.periodHalf_ibp hσ (fine i).per (fun y hy => ((fine i).reg y hy).lower le_top) i
    unfold half
    rw [DSS.periodHalf_sum _ _ _ _ (fun i _ => c i)]
    change _ = -σ * whole k (launch (f 0))
    simp [j]

def size (r : X d → E) (y) := ‖r y‖^2

theorem size_c {r : X d → E} (hr : Fine k r) : Good (size r) :=
  fun y hy => (hr.reg y hy).continuousAt.norm.pow _

theorem Good.mul {r : X d → ℝ} (hr : Good r) (c : ℝ) : Good (c • r) :=
  fun y hy => continuousAt_const.mul (hr y hy)

/-- Energy integrated over a half period; the divergence
contributes only a launch flux. -/
theorem half_step (h : Law k a) (hd : Decay 0 K a) (hK : 0 ≤ K) (hu : Play k u)
    (ht : Tick k a u t f) (hσ : |σ| = 1) (t0 : 0 ≤ t) :
    let R := tank a Q u σ
    let C := Real.exp (-t) * (K * ‖(Q : E →L[ℝ] H)‖^2)
    half k σ (R t) ≤ C * half k σ (size (u t)) ∧
      0 ≤ half k σ (dt R t) + C * half k σ (size f) + 2 * C * whole k (size (launch (u t))) := by
  intro R C
  have w : Play k R := play Q h hu σ
  have cw : Good (R t) := fun y hy => ((w.band t).reg y hy).continuousAt
  have c0 : 0 ≤ C := by unfold C; positivity
  have b y (hy : y ≠ 0) (side : 0 ≤ σ * y 0) : R t y ≤ C * size (u t) y := by
    by_cases s : y ∈ strip
    · exact saved_le Q hd hσ t0 (here hy s) side _
    · rw [(w.band _).off y s]; unfold size; positivity
  constructor
  · unfold half
    rw [← DSS.periodHalf_smul]
    exact DSS.periodHalf_mono k σ cw ((size_c (hu.band t).toFine).mul C) b
  have cd : Good (dt R t) := fun y hy => (w.joint _ _ hy).dtime.space.continuousAt
  have cf := (size_c ht.band.toFine).mul C
  obtain ⟨ca, eq⟩ := adv_ibp h (w.band t).toFine hσ
  let g := launch (fun y => a.v y 0 * R t y)
  have l : -(whole k g) ≤ half k σ (dt R t) + C * half k σ (size f) := by
    have l0 : -(whole k g) = σ * half k σ (advect a (R t)) := by
      rw [eq]; unfold g
      rw [← mul_assoc, mul_neg, ← pow_two, ← sq_abs, hσ]; ring
    rw [l0]
    unfold half
    rw [← DSS.periodHalf_smul, ← DSS.periodHalf_smul, ← DSS.periodHalf_add k σ cd cf]
    refine DSS.periodHalf_mono k σ (ca.mul σ) (fun y hy => (cd y hy).add (cf y hy)) ?_
    intro y hy side
    apply (sub_le_iff_le_add.mp (energy Q h hu ht hσ hy side)).trans
    refine add_le_add_right ?_ _
    by_cases s : y ∈ strip
    · simpa [norm_smul, hσ, size, C] using saved_le Q hd hσ t0 (here hy s) side (-σ • f y)
    · simp [ht.band.off y s, size, saved]
  suffices whole k g ≤ 2 * C * whole k (size (launch (u t))) by linarith only [l, this]
  have cg : Good g := fun x hx => (continuousAt_pi.mp
    (h.speed.launch.reg _ hx).continuousAt 0).mul ((w.band t).toFine.launch.reg _ hx).continuousAt
  rw [← smul_eq_mul (2*C)]
  unfold whole
  rw [← DSS.periodIntegral_smul]
  refine DSS.periodIntegral_mono k cg ((size_c (hu.band t).toFine.launch).mul _) ?_
  intro x hx
  have hx' := (endpt x).mpr hx
  have vx := h.time _ hx'
  simp only [g, launch, Pi.smul_apply, smul_eq_mul, size, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (b _ hx' (by simp))
    (le_trans (by norm_num) vx.1)).trans (mul_le_mul_of_nonneg_right vx.2
      (by unfold size; positivity))

/-- Total stored energy. -/
def bill (k : ℕ) (a : Rig E) (Q : E ≃L[ℝ] H) (u : ℝ → Y → E) (t : ℝ) :=
  half k 1 (tank a Q u 1 t) + half k (-1) (tank a Q u (-1) t)

def L2 (k : ℕ) (f : X d → E) := whole k (size f)

theorem split {r : Y → ℝ} (hr : Good r) :
    whole k r = half k 1 r + half k (-1) r := DSS.periodIntegral_eq_half_add k hr

theorem start (h : Law k a) (hu : Play k u) :
    L2 k (u 0) ≤ ‖(Q.symm : H →L[ℝ] E)‖^2 * bill k a Q u 0 := by
  let r (y) := ‖Q (u 0 y)‖^2
  have c : Good r := fun y hy =>
    (Q.continuous.continuousAt.comp ((hu.band _).reg y hy).continuousAt).norm.pow _
  have e (σ) : tank a Q u σ 0 = r := by
    ext y
    by_cases ym : y ∈ Ω
    · simp [tank, saved, r, h.zeroJ ym, h.zeroM ym]
    · simp [tank, saved, r, (hu.band _).elsewhere ym]
  rw [bill, e, e, ← split c, ← smul_eq_mul]
  unfold whole
  rw [← DSS.periodIntegral_smul]
  refine DSS.periodIntegral_mono k (size_c (hu.band _).toFine) (c.mul _) (fun y _ => ?_)
  simp only [size, Pi.smul_apply, smul_eq_mul, r, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  simpa using (Q.symm : H →L[ℝ] E).le_opNorm (Q (u 0 y))

theorem bill_d (h : Law k a) (hu : Play k u) (t) :
    HasDerivAt (bill k a Q u)
      (half k 1 (dt (tank a Q u 1) t) + half k (-1) (dt (tank a Q u (-1)) t)) t := by
  have d (σ) := DSS.periodHalf_deriv k σ t (p := tank a Q u σ)
    (fun y hy => ((play Q h hu σ).joint t y hy).lower le_top)
  exact (d 1).add (d (-1))

theorem bill_step (h : Law k a) (hd : Decay 0 K a) (hK : 0 ≤ K) (hu : Play k u)
    (ht : Tick k a u t f) (t0 : 0 ≤ t) :
    let C := Real.exp (-t) * (K * ‖(Q : E →L[ℝ] H)‖^2)
    let r := bill k a Q u
    r t ≤ C * L2 k (u t) ∧
      -C * (L2 k f + 4 * L2 k (launch (u t))) ≤ deriv r t := by
  dsimp only [L2]
  have p := half_step Q h hd hK hu ht (σ := 1) (by norm_num) t0
  have m := half_step Q h hd hK hu ht (σ := -1) (by norm_num) t0
  constructor
  · rw [split (size_c (hu.band t).toFine), mul_add]
    exact add_le_add p.1 m.1
  · rw [(bill_d Q h hu t).deriv, split (size_c ht.band.toFine)]
    linear_combination p.2 + m.2

end Storage

/-! ## Base case -/

def allowance (b t : ℝ) := Real.exp (t/4) * b

theorem allowance_add (b s t : ℝ) :
    allowance b (s+t) = allowance (allowance b s) t := by
  unfold allowance; rw [add_div, Real.exp_add]; ring

theorem allowance_mul (c b t : ℝ) :
    allowance (c*b) t = c * allowance b t := by unfold allowance; ring

open Storage

theorem compare {p : ℝ → ℝ} {T A : ℝ} (t0 : 0 ≤ T)
    (hp : Differentiable ℝ p)
    (d : ∀ t ∈ Set.Icc 0 T, -A * Real.exp (-t/2) ≤ deriv p t)
    (last : p T ≤ 2*A * Real.exp (-T/2)) :
    p 0 ≤ 2*A := by
  let q t := p t - 2*A * Real.exp (-t/2)
  have hq : Differentiable ℝ q := by unfold q; fun_prop
  have m : MonotoneOn q (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) hq.continuous.continuousOn
      hq.differentiableOn (fun t ht => ?_)
    rw [show deriv q t = _ from ((hp t).hasDerivAt.sub
      ((((hasDerivAt_id' t).neg.div_const 2).exp).const_mul (2*A))).deriv]
    linear_combination d t (interior_subset ht)
  have l := (m (Set.left_mem_Icc.mpr t0) (Set.right_mem_Icc.mpr t0) t0).trans
    (sub_nonpos.mpr last)
  simpa [q] using l

private theorem allowance_weight (b t) :
    Real.exp (-t) * allowance b t ^ 2 = Real.exp (-t/2) * b^2 := by
  unfold allowance; rw [mul_pow, ← mul_assoc, sq, ← Real.exp_add, ← Real.exp_add]
  ring_nf

variable [FiniteDimensional ℝ E]

variable (d E) in
theorem L2_equiv : ∃ C > (0:ℝ), ∀ ⦃k⦄ ⦃r : X d → E⦄ ⦃b⦄, Gear.Bd k 0 r b →
    Gear.norm k 0 r ^ 2 ≤ C * L2 k r ∧ L2 k r ≤ C * b^2 := by
  obtain ⟨C, c, h⟩ := DSS.periodIntegral_norm_sq d E
  refine ⟨C, c, fun k r b hr => ?_⟩
  obtain ⟨l, m⟩ := h hr.has.2
  exact ⟨l, m.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Gear.norm_nonneg _ _ _) hr.2 2) c.le)⟩

/-- Endpoint energy estimate on `[0,T]`. Use `compare`:
`bill` at the final time and negative part of its derivative
both controlled by `b² exp(-t/2)` up to constants. -/
theorem energy_base {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : E ≃L[ℝ] H) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C > (0:ℝ), ∀ ⦃k⦄ ⦃a : Rig E⦄ ⦃u f : ℝ → Y → E⦄ ⦃T b⦄,
      Law k a → Decay 0 K a → Play k u → 0 ≤ T → 0 ≤ b →
      (∀ t ∈ Set.Icc 0 T,
        Tick k a u t (f t) ∧ Gear.Bd k 0 (f t) (allowance b t) ∧
        Gear.Bd k 0 (launch (u t)) (allowance b t)) →
      Gear.Bd k 0 (u T) (allowance b T) →
      Gear.Bd k 0 (u 0) (C*b) := by
  obtain ⟨B, bPos, hB⟩ := L2_equiv (d := 7) (E := E)
  obtain ⟨D, dPos, hD⟩ := L2_equiv (d := 6) (E := E)
  let L := K * ‖Q.toContinuousLinearMap‖^2
  let W := ‖Q.symm.toContinuousLinearMap‖^2
  let A := L * (B + 4 * D)
  refine ⟨√(B * W * 2 * A + 1), by positivity,
    fun k a u f T b h hd hu hT hb src last => ?_⟩
  have l : bill k a Q u 0 ≤ 2 * (A * b^2) := by
    apply compare hT
    · exact fun t => (bill_d Q h hu t).differentiableAt
    · intro t ht
      obtain ⟨e, s, m⟩ := src _ ht
      have step : -(Real.exp (-t) * L) * _ ≤ _ := (bill_step Q h hd hK hu e ht.1).2
      unfold A
      linear_combination step + Real.exp (-t) * L * ((hB s).2 + 4 * (hD m).2)
        + A * (allowance_weight b t)
    · have step : _ ≤ (Real.exp (-T) * L) * _ :=
        (bill_step Q h hd hK hu (src T ⟨hT, le_rfl⟩).1 hT).1
      refine le_trans (b := (L * B) * b^2 * Real.exp (-T/2)) ?_ ?_
      · linear_combination step + Real.exp (-T) * L * (hB last).2 + L * B * (allowance_weight b T)
      · unfold A
        rw [← mul_assoc 2, ← mul_assoc 2]
        gcongr <;> linarith only [show 0 ≤ L by positivity, dPos]
  refine ⟨(hu.band _).toFine.has 0, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have s : _ ≤ W * _ := start Q h hu
  linear_combination (hB ((hu.band 0).toFine.has 0).bd).1 + B * (s + W*l) + sq_nonneg b

end Base

/-! ## Prolongation -/

section Fine

variable {k : ℕ}

theorem outward_fine (k : ℕ) : Fine k (fderiv ℝ len : Y → _) := by
  refine ⟨IsLocalMin.fderiv_eq_zero ?_, fun y hy => ?_, fun y => ?_⟩
  · exact Eventually.of_forall fun y => by simp [len_nonneg]
  · exact CAt.fderiv_c (k := ⊤) (contDiffAt_len hy) le_top
  · exact d_dil (by positivity) (Eventually.of_forall fun z => by simp)

/-- Correction term in the tangent generator as a bilinear operator. -/
def stretch : Y →L[ℝ] (Y →L[ℝ] ℝ) →L[ℝ] (Y →L[ℝ] Y) :=
  let I : Y →L[ℝ] Y := .id ℝ Y
  let L : ℝ →L[ℝ] (Y →L[ℝ] Y) := (ContinuousLinearMap.id ℝ ℝ).smulRight I
  (ContinuousLinearMap.smulRightL ℝ Y Y).flip -
    ((ContinuousLinearMap.compL ℝ _ _ _) L).comp (ContinuousLinearMap.apply ℝ ℝ)

theorem Fine.tangent {v : Y → Y} (h : Fine k v) : Fine k (tangent v) :=
  h.grad.add (h.bilin (outward_fine k) stretch)

end Fine

abbrev YD (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Y →L[ℝ] E

abbrev post := ContinuousLinearMap.compL ℝ Y E E

variable (E) in
abbrev pre := (ContinuousLinearMap.compL ℝ Y Y E).flip

/-- Same flow, acting now on normalized derivatives. The
fiber action on `L` postcomposes with `M` and precomposes
with the reverse normalized differential; generator acts as
`A L - L tangent`. -/
def Rig.up (a : Rig E) : Rig (YD E) where
  v := a.v
  F := a.F
  A y := post (a.A y) + (-pre E) (tangent a.v y)
  M t y := (post (a.M t y)).comp (pre E (a.R t y))

section Commuting

variable {k : ℕ} {a : Rig E} {y : Y}

theorem Law.up (h : Law k a) : Law k a.up := { h with
  force := ((h.force.clm post).add (h.speed.tangent.clm (-pre E)) :)
  zeroM hy := by simp only [Rig.up, h.zeroM hy, h.zeroR hy]; ext; simp [post, pre]
  addM hy s t := by simp only [Rig.up, h.addM hy, h.addR hy]; ext; simp [post, pre]
  perM hy t := by simp only [Rig.up, h.perM hy, h.perR hy]
  jointM hy t :=
    (((post (E := E)).contDiff.contDiffAt.comp _ (h.jointM hy t)).clm_comp
      ((pre E).contDiff.contDiffAt.comp _ (h.jointR hy t)) :)
  derivM {y} hy := by
    simp only [Rig.up]
    have l := (post (E := E)).hasFDerivAt.comp_hasDerivAt 0 (h.derivM hy)
    have r := (pre E).hasFDerivAt.comp_hasDerivAt 0 (h.derivR hy)
    convert! l.clm_comp r using 1
    ext; simp [h.zeroR hy, h.zeroM hy, post, pre]
}

theorem Decay.up {j : ℕ} {K : ℝ} (hd : Decay (j+1) K a) : Decay j K a.up := by
  intro y hy t side
  have m : ‖a.up.M t y‖ ≤ ‖a.M t y‖ * max 1 ‖a.R t y‖ := by
    refine (a.up.M t y).opNorm_le_bound (by positivity) fun z => ?_
    change ‖(a.M t y).comp (z.comp (a.R t y))‖ ≤ _
    rw [mul_right_comm, mul_assoc]
    exact ((a.M _ _).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      ((z.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _)))
      (norm_nonneg _))
  refine le_trans ?_ (hd y hy t side)
  rw [show 2*(j+1) = 2 + 2*j by omega, pow_add, ← mul_assoc, mul_assoc (a.J _ _), ← mul_pow]
  change a.J t y * _ * max 1 ‖a.R t y‖ ^ _ ≤ _
  have l : 0 ≤ a.J t y := abs_nonneg _
  gcongr

theorem Play.grad {u : ℝ → Y → E} (hu : Play k u) : Play k (fun t => grad (u t)) :=
  ⟨fun t => (hu.band t).grad, fun t y hy =>
    ((contDiffAt_len hy).comp _ contDiffAt_snd).smul (hu.joint t y hy).dy⟩

/-- Source term coefficient from differentiating `A`. -/
def turn : E →L[ℝ] YD (E →L[ℝ] E) →L[ℝ] YD E :=
  (ContinuousLinearMap.compL ℝ Y (E →L[ℝ] E) E).comp (ContinuousLinearMap.apply ℝ E)

def Rig.nextSrc (a : Rig E) (u f : Y → E) (y : Y) :=
  grad f y + turn (u y) (grad a.A y)

theorem skew {r : Y → E} (hr : CAt ⊤ r y) (hy : y ≠ 0) (v z : Y) :
    grad (grad r) y v z - grad (grad r) y z v =
      fderiv ℝ len y v • grad r y z - fderiv ℝ len y z • grad r y v := by
  unfold grad
  rw [fderiv_fun_smul (differentiableAt_len hy)
    ((hr.fderiv_c le_top).diff le_top)]
  have e := hr.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide) v z
  simp only [smul_add, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, e,
    add_sub_add_left_eq_sub]
  module

theorem grad_sub {r s : Y → E} (d : DifferentiableAt ℝ r y)
    (e : DifferentiableAt ℝ s y) :
    grad (fun y => r y - s y) y = grad r y - grad s y := by
  simp only [grad, fderiv_fun_sub d e, smul_sub]

theorem grad_app {r : Y → E →L[ℝ] F} {s : Y → E}
    (d : DifferentiableAt ℝ r y) (e : DifferentiableAt ℝ s y) (z) :
    grad (fun y => r y (s y)) y z = r y (grad s y z) + grad r y z (s y) := by
  simp [grad, fderiv_clm_apply d e, smul_add]

theorem Law.comm (h : Law k a) {r : Y → E} (hr : Fine k r) (hy : y ≠ 0) :
    a.up.P (grad r) y = a.nextSrc r (a.P r) y := by
  have d := hr.grad.diff hy
  have v := h.speed.diff hy
  have b := h.force.diff hy
  have e := hr.diff hy
  ext z
  unfold Rig.nextSrc Rig.P
  rw [grad_sub (d.clm_apply v) (b.clm_apply e)]
  simp only [sub_apply, add_apply, grad_app d v, grad_app b e]
  change grad (grad r) y (a.v y) z -
    (a.A y (grad r y z) + -grad r y (tangent a.v y z)) = _ + grad a.A y z (r y)
  rw [sub_eq_iff_eq_add.mp (skew (hr.reg _ hy) hy (a.v y) z)]
  simp only [tangent, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_sub, map_smul]
  abel

theorem Tick.up {u : ℝ → Y → E} {f} {t}
    (ht : Tick k a u t f) (h : Law k a) (hu : Play k u) :
    Tick k a.up (fun t => grad (u t)) t (a.nextSrc (u t) f) := by
  constructor
  · exact ⟨ht.band.grad.toFine.add ((hu.band t).toFine.bilin h.force.grad turn),
      fun y hy => by simp [Rig.nextSrc, ht.band.grad.off y hy, (hu.band t).off y hy]⟩
  intro σ hs y hy s
  filter_upwards [(ht.eq _ hs _ hy s).eventually_nhds, eventually_ne_nhds hy] with z eq hz
  have dtg : dt (fun t => grad (u t)) t z = grad (dt u t) z :=
    ((hu.joint _ _ hz).comm.const_smul (len z)).deriv
  have d := (hu.joint t _ hz).dtime.space.diff le_top
  have dp := (h.op (hu.band t)).toFine.diff hz
  have g : grad f z = grad (a.P (u t)) z - σ • grad (dt u t) z := by
    change (fun y => a.P (u t) y - σ • dt u t y) =ᶠ[𝓝 z] f at eq
    unfold grad
    rw [← eq.fderiv_eq, fderiv_fun_sub dp (d.fun_const_smul σ)]
    simp [fderiv_fun_const_smul d, smul_sub, smul_comm (len z) σ]
  rw [h.comm (hu.band t).toFine hz, dtg]
  unfold Rig.nextSrc
  rw [g]; abel

end Commuting

/-! ## Estimates in sequence notation -/

section Estimates

variable [FiniteDimensional ℝ E]
  {k : ℋ ℕ} {b : ℋ ℝ} {s : ℝ} {T B : Bool}

omit [FiniteDimensional ℝ E] in
theorem regE {f : ℋ (X d → E)} (h : Ev (Fine k f)) :
    Ev (COn 1 f {0}ᶜ) := h.mono fun q y hy => (q.reg y hy).lower le_top

theorem boot {f : ℋ (X d → E)} (h : O k s f b) (g : O k s (grad f) b)
    (c : Ev (COn 1 f {0}ᶜ)) : O k (s+1) f b := by
  obtain ⟨K, k0, p⟩ := DSS.bd_of_rpd d E s
  refine (h.prod g).transfer k0 (fun M _ e => (e.and c).mono fun w => ?_)
  rw [mul_assoc]
  refine Level.of_dyadic w.1.fst.atZero (p w.1.fst.dyadic w.2 fun i => ?_)
  refine (w.1.snd.clm (ContinuousLinearMap.apply ℝ E (axis _ i))).dyadic.mono ?_
  refine mul_le_of_le_one_left w.1.nonneg ?_
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  simpa [Pi.norm_single] using! L.le_opNorm (Pi.single i 1)

theorem launch_pace {f : ℋ (Y → E)} (h : Pace T B k s f b) (l : 1/2 < s) :
    Pace T B k (s-1/2) (launch f) b := by
  cases T
  · obtain ⟨C, c, p⟩ := DSS.ub_trace 6 E s l
    refine h.transfer c (fun M _ e => e.mono fun w => ?_)
    rw [mul_assoc]
    refine Level.of_uniform (by simp [launch, w.atZero]) (fun x => ?_) (p w.uniform)
    unfold launch
    rw [← cons_scale, w.per]
  · obtain ⟨C, c, p⟩ := DSS.bd_trace 6 E s l
    refine h.transfer c (fun M _ e => e.mono fun w => ?_)
    rw [mul_assoc]
    exact Level.of_dyadic (by simp [launch, w.atZero]) (p w.dyadic)

theorem launch_one {f : ℋ (Y → E)} (h : Pace T B k (s+1) f b) (l : 0 ≤ s) :
    Pace T B k s (launch f) b :=
  (launch_pace h (by linarith only [l])).lower (by linarith only)

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem combine {q : ℝ} (A : E →L[ℝ] F →L[ℝ] G)
    {f : ℋ (X d → E)} {g : ℋ (X d → F)}
    (h : Pace T B k s f b) (w : Gear.Bounded k q g)
    (l : 0 ≤ s) (l' : s ≤ q) (m : (d:ℝ)/2 < q) :
    Pace T B k s (fun y => A (f y) (g y)) b :=
  h.multiplier w A le_rfl l' (by linarith) (by linarith)

end Estimates

/-! ## Coefficient hypotheses and prolongation -/

variable [FiniteDimensional ℝ E]

/-- Sequence in the smooth regime, with decay and coefficient
budgets for a uniform estimate of order `j`. -/
structure Engine (k : ℋ ℕ) (j : ℕ) (a : ℋ (Rig E)) : Prop where
  law : Ev (Law k a)
  decay : ∃ K : ℝ, 0 ≤ K ∧ Ev (Decay j K a)
  speed : Gear.Bounded k (max 9 j) a.v
  force : Gear.Bounded k (max 8 j) a.A

variable {k : ℋ ℕ} {a : ℋ (Rig E)} {j : ℕ}

theorem Engine.lower (h : Engine k j a) {i : ℕ} (l : i ≤ j) : Engine k i a :=
  let ⟨K, k0, d⟩ := h.decay
  ⟨h.law, ⟨K, k0, d.mono fun w => w.lower l⟩, h.speed.lower (by gcongr), h.force.lower (by gcongr)⟩

theorem Engine.down (h : Engine k (j+1) a) : Engine k j a := h.lower (Nat.le_succ j)

theorem Engine.up (h : Engine k (j+1) a) : Engine k j a.up := by
  obtain ⟨K, k0, d⟩ := h.decay
  refine ⟨h.law.mono fun w => w.up, ⟨K, k0, d.mono fun w => w.up⟩, h.down.speed, ?_⟩
  have g : Gear.Bounded k (max 8 j) (grad a.v) :=
    (grad_bound h.speed (regE (h.law.mono fun w => w.speed))).lower
      (by push_cast; rw [← max_sub_sub_right]; norm_num)
  have o : Gear.Bounded k (max 8 j) (fun y : Y => fderiv ℝ len y) :=
    bounded_of_all_periods (fun k => (outward_fine k).per)
      (outward_fine 0).reg (outward_fine 0).zero
  have l : 8 ≤ max (8:ℝ) j := le_max_left ..
  have v : Gear.Bounded k (max 8 j) a.v := h.down.speed.lower (by gcongr; norm_num)
  have t : Gear.Bounded k (max 8 j) (tangent a.v) :=
    (g.add (combine stretch v o (by linarith) le_rfl (by push_cast; linarith)) :)
  exact ((h.down.force.clm post).add (t.clm (-pre E)) :)

variable {u : ℋ (ℝ → Y → E)} {t : ℋ ℝ} {f : ℋ (Y → E)} {b : ℋ ℝ}

theorem Engine.source (h : Engine k (j+1) a)
    (tick : Ev (Tick k a u t f)) (hf : O k (j+1) f b)
    (hu : O k j (u t) b) :
    O k j (a.nextSrc (u t) f) b := by
  have g := grad_bound hf (regE (tick.mono fun w => w.band.toFine))
  rw [add_sub_cancel_right] at g
  have m : Gear.Bounded k (max 7 j) (grad a.A) :=
    (grad_bound h.force (regE (h.law.mono fun w => w.force))).lower
      (by push_cast; rw [← max_sub_sub_right]; norm_num)
  exact (g.add (combine turn hu m (by positivity) (le_max_right ..)
    (lt_of_lt_of_le (by norm_num) (le_max_left ..))) :)

/-! ## Launch trace of a gradient

Its tangential part is obtained by differentiating the trace.
For the missing component use the average of the two equations
(and the transversality bound). This requires the source also
on launch; usual trace loss is affordable here.
-/

section Launch
variable {k : ℕ} {a : Rig E} {u : ℝ → Y → E} {t : ℝ} {f : Y → E}

omit [FiniteDimensional ℝ E] in
theorem point_launch (h : Law k a) (hu : Play k u) (ht : Tick k a u t f) (z : Y) (x : Z₀) :
    let g := grad (launch (u t)) x
    let v := launch a.v x
    launch (grad (u t)) x z =
      g z.tail + z 0 • (v 0)⁻¹ • (launch f x + launch a.A x (launch (u t) x) - g v.tail) := by
  intro g v
  by_cases hx : x = 0
  · subst x; simp [g, v, launch, h.speed.zero]
  let y := X.cons 0 x
  have hy := (endpt x).mpr hx
  let L := grad (u t) y
  have len_y : len y = len x := by
    apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
    simp [y, X.len_sq_cons]
  have tang w : g w = L (X.cons 0 w) := by
    exact congr( $len_y.symm • $(fderiv_slice ((hu.band t).toFine.diff hy) w))
  have p := (ht.eq 1 (by norm_num) y hy (by simp [y])).self_of_nhds
  have m := (ht.eq (-1) (by norm_num) y hy (by simp [y])).self_of_nhds
  have e : launch f x + launch a.A x (launch (u t) x) = L v := by
    unfold Rig.P at p m
    change f y + a.A y (u t y) = grad (u t) y (a.v y)
    linear_combination (norm := module) (-1/2 : ℝ) • p + (-1/2 : ℝ) • m
  rw [e, tang, tang, ← map_sub, ← map_smul, ← map_smul, ← map_add]
  change L z = _
  have v0 : 0 < v 0 := lt_of_lt_of_le (by norm_num) (h.time y hy).1
  congr 1
  ext i
  cases i using Fin.cases <;> simp [v0.ne', X.tail]

end Launch

theorem Engine.trace (h : Engine k (j+1) a) (hu : Ev (Play k u))
    (tick : Ev (Tick k a u t f)) (hf : O k (j+1) f b)
    (hl : O k (j+1) (launch (u t)) b) :
    O k j (launch (grad (u t))) b := by
  have g := grad_bound hl (regE (hu.mono fun w => (w.band t).toFine.launch))
  rw [add_sub_cancel_right] at g
  let s := max (7:ℝ) j
  have lo : (j:ℝ) ≤ s := le_max_right ..
  have hi : 7 ≤ s := le_max_left ..
  have nn : 0 ≤ s := by unfold s; positivity
  have v : Gear.Bounded k s (launch a.v) := launch_one (h.speed.lower (by
    unfold s; rw [← max_add_add_right]; push_cast; gcongr; norm_num)) nn
  have A : Gear.Bounded k s (launch a.A) := launch_one (h.force.lower (by
    unfold s; rw [← max_add_add_right]; norm_num)) nn
  have nv : Gear.Bounded k s (fun x => (launch a.v x 0)⁻¹) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (s+1)
    exact (v.apply 0).post (by linarith only [hi]) hm isCompact_Icc
      (fun x hx => contDiffAt_id.inv ((lt_of_lt_of_le (by norm_num) hx.1).ne'))
      (h.law.mono fun w x hx => w.time _ ((endpt x).mpr hx)) inv_zero
  let tail := X.tailL (3+3)
  have dim : ((3+3:ℕ):ℝ)/2 < s := lt_of_lt_of_le (by norm_num) hi
  have q := (launch_one hf (by positivity)).add
    (combine (ContinuousLinearMap.apply ℝ E) (hl.lower (by linarith only)) A
      (by positivity) lo dim)
  have q' := q.sub (combine (ContinuousLinearMap.apply ℝ E).flip g (v.clm tail)
    (by positivity) lo dim)
  have r := combine (ContinuousLinearMap.lsmul ℝ ℝ).flip q' nv (by positivity) lo dim
  suffices ∀ z, O k j (fun x => launch (grad (u t)) x z) b from columns hl.nn (fun _ => this _)
  intro z
  have m := (g.clm (ContinuousLinearMap.apply ℝ E (tail z))).add (r.const_smul (z 0))
  exact m.congr ((h.law.and (hu.and tick)).mono fun w => funext fun x =>
    (point_launch w.1 w.2.1 w.2.2 z x).symm)

/-! ## Induction -/

/-- Input bounds on an interval (for the base case we'll shift
to start at zero). Throughout the interval both the source and
the launch trace are budgeted like `b exp(t/4)`, and similarly
for the field itself **at the final time**. -/
structure Stage (k : ℋ ℕ) (j : ℕ) (a : ℋ (Rig E)) (S T b : ℋ ℝ)
    (u f : ℋ (ℝ → Y → E)) : Prop where
  time : Ev (S ≤ T)
  budget : Ev (0 ≤ b)
  play : Ev (Play k u)
  tick : Ev (∀ t ∈ Set.Icc S T, Tick k a u t (f t))
  final : O k j (u T) (allowance b T)
  src (t : ℋ ℝ) : Ev (t ∈ Set.Icc S T) → O k j (f t) (allowance b t)
  init (t : ℋ ℝ) : Ev (t ∈ Set.Icc S T) → O k j (launch (u t)) (allowance b t)

variable {S T : ℋ ℝ} {f : ℋ (ℝ → Y → E)}

theorem Stage.later (p : Stage k j a S T b u f) (t0 : Ev (t ∈ Set.Icc S T)) :
    Stage k j a 0 (T-t) (allowance b t) (fun s => u (t+s)) (fun s => f (t+s)) := by
  have l := t0.mono (q := ∀ s ∈ Set.Icc 0 (T-t), t+s ∈ Set.Icc S T)
    fun h s hs => ⟨h.1.trans (le_add_of_nonneg_right hs.1), by linarith only [hs.2]⟩
  constructor
  · exact t0.mono fun h => sub_nonneg.mpr h.2
  · exact p.budget.mono fun h => mul_nonneg (Real.exp_pos _).le h
  · exact p.play.mono fun h => ⟨fun _ => h.band _, fun s y hy =>
      (h.joint _ _ hy).comp (f := fun z => (t+z.1, z.2)) (s, y) (by fun_prop)⟩
  · refine (l.and p.tick).mono fun w s hs => ?_
    have e := w.2 _ (w.1 _ hs)
    refine ⟨e.band, fun σ sign y hy side => (e.eq σ sign y hy side).mono fun z g => ?_⟩
    rw [dt, deriv_comp_const_add (fun t => u t z)]
    exact g
  · simpa [← allowance_add] using p.final
  · intro s hs
    simpa [← allowance_add] using p.src _ ((l.and hs).mono fun w => w.1 _ w.2)
  · intro s hs
    simpa [← allowance_add] using p.init _ ((l.and hs).mono fun w => w.1 _ w.2)

theorem Engine.start (h : Engine k 0 a) (p : Stage k 0 a 0 T b u f) :
    O k (0:ℕ) (u 0) b := by
  obtain ⟨K, hK, d⟩ := h.decay
  obtain ⟨C, c, P⟩ := energy_base (toEuclidean (E := E)) hK
  obtain ⟨B, b0, r⟩ := pace_uniform (fun t => (f t, launch (u t))) (allowance b)
    (fun t => t ∈ Set.Icc 0 T) (fun t ht => (p.src t ht).prod (p.init t ht))
  obtain ⟨D, d0, s⟩ := p.final
  refine ⟨C*(B+D), by positivity, ?_⟩
  evt [h.law, d, p.play, p.tick, p.time, p.budget, r, s] with law dec play tick hT hb src last
  rw [mul_assoc]
  push_cast at src last ⊢
  apply P law dec play hT (mul_nonneg (by positivity) hb) (f := f)
  · intro t ht
    rw [allowance_mul]
    have q := (src t ht).mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right d0.le)
      (mul_nonneg (Real.exp_pos _).le hb))
    exact ⟨tick t ht, q.fst, q.snd⟩
  · rw [allowance_mul]
    exact last.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left b0.le)
      (mul_nonneg (Real.exp_pos _).le hb))

theorem Stage.down (p : Stage k (j+1) a S T b u f) : Stage k j a S T b u f := by
  have l : (j:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast Nat.le_succ _
  exact { p with
    final := p.final.lower l
    src := fun t h => (p.src t h).lower l
    init := fun t h => (p.init t h).lower l }

/-- Uniform estimate through an arbitrary interval: field stays
within budget (up to constants). For the inductive step, the
lower-order bound plus input bounds suffice to control all
inputs to the prolonged problem on this same interval. -/
theorem Engine.run (h : Engine k j a) (p : Stage k j a S T b u f) :
    ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc S T) → O k j (u t) (allowance b t) := by
  induction j generalizing E with
  | zero => intro t ht; simpa using h.start (p.later ht)
  | succ j ih =>
    have lo := ih h.down p.down
    have pg : Stage k j a.up S T b (fun t => grad (u t))
        (fun t => a.nextSrc (u t) (f t)) := by
      refine ⟨p.time, p.budget, p.play.mono fun w => w.grad,
        (p.tick.and (h.law.and p.play)).mono fun w t ht => (w.1 _ ht).up w.2.1 w.2.2,
        ?_, ?_, ?_⟩
      · simpa using grad_bound p.final (regE (p.play.mono fun w => (w.band T).toFine))
      · intro t ht
        exact h.source ((p.tick.and ht).mono fun w => w.1 _ w.2)
          (by simpa using p.src t ht) (lo t ht)
      · intro t ht
        exact h.trace p.play ((p.tick.and ht).mono fun w => w.1 _ w.2)
          (by simpa using p.src t ht) (by simpa using p.init t ht)
    intro t ht
    simpa using boot (lo t ht) (ih h.up pg t ht)
      (regE (p.play.mono fun w => (w.band t).toFine))

theorem Engine.endgame (h : Engine k j a) (p : Stage k j a 0 T b u f) : O k j (u 0) b := by
  simpa [allowance] using h.run p 0 (p.time.mono fun w => ⟨le_rfl, w⟩)

/-! ## Applications -/

/-- Static estimate. For strict budget `c`, choose `T` large
enough for the final bound to be trivial; pass to `b` using
the uniformity of the bound with respect to `c`. -/
theorem Engine.static (h : Engine k j a) {r : ℋ (Y → E)}
    (hr : Ev (Band k r)) (hp : O k j (a.P r) b) (hl : O k j (launch r) b) :
    O k j r b := by
  have m (c : ℋ ℝ) (hc : Ev (b < c)) : O k j r c := by
    have c0 := (hp.nn.and hc).mono fun w => lt_of_le_of_lt w.1 w.2
    obtain ⟨T, hT⟩ : ∃ T : ℋ ℝ, Ev (0 ≤ T ∧ Level true k j r (allowance c T)) := by
      refine ⟨4*(Gear.norm k j r / c), ?_⟩
      refine (hr.and c0).mono fun w => ?_
      let L := Gear.norm k j r / c
      refine ⟨mul_nonneg (by norm_num) (div_nonneg (Gear.norm_nonneg ..) w.2.le),
        (w.1.toFine.has _).bd.mono ?_⟩
      apply (div_le_iff₀ w.2).mp
      rw [show 4*L/4 = L by ring]
      exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp L)
    have m (t : ℋ ℝ) (ht : Ev (t ∈ Set.Icc 0 T)) : Ev (b ≤ allowance c t) :=
      (hc.and (c0.and ht)).mono fun w => w.1.le.trans
        (le_mul_of_one_le_left w.2.1.le (Real.one_le_exp (by have := w.2.2.1; positivity)))
    refine h.endgame (u := fun _ => r) (f := fun _ => a.P r)
      ⟨hT.mono fun w => w.1, c0.mono fun w => w.le, hr.mono fun w =>
        ⟨fun _ => w, fun _ y hy => (w.reg y hy).comp _ contDiffAt_snd⟩,
      (h.law.and hr).mono fun w _ _ => ⟨w.1.op w.2, by simp [dt]⟩,
      pace_big (hT.mono fun w => w.2), fun t ht => hp.mono (m t ht), fun t ht => hl.mono (m t ht)⟩
  obtain ⟨C, c, p⟩ := pace_uniform (fun _ => r) (fun t => t) (fun t => b < t) m
  refine ⟨C, c, (hr.and p).mono fun w => ⟨w.1.toFine.has _, ?_⟩⟩
  by_contra! l
  obtain ⟨t, q, r⟩ := exists_between ((lt_div_iff₀' c).mpr l)
  exact (not_lt_of_ge (w.2 t q).2) ((lt_div_iff₀' c).mp r)

section Decay

variable {k : ℕ} {a : Rig E} {u : ℝ → Y → E}

/-- A smooth history solving the homogeneous evolution and vanishing at
launch for all negative times decays in H^j at that end. -/
theorem tail_decay (h : Engine k j a) (p : Play k u)
    (hu : ∀ t, t ≤ 0 → Tick k a u t 0 ∧ launch (u t) = 0) :
    Tendsto (fun t => Gear.norm k j (u (-t))) atTop (𝓝 0) := by
  apply tendsto_of_follows
  intro T hT
  let b := Gear.norm k j (u 0)
  have b0 : Ev (0 ≤ b) := Ev.all (Gear.norm_nonneg ..)
  have ann (t : ℋ ℝ) : Ev (0 ≤ allowance b t) :=
    b0.mono fun w => mul_nonneg (Real.exp_pos _).le w
  have q : Stage k j a (-T) 0 b u 0 := by
    refine ⟨?_, b0, Ev.all p, Ev.all (fun t ht => (hu t ht.2).1), ?_,
      fun t _ => pace_zero (ann t), fun t ht =>
        (pace_zero (ann t)).congr (ht.mono fun w => (hu _ w.2).2.symm)⟩
    · exact (hT.eventually (eventually_ge_atTop 0)).mono fun _ => neg_nonpos.mpr
    · simp only [allowance, zero_div, Real.exp_zero, one_mul]
      exact pace_big (Ev.all ((p.band 0).toFine.has j).bd)
  have g := h.run q _ (q.time.mono fun w => ⟨le_rfl, w⟩)
  apply g.norm_dom.cv_zero
  simpa only [zero_mul] using! (Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp hT).atBot_div_const (show (0:ℝ) < 4 by norm_num))).mul_const b

end Decay

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route
