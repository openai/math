module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.GasPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastCLM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolvePaceField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Transport on the packing space: abstract setting

[V] C1.4.
Use coordinates `y ∈ Y` (four spacetime plus three momentum coordinates);
brightness is packed supported on a closed conic `strip`, sitting (except at the
origin) inside the wider open shell `Ω`. `Z₀` is the launch slice (first coordinate zero).
Here we have smooth fields (off zero),
periodic for dilation by `2^k`; also impose zero value at zero.

Axioms of the dynamics:

* `Rig`, `Law`: transport operator `Rig.P`, characteristic flow and linear cocycle.
* `Decay`: outgoing contraction, accounting for volume and differentiation costs.

This file develops associated cocycles, in particular their generators.
`Engine` proves the energy estimate; `Dynamics` constructs smooth approximate solutions.
`Projector` connects the abstract setting to actual ray transport.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route

set_option autoImplicit false

open scoped Accelerate FastCLM

open Filter Topology Function

abbrev Y := X (4+3)
abbrev Z₀ := X (3+3)

def strip : Set Y := Sheath.neck (1/2) 3

def Ω : Set Y := {y | Sheath.rad y ∈ Set.Ioo (1/4) 4}

theorem here {y} (hy : y ≠ 0) (h : y ∈ strip) : y ∈ Ω :=
  let e := Sheath.rad_of_neck h hy
  ⟨lt_of_lt_of_le (by norm_num) e.1, lt_of_le_of_lt e.2 (by norm_num)⟩

theorem neHere {y} (h : y ∈ Ω) : y ≠ 0 :=
  (Sheath.neck_of_rad (by norm_num) (Set.Ioo_subset_Icc_self h)).2

theorem nhds_here {y} (h : y ∈ Ω) : ∀ᶠ z in 𝓝 y, z ∈ Ω := by
  have a : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨n, hy⟩ := Sheath.neck_of_rad a (Set.Ioo_subset_Icc_self h)
  exact (Sheath.rad_reg (Sheath.spac_of_neck n hy)
    (Sheath.mom_of_neck a n hy)).continuousAt (isOpen_Ioo.mem_nhds h)

abbrev dil (k : ℕ) := (2:ℝ)^k

theorem there (k : ℕ) (y : Y) : dil k • y ∈ Ω ↔ y ∈ Ω := by
  simp [Ω, Sheath.rad_smul _ _ (show 0 < dil k by positivity)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k d : ℕ}

section Fields

def grad (u : X d → E) (x : X d) := len x • fderiv ℝ u x

def launch (u : Y → E) (x : Z₀) := u (X.cons 0 x)

/-- Smooth periodic field (zero at zero). -/
structure Fine (k : ℕ) (u : X d → E) : Prop where
  zero : u 0 = 0
  reg : ∀ x, x ≠ 0 → CAt ⊤ u x
  per : DSS.Per k u

/-- Also supported on the strip. -/
structure Band (k : ℕ) (u : Y → E) : Prop extends Fine k u where
  off : ∀ y, y ∉ strip → u y = 0

variable {u : X d → E} {x : X d}

theorem Fine.diff (h : Fine k u) (hx : x ≠ 0) : DifferentiableAt ℝ u x :=
  (h.reg _ hx).diff le_top

theorem endpt (x : Z₀) : (X.cons 0 x : Y) ≠ 0 ↔ x ≠ 0 := by
  simp [← norm_pos_iff, X.norm_cons]

theorem cons_scale (x : Z₀) (a : ℝ) : a • X.cons 0 x = X.cons 0 (a • x) := by
  rw [← X.cons_smul, mul_zero]

theorem Fine.launch {u : Y → E} (h : Fine k u) : Fine k (launch u) := by
  constructor
  · simpa [Route.launch] using h.zero
  · exact fun x hx => (h.reg _ ((endpt x).2 hx)).comp (f := X.cons 0) x (by fun_prop)
  · intro x
    simpa [Route.launch, cons_scale] using h.per (X.cons 0 x)

theorem d_dil {a : ℝ} (ha : 0 < a)
    (e : (fun z => u (a • z)) =ᶠ[𝓝 x] a • u) :
    fderiv ℝ u (a • x) = fderiv ℝ u x := by
  apply smul_right_injective _ ha.ne'
  dsimp only
  rw [← fderiv_comp_smul, e.fderiv_eq, fderiv_const_smul_field]
  rfl

@[simp] theorem grad_zero (u : X d → E) : grad u 0 = 0 := by simp [grad]

theorem Fine.grad (h : Fine k u) : Fine k (grad u) := by
  refine ⟨grad_zero _, fun x hx => ?_, fun x => ?_⟩
  · exact (contDiffAt_len hx).smul ((h.reg _ hx).fderiv_c le_top)
  · rw [Route.grad, Route.grad, len_smul, abs_of_pos (by positivity), mul_comm, mul_smul,
      ← fderiv_comp_smul, funext h.per]

theorem away {y} (h : y ∉ strip) : ∀ᶠ z in 𝓝 y, z ∉ strip :=
  (Sheath.neck_closed _ _).isOpen_compl.mem_nhds h

theorem Band.grad {u : Y → E} (h : Band k u) : Band k (grad u) := by
  refine ⟨h.toFine.grad, fun y hy => ?_⟩
  have e : u =ᶠ[𝓝 y] 0 := (away hy).mono fun _ => h.off _
  simp [Route.grad, e.fderiv_eq (𝕜 := ℝ)]

variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {v : X d → E}

theorem Fine.add (h : Fine k u) (j : Fine k v) : Fine k (fun y => u y + v y) :=
  ⟨by rw [h.zero, j.zero, add_zero], fun y hy => (h.reg y hy).add (j.reg y hy),
    fun y => by rw [h.per, j.per]⟩

theorem Fine.clm (h : Fine k u) (L : E →L[ℝ] F) : Fine k (fun y => L (u y)) :=
  ⟨by rw [h.zero, map_zero], fun y hy => L.contDiff.contDiffAt.comp y (h.reg y hy),
    fun y => by rw [h.per]⟩

theorem Fine.bilin (h : Fine k u) {w : X d → F} (j : Fine k w) (A : E →L[ℝ] F →L[ℝ] G) :
    Fine k (fun y => A (u y) (w y)) :=
  ⟨by rw [j.zero, map_zero], fun y hy => ((h.clm A).reg y hy).clm_apply (j.reg y hy),
    fun y => by rw [h.per, j.per]⟩

variable {y : Y}

theorem elsewhere (hy : y ∉ Ω) : y = 0 ∨ y ∉ strip :=
  or_iff_not_imp_left.mpr fun n s => hy (here n s)

theorem Band.elsewhere {f : Y → E} (hf : Band k f) (hy : y ∉ Ω) : f y = 0 := by
  rcases Route.elsewhere hy with rfl | p
  · exact hf.zero
  exact hf.off y p

end Fields

section Estimate
open Gear hiding norm C

variable [FiniteDimensional ℝ E]
  {k : ℋ ℕ} {b : ℋ ℝ} {s : ℝ} {T B : Bool}

theorem columns {m : ℕ} {u : ℋ (X d → X m →L[ℝ] E)} (nn : Ev (0 ≤ b))
    (h : ∀ i, Pace T B k s (fun y => u y (axis _ i)) b) :
    Pace T B k s u b := by
  refine (pace_field_sum (S := Finset.univ)
    (z := fun i y => columnL (X m) E i (u y (axis _ i))) nn (fun i _ => (h i).clm _)).congr ?_
  exact Ev.all (funext fun y => sum_columnL (u y))

/-- Gradient costs one order. -/
theorem grad_bound {f : ℋ (X d → E)} (h : Pace T B k s f b)
    (c : Ev (COn 1 f {0}ᶜ)) :
    Pace T B k (s-1) (grad f) b :=
  columns h.nn fun i => h.rpd c i

end Estimate

abbrev Joint (u : ℝ → Y → E) (t : ℝ) (y : Y) := CAt ⊤ (uncurry u) (t, y)

/-- Data for transport on a conic strip.
`v` normalized velocity; `F` flow; `A` zero-order coefficient; `M` fiber evolution. -/
structure Rig (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : Y → Y
  F : ℝ → Y → Y
  A : Y → E →L[ℝ] E
  M : ℝ → Y → E →L[ℝ] E

def Rig.P (a : Rig E) (u : Y → E) (y : Y) :=
  grad u y (a.v y) - a.A y (u y)

/-- Qualitative axioms (and transversality). Dynamics needed only on `Ω`;
coefficients `v, A` well-behaved on punctured space. -/
structure Law (k : ℕ) (a : Rig E) : Prop where
  speed : Fine k a.v
  force : Fine k a.A
  time (y) : y ≠ 0 → a.v y 0 ∈ Set.Icc 0.01 2
  inF {y} : y ∈ Ω → ∀ t, a.F t y ∈ Ω
  stripF {y} : y ∈ Ω → ∀ t, a.F t y ∈ strip ↔ y ∈ strip
  zeroF {y} : y ∈ Ω → a.F 0 y = y
  addF {y} : y ∈ Ω → ∀ s t, a.F (s+t) y = a.F s (a.F t y)
  derivF {y} : y ∈ Ω → HasDerivAt (fun t => a.F t y) (len y • a.v y) 0
  jointF {y} : y ∈ Ω → ∀ t, Joint a.F t y
  perF {y} : y ∈ Ω → ∀ t, a.F t (dil k • y) = dil k • a.F t y
  zeroM {y} : y ∈ Ω → a.M 0 y = .id ℝ E
  addM {y} : y ∈ Ω → ∀ s t, a.M (s+t) y = (a.M s (a.F t y)).comp (a.M t y)
  derivM {y} : y ∈ Ω → HasDerivAt (fun t => a.M t y) (a.A y) 0
  jointM {y} : y ∈ Ω → ∀ t, Joint a.M t y
  perM {y} : y ∈ Ω → ∀ t, a.M t (dil k • y) = a.M t y

variable {a : Rig E} {y : Y}

theorem Law.op {u : Y → E} (h : Law k a) (hu : Band k u) : Band k (a.P u) := by
  refine ⟨⟨by simp [Rig.P, hu.zero], fun y hy => ?_, fun y => ?_⟩, fun y hy => ?_⟩
  · exact ((hu.grad.reg y hy).clm_apply (h.speed.reg y hy)).sub
      ((h.force.reg y hy).clm_apply (hu.reg y hy))
  · rw [Rig.P, hu.grad.per, h.speed.per, h.force.per, hu.per]
    rfl
  · simp [Rig.P, hu.grad.off y hy, hu.off y hy]

section Joint

def dt (u : ℝ → Y → E) (t : ℝ) (y : Y) := deriv (fun s => u s y) t

variable {u : ℝ → Y → E} {t : ℝ}

theorem Joint.time (h : Joint u t y) : HasDerivAt (fun s => u s y) (dt u t y) t :=
  (h.left.diff le_top).hasDerivAt

theorem Joint.space (h : Joint u t y) : CAt ⊤ (u t) y := h.right

theorem Joint.path (h : Joint u t y)
    {r : ℝ} {τ : ℝ → ℝ} {q : ℝ → Y} {s : ℝ} {z : Y}
    (t0 : τ r = t) (y0 : q r = y)
    (τ' : HasDerivAt τ s r) (q' : HasDerivAt q z r) :
    HasDerivAt (fun w => u (τ w) (q w))
      (s • dt u t y + fderiv ℝ (u t) y z) r := by
  rw [dt, ← fderiv_eq_smul_deriv, ← fderiv_uncurry (h.diff le_top)]
  subst t y
  exact (h.diff le_top).hasFDerivAt.comp_hasDerivAt r (τ'.prodMk q')

theorem Joint.dy (h : Joint u t y) : Joint (fun t => fderiv ℝ (u t)) t y :=
  h.fderiv_snd le_top

theorem Joint.dtime (h : Joint u t y) : Joint (dt u) t y :=
  h.pd_fst () le_top

theorem Joint.comm (h : Joint u t y) :
    HasDerivAt (fun s => fderiv ℝ (u s) y) (fderiv ℝ (dt u t) y) t := by
  convert! h.dy.time using 1
  ext z
  exact (fderiv_interchange u (h.lower le_top) 1 z).symm.trans
    (fderiv_eval_const (h.dy.left.diff le_top) 1 z)

end Joint

/-! ## Associated cocycles -/

/-- Normalized tangent generator:
`D(ℓv) - dℓ(v) I = ℓ Dv + v⊗dℓ - dℓ(v) I`. -/
def tangent (v : Y → Y) (y : Y) : Y →L[ℝ] Y :=
  grad v y + ((fderiv ℝ len y).smulRight (v y) - (fderiv ℝ len y (v y)) • .id ℝ Y)

namespace Rig

/-- Flow differential, normalized at each end by the respective length. -/
def T (a : Rig E) (t : ℝ) (y : Y) :=
  (len y / len (a.F t y)) • fderiv ℝ (a.F t) y

/-- Normalized differential in reverse. -/
def R (a : Rig E) (t : ℝ) (y : Y) :=
  a.T (-t) (a.F t y)

/-- Jacobian for normalized volume (`ℓ⁻⁷ dy`). -/
def J (a : Rig E) (t : ℝ) (y : Y) :=
  |(a.T t y).det|

end Rig

namespace Law

variable (h : Law k a) (hy : y ∈ Ω)
include h hy

theorem jointT (t) : Joint a.T t y := by
  have q := h.jointF hy t
  exact ((contDiffAt_len (neHere hy) |>.comp _ contDiffAt_snd).div
    ((contDiffAt_len (neHere (h.inF hy t))).comp (f := uncurry a.F) (t, y) q)
    (len_pos.mpr (neHere (h.inF hy t))).ne').smul q.dy

theorem zeroT : a.T 0 y = .id ℝ Y := by
  have e : a.F 0 =ᶠ[𝓝 y] id := (nhds_here hy).mono fun _ => h.zeroF
  rw [Rig.T, h.zeroF hy, div_self (len_pos.mpr (neHere hy)).ne',
    one_smul, e.fderiv_eq, fderiv_id]

theorem addT (s t : ℝ) :
    a.T (s+t) y = (a.T s (a.F t y)).comp (a.T t y) := by
  have e : a.F (s+t) =ᶠ[𝓝 y] a.F s ∘ a.F t :=
    (nhds_here hy).mono fun _ h' => h.addF h' s t
  rw [Rig.T, Rig.T, Rig.T, h.addF hy, e.fderiv_eq, fderiv_comp y
    ((h.jointF (h.inF hy t) s).space.diff le_top) ((h.jointF hy t).space.diff le_top)]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  congr 1
  have := len_pos.mpr (neHere (h.inF hy t))
  field_simp

theorem perT (t) : a.T t (dil k • y) = a.T t y := by
  have p : 0 < dil k := by positivity
  rw [Rig.T, Rig.T, h.perF hy, len_smul, len_smul, abs_of_pos p,
    mul_div_mul_left _ _ p.ne', d_dil p ((nhds_here hy).mono fun _ m => h.perF m t)]

theorem derivT : HasDerivAt (fun s => a.T s y) (tangent a.v y) 0 := by
  have e : dt a.F 0 =ᶠ[𝓝 y] fun z => len z • a.v z :=
    (nhds_here hy).mono fun _ m => (h.derivF m).deriv
  have f : a.F 0 =ᶠ[𝓝 y] id := (nhds_here hy).mono fun _ => h.zeroF
  have L := len_pos.mpr (neHere hy)
  have d : HasDerivAt (fun s => len y / len (a.F s y)) (-(fderiv ℝ len y (a.v y))) 0 := by
    have l := ((differentiableAt_len (neHere hy)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (h.derivF hy) (h.zeroF hy).symm)
    convert! (hasDerivAt_const (0:ℝ) (len y)).div l
      (len_pos.mpr (neHere (h.inF hy 0))).ne' using 1
    simp only [comp_apply, h.zeroF hy, zero_mul, map_smul, smul_eq_mul, zero_sub]
    field_simp
  convert! d.smul (h.jointF hy 0).comm using 1
  rw [h.zeroF hy, div_self L.ne', one_smul, f.fderiv_eq, fderiv_id,
    e.fderiv_eq, fderiv_fun_smul (differentiableAt_len (neHere hy)) (h.speed.diff (neHere hy))]
  unfold tangent grad
  rw [neg_smul, ← add_sub_assoc, sub_eq_add_neg]

theorem jointR (t) : Joint a.R t y :=
  (h.jointT (h.inF hy t) (-t)).comp (f := fun z => (-z.1, uncurry a.F z)) (t, y)
    (contDiffAt_fst.neg.prodMk (h.jointF hy t))

theorem zeroR : a.R 0 y = .id ℝ Y := by simp [Rig.R, h.zeroF hy, h.zeroT hy]

theorem addR (s t : ℝ) :
    a.R (s+t) y = (a.R t y).comp (a.R s (a.F t y)) := by
  unfold Rig.R
  have m := h.inF hy t
  rw [h.addF hy, neg_add_rev, h.addT (h.inF m s), ← h.addF m, neg_add_cancel, h.zeroF m]

theorem perR (t) : a.R t (dil k • y) = a.R t y := by
  rw [Rig.R, h.perF hy, h.perT (h.inF hy t), Rig.R]

theorem derivR : HasDerivAt (fun s => a.R s y) (-tangent a.v y) 0 := by
  have e : a.T 0 =ᶠ[𝓝 y] fun _ => .id ℝ Y := (nhds_here hy).mono fun _ => h.zeroT
  convert! (h.jointT hy 0).path (neg_zero (G := ℝ)) (h.zeroF hy)
    (hasDerivAt_id' (0:ℝ)).neg (h.derivF hy) using 1
  simp [dt, (h.derivT hy).deriv, e.fderiv_eq]

theorem zeroJ : a.J 0 y = 1 := by simp [Rig.J, h.zeroT hy, ContinuousLinearMap.det]

theorem addJ (s t) : a.J (s+t) y = a.J s (a.F t y) * a.J t y := by
  rw [Rig.J, h.addT hy]
  rw [Rig.J, Rig.J, ← abs_mul]
  exact congrArg abs (LinearMap.det_comp (a.T _ _).toLinearMap (a.T _ _).toLinearMap)

theorem det_ne (t) : (a.T t y).det ≠ 0 := by
  have e := h.addJ hy (-t) t
  intro d
  rw [neg_add_cancel, h.zeroJ hy] at e
  simp [Rig.J, d] at e

theorem perJ (t) : a.J t (dil k • y) = a.J t y := by simp [Rig.J, h.perT hy]

end Law

private theorem asMat_det (L : Y →L[ℝ] Y) : L.det = (Mat.ofCLM L).det := by
  symm
  exact LinearMap.det_toMatrix' L.toLinearMap

theorem Law.jointJ (h : Law k a) (hy : y ∈ Ω) (t) : Joint a.J t y := by
  change CAt ⊤ (fun z => |(uncurry a.T z).det|) _
  refine ContDiffAt.abs ?_ (h.det_ne hy t)
  simp_rw [asMat_det]
  refine Mat.smooth_det.contDiffAt.fun_comp (f := fun z => Mat.ofCLM (uncurry a.T z)) _ ?_
  exact Mat.clmEquiv.symm.contDiff.contDiffAt.fun_comp (t, y) (h.jointT hy t)

/-- Divergence of `ℓ v` for normalized volume. -/
def fluxDiv (v : Y → Y) (y : Y) :=
  ∑ i : Fin 7, (grad v y (axis Y i) i - 6 * (y i / len y) * v y i)

private theorem trace_gen (v : Y → Y) (hy : y ≠ 0) :
    (Mat.ofCLM (tangent v y)).tr = fluxDiv v y := by
  change (∑ i : Fin 7, tangent v y (axis Y i) i) = _
  have e (i : Fin 7) : tangent v y (axis Y i) i =
      grad v y (axis Y i) i + y i / len y * v y i - (∑ j, y j * v y j) / len y := by
    simp [tangent, fderiv_len hy, dotProduct, add_sub_assoc]
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  norm_num only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Law.derivJ (h : Law k a) (hy : y ∈ Ω) :
    HasDerivAt (fun t => a.J t y) (fluxDiv a.v y) 0 := by
  unfold Rig.J
  simp_rw [asMat_det]
  have z : Mat.ofCLM (a.T 0 y) = Mat.one 7 := by
    rw [h.zeroT hy]
    ext i j
    change (axis Y j) i = _
    simp [Mat.one]
  have d := (Mat.smooth_det.differentiable (by simp) _).hasFDerivAt.abs_of_pos
    (by simp [z]) |>.comp_hasDerivAt 0
      (Mat.clmEquiv.symm.hasFDerivAt.comp_hasDerivAt 0 (h.derivT hy))
  simpa [Function.comp_def, z, Mat.fderiv_det, trace_gen _ (neHere hy)] using d

/-- Outgoing contraction estimate. The inverse-differential cost accounts
for j steps of casting the gradient as another such equation. -/
def Decay (j : ℕ) (K : ℝ) (a : Rig E) : Prop :=
  ∀ y ∈ Ω, ∀ t : ℝ, 0 ≤ t * y 0 →
    a.J t y * ‖a.M t y‖^2 * max 1 ‖a.R t y‖^(2*j) ≤ K * Real.exp (-2 * |t|)

theorem Decay.lower {K : ℝ} {j i : ℕ} (hd : Decay j K a) (le : i ≤ j) : Decay i K a :=
  fun y hy t ht => le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.mul_le_mul_left _ le))
    (by unfold Rig.J; positivity)) (hd y hy t ht)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route
