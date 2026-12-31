module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Change
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.Analysis.Complex.Schwarz

/-!
# Exact lifts

Differential calculus of the contact condition
`dk = β − f*β`, where `β = (p dq − q dp)/2`.

We use `Lift.Good` in the analytic estimates. These are real biholomorphic
exact lifts. For the real restriction use `.realPart`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open ContinuousLinearMap
open scoped FastNormed

variable {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]

namespace Pairs

variable (d 𝕜) in
def bracketCLM : Pairs d 𝕜 →L[𝕜] Pairs d 𝕜 →L[𝕜] 𝕜 :=
  bracket.toContinuousBilinearMap

variable (d 𝕜) in
def pqCLM : Pairs d 𝕜 →L[𝕜] Pairs d 𝕜 →L[𝕜] 𝕜 :=
  pq.toContinuousBilinearMap

@[simp] theorem bracketCLM_apply (z w : Pairs d 𝕜) :
    bracketCLM d 𝕜 z w = bracket z w := rfl

@[simp] theorem pqCLM_apply (z w : Pairs d 𝕜) :
    pqCLM d 𝕜 z w = pq z w := rfl

end Pairs

open Pairs

namespace Sp

variable (A B : Sp d 𝕜)

def clm : Pairs d 𝕜 →L[𝕜] Pairs d 𝕜 :=
  A.linear.toLinearMap.toContinuousLinearMap

@[simp] theorem clm_apply (z : Pairs d 𝕜) : A.clm z = A z := rfl

@[simp] theorem clm_one : (1 : Sp d 𝕜).clm = 1 := rfl

theorem clm_mul : (A * B).clm = A.clm.comp B.clm := rfl

theorem hasFDerivAt {z : Pairs d 𝕜} : HasFDerivAt A A.clm z := A.clm.hasFDerivAt

end Sp

/-! ## Helpers to differentiate in a direction -/

section Tangent

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

variable (𝕜) in
private def T (x v : E) (f : E → F) (w : F) : Prop :=
  DifferentiableAt 𝕜 f x ∧ fderiv 𝕜 f x v = w

namespace T

variable {x v : E} {f : E → F} {w : F}

private theorem mk {l : E →L[𝕜] F} (h : HasFDerivAt f l x) (hv : l v = w) :
    T 𝕜 x v f w :=
  ⟨h.differentiableAt, by rw [h.fderiv, hv]⟩

private theorem atD (h : DifferentiableAt 𝕜 f x) (v : E) :
    T 𝕜 x v f (fderiv 𝕜 f x v) :=
  ⟨h, rfl⟩

private theorem const (a : F) : T 𝕜 x v (fun _ => a) 0 :=
  mk (hasFDerivAt_const ..) rfl

variable (𝕜) in
private theorem id (x v : E) : T 𝕜 x v (fun y => y) v :=
  mk (hasFDerivAt_id ..) rfl

private theorem clm (l : E →L[𝕜] F) (x v : E) : T 𝕜 x v l (l v) :=
  mk l.hasFDerivAt rfl

private theorem congr (h : T 𝕜 x v f w) {w' : F} (e : w = w') :
    T 𝕜 x v f w' :=
  e ▸ h

private theorem add (h : T 𝕜 x v f w) {g : E → F} {u : F} (h' : T 𝕜 x v g u) :
    T 𝕜 x v (fun y => f y + g y) (w + u) :=
  mk (h.1.hasFDerivAt.add h'.1.hasFDerivAt) (by rw [add_apply, h.2, h'.2])

private theorem sub (h : T 𝕜 x v f w) {g : E → F} {u : F} (h' : T 𝕜 x v g u) :
    T 𝕜 x v (fun y => f y - g y) (w - u) :=
  mk (h.1.hasFDerivAt.sub h'.1.hasFDerivAt) (by rw [sub_apply, h.2, h'.2])

private theorem comp {g : F → G} {u : G} (h' : T 𝕜 (f x) w g u) (h : T 𝕜 x v f w) :
    T 𝕜 x v (fun y => g (f y)) u :=
  mk (h'.1.hasFDerivAt.comp x h.1.hasFDerivAt) (by rw [comp_apply, h.2, h'.2])

private theorem map (h : T 𝕜 x v f w) (l : F →L[𝕜] G) :
    T 𝕜 x v (fun y => l (f y)) (l w) :=
  (clm l (f x) w).comp h

private theorem smul (h : T 𝕜 x v f w) (t : 𝕜) :
    T 𝕜 x v (fun y => t • f y) (t • w) :=
  h.map (t • ContinuousLinearMap.id 𝕜 F)

private theorem mul (h : T 𝕜 x v f w) {g : E → F →L[𝕜] G} {u : F →L[𝕜] G}
    (h' : T 𝕜 x v g u) :
    T 𝕜 x v (fun y => g y (f y)) (g x w + u (f x)) :=
  mk (h'.1.hasFDerivAt.clm_apply h.1.hasFDerivAt)
    (by rw [add_apply, comp_apply, flip_apply, h.2, h'.2])

private theorem bil (h : T 𝕜 x v f w) (b : F →L[𝕜] G →L[𝕜] H)
    {g : E → G} {u : G} (h' : T 𝕜 x v g u) :
    T 𝕜 x v (fun y => b (f y) (g y)) (b (f x) u + b w (g x)) :=
  h'.mul (h.map b)

private theorem div {f : E → 𝕜} {w : 𝕜} (h : T 𝕜 x v f w) (t : 𝕜) :
    T 𝕜 x v (fun y => f y / t) (w / t) := by
  simp only [div_eq_inv_mul]
  exact h.smul t⁻¹

private theorem pow {f : E → 𝕜} {w : 𝕜} (h : T 𝕜 x v f w) (n : ℕ) :
    T 𝕜 x v (fun y => f y ^ n) ((n : 𝕜) * f x ^ (n - 1) * w) :=
  mk (h.1.hasFDerivAt.pow n) (by rw [smul_apply, smul_eq_mul, h.2, nsmul_eq_mul])

end T

end Tangent

/-! ## Hamiltonian identities -/

private theorem half_smul (x : 𝕜) : (1 / 2 : ℚ) • x = x / 2 := by
  rw [Rat.smul_def, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div, div_eq_inv_mul]

namespace Shape

theorem contact_eq (s : Shape d) (z : Pairs d 𝕜) :
    s.contact z = s.H z - bracket (s.X z) z / 2 := by
  cases s with
  | ct => simp [contact, H, X]
  | lin =>
    rw [contact, H, X, bracket_vec_left, half_smul]
    exact (sub_half _).symm
  | quad =>
    rw [contact, H, X, map_smul, LinearMap.smul_apply, bracket_vec_left, half_smul, sq,
      smul_eq_mul, sub_self]
  | cubic =>
    rw [contact, H, X, map_smul, LinearMap.smul_apply, bracket_vec_left,
      smul_eq_mul, ← pow_succ, ← half_smul, ← sub_smul]
    rw [show (1 / 3 - 1 / 2 : ℚ) = -1 / 6 by norm_num]
  | mix =>
    rw [contact, H, X]
    split
    · simp
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, bracket_vec_left,
        smul_eq_mul]
      rw [add_div, mul_comm, add_halves, sub_self]

private theorem third_smul (x : 𝕜) : (1 / 3 : ℚ) • x = x / 3 := by
  rw [Rat.smul_def, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div, div_eq_inv_mul]

private theorem tangent_H (s : Shape d) (z v : Pairs d 𝕜) :
    T 𝕜 z v s.H (bracket (s.X z) v) := by
  have coord (a : Axis d) : T 𝕜 z v (fun w => w a) (v a) := T.mk (hasFDerivAt_apply ..) rfl
  change T 𝕜 z v (fun w => s.H w) _
  cases s with
  | ct =>
    rw [X, map_zero, LinearMap.zero_apply]
    exact T.const 1
  | lin a =>
    rw [X, bracket_vec_left]
    exact coord a
  | quad a =>
    simp only [H, X, half_smul]
    refine (((coord a).pow 2).div 2).congr ?_
    rw [map_smul, LinearMap.smul_apply, bracket_vec_left, smul_eq_mul, Nat.cast_ofNat,
      mul_assoc, mul_div_cancel_left₀ _ two_ne_zero, pow_one]
  | cubic a =>
    simp only [H, X, third_smul]
    refine (((coord a).pow 3).div 3).congr ?_
    rw [map_smul, LinearMap.smul_apply, bracket_vec_left, smul_eq_mul, Nat.cast_ofNat,
      mul_assoc, mul_div_cancel_left₀ _ (OfNat.ofNat_ne_zero _)]
  | mix a b =>
    by_cases h : a.pair = b.pair
    · simp only [H, X, ite_eq_left h, map_zero, LinearMap.zero_apply]
      exact T.const 0
    · simp only [H, X, ite_eq_right h]
      refine ((coord a).bil (mul 𝕜 𝕜) (coord b)).congr ?_
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, bracket_vec_left,
        smul_eq_mul]
      exact congrArg (z a * v b + ·) (mul_comm (v a) _)

/-- Hamilton's equation for the shear. -/
theorem hasFDerivAt_H (s : Shape d) (z : Pairs d 𝕜) :
    HasFDerivAt s.H (bracketCLM d 𝕜 (s.X z)) z :=
  have eq : fderiv 𝕜 s.H z = bracketCLM d 𝕜 (s.X z) := ext fun v => (s.tangent_H z v).2
  eq ▸ (s.tangent_H z z).1.hasFDerivAt

theorem differentiable_X (s : Shape d) : Differentiable 𝕜 (s.X (K := 𝕜)) := by
  have coord (a : Axis d) : Differentiable 𝕜 (fun z : Pairs d 𝕜 => z a) :=
    fun _ => (hasFDerivAt_apply ..).differentiableAt
  change Differentiable 𝕜 (fun z : Pairs d 𝕜 => s.X z)
  cases s with
  | ct => exact differentiable_const 0
  | lin a => exact differentiable_const a.vec
  | quad a => exact (coord a).smul (differentiable_const a.vec)
  | cubic a => exact ((coord a).pow 2).smul (differentiable_const a.vec)
  | mix a b =>
    by_cases h : a.pair = b.pair
    · simp only [X, ite_eq_left h]
      exact differentiable_const 0
    · simp only [X, ite_eq_right h]
      exact ((coord a).smul (differentiable_const b.vec)).fun_add
        ((coord b).smul (differentiable_const a.vec))

private theorem bracket_dX (s : Shape d) (z v : Pairs d 𝕜) :
    bracket (fderiv 𝕜 s.X z v) (s.X z) = 0 := by
  rw [← bracket_swap, bracket_X_zero, neg_zero]
  intro a ha
  have h : T 𝕜 z v (fun w => s.X w a) (fderiv 𝕜 s.X z v a) :=
    (T.atD (s.differentiable_X z) v).map (proj a)
  rw [show (fun w => s.X w a) = fun _ => (0 : 𝕜) from funext fun _ => s.X_driver _ ha] at h
  exact h.2.symm.trans (T.const 0).2

end Shape

namespace Lift.Exact

variable {A B : Lift d 𝕜}

private theorem tk (h : A.Exact) (z v : Pairs d 𝕜) :
    T 𝕜 z v A.k (bracket v z / 2 - bracket (fderiv 𝕜 A.f z v) (A.f z) / 2) :=
  ⟨h.k z, h.dk z v⟩

private theorem tf (h : A.Exact) (z v : Pairs d 𝕜) :
    T 𝕜 z v A.f (fderiv 𝕜 A.f z v) :=
  ⟨h.f z, rfl⟩

private theorem intro
    (h : ∀ z v, ∃ w, T 𝕜 z v A.f w ∧ T 𝕜 z v A.k (bracket v z / 2 - bracket w (A.f z) / 2)) :
    A.Exact where
  f z := (h z z).choose_spec.1.1
  k z := (h z z).choose_spec.2.1
  dk z v := by
    obtain ⟨w, hw, hk⟩ := h z v
    rw [hw.2, hk.2]

theorem mul (ha : A.Exact) (hb : B.Exact) : (A * B).Exact := by
  apply intro
  intro z v
  refine ⟨_, (ha.tf _ _).comp (hb.tf z v), ?_⟩
  exact ((hb.tk z v).add ((ha.tk _ _).comp (hb.tf z v))).congr (sub_add_sub_cancel ..)

theorem central (c : 𝕜) : (central c : Lift d 𝕜).Exact :=
  intro fun z v => ⟨v, T.id 𝕜 z v, (T.const c).congr (sub_self _).symm⟩

theorem one : (1 : Lift d 𝕜).Exact := central 0

theorem linear (F : Sp d 𝕜) : (linear F).Exact := by
  apply intro
  intro z v
  refine ⟨F v, T.clm F.clm z v, (T.const 0).congr ?_⟩
  rw [f_linear, Sp.bracket_apply, sub_self]

theorem translate (u : Pairs d 𝕜) : (translate u).Exact := by
  apply intro
  intro z v
  refine ⟨v, ((T.id 𝕜 z v).add (T.const u)).congr (add_zero _), ?_⟩
  change T 𝕜 z v (fun w => (1 / 2 : ℚ) • bracket u w) _
  simp only [half_smul]
  refine ((T.clm (bracketCLM d 𝕜 u) z v).div 2).congr ?_
  rw [f_translate, bracketCLM_apply, map_add, add_div, ← sub_sub, sub_self, zero_sub, ← neg_div,
    bracket_swap]

theorem center (u : Pairs d 𝕜) : (center u).Exact :=
  (central _).mul (translate _)

private theorem rescale_aux (u : 𝕜ˣ) (z v x y : Pairs d 𝕜) :
    (u : 𝕜) ^ 2 • (bracket (u⁻¹ • v) (u⁻¹ • z) / 2 - bracket x y / 2) =
      bracket v z / 2 - bracket (u • x) (u • y) / 2 := by
  have h (a b : Pairs d 𝕜) :
      (u : 𝕜) ^ 2 • (bracket a b / 2) = bracket (u • a) (u • b) / 2 := by
    simp only [Units.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [sq, ← mul_div_assoc, mul_assoc]
  rw [smul_sub, h, h, smul_inv_smul, smul_inv_smul]

theorem rescale (ha : A.Exact) (u : 𝕜ˣ) : (rescale u A).Exact := by
  apply intro
  intro z v
  have h : T 𝕜 z v (fun w => u⁻¹ • w) (u⁻¹ • v) := (T.id 𝕜 z v).smul (u⁻¹ : 𝕜ˣ)
  refine ⟨_, ((ha.tf _ _).comp h).smul u, ?_⟩
  exact (((ha.tk _ _).comp h).smul _).congr (rescale_aux ..)

private theorem shear_aux (t : 𝕜) (z v x y : Pairs d 𝕜) (h : bracket y x = 0) :
    t • (bracket x v - (bracket x v + bracket y z) / 2) =
      bracket v z / 2 - bracket (v + t • y) (z + t • x) / 2 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h, mul_zero, add_zero,
    smul_eq_mul]
  rw [← bracket_swap x v]
  ring

theorem shape (s : Shape d) (t : 𝕜) : (s.lift t).Exact := by
  apply intro
  intro z v
  have dx := T.atD (s.differentiable_X z) v
  refine ⟨_, (T.id 𝕜 z v).add (dx.smul t), ?_⟩
  change T 𝕜 z v (fun w => t * s.contact w) _
  simp only [Shape.contact_eq]
  have db := dx.bil (bracketCLM d 𝕜) (T.id 𝕜 z v)
  exact (((s.tangent_H z v).sub (db.div 2)).smul t).congr
    (shear_aux t z v _ _ (s.bracket_dX z v))

private theorem tcot (h : A.Exact) (z v : Pairs d 𝕜) :
    T 𝕜 z v A.cot (pq z v - pq (A.f z) (fderiv 𝕜 A.f z v)) := by
  unfold cot
  simp only [half_smul]
  have de := T.id 𝕜 z v
  have df := h.tf z v
  have de2 := de.bil (pqCLM d 𝕜) de
  have df2 := df.bil (pqCLM d 𝕜) df
  refine ((h.tk z v).add ((de2.sub df2).div 2)).congr ?_
  simp only [bracket_apply, pqCLM_apply]
  ring

theorem cot (h : A.Exact) : Differentiable 𝕜 A.cot := fun z => (h.tcot z z).1

theorem dcot (h : A.Exact) (z v : Pairs d 𝕜) :
    fderiv 𝕜 A.cot z v = pq z v - pq (A.f z) (fderiv 𝕜 A.f z v) :=
  (h.tcot z v).2

/-! ## Symplecticity of an analytic exact lift

Differentiate `dk` and use symmetry of second derivatives.
-/

private theorem T_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {z : E}
    {f : E → E →L[𝕜] F} (h : DifferentiableAt 𝕜 f z) (v w : E) :
    T 𝕜 z v (fun x => f x w) (fderiv 𝕜 f z v w) :=
  (T.atD h v).map (apply 𝕜 F w)

private theorem Hess (h : A.Exact) {z : Pairs d 𝕜}
    (hf : AnalyticAt 𝕜 A.f z) (hk : AnalyticAt 𝕜 A.k z) (v w : Pairs d 𝕜) :
    fderiv 𝕜 (fderiv 𝕜 A.k) z v w =
      bracket w v / 2 -
        (bracket (fderiv 𝕜 A.f z w) (fderiv 𝕜 A.f z v) +
          bracket (fderiv 𝕜 (fderiv 𝕜 A.f) z v w) (A.f z)) / 2 := by
  have db := T.clm (bracketCLM d 𝕜 w) z v
  have ddf := T_apply hf.fderiv.differentiableAt v w
  have dbf := ddf.bil (bracketCLM d 𝕜) (h.tf z v)
  rw [← (T_apply hk.fderiv.differentiableAt v w).2, show
    (fun x => fderiv 𝕜 A.k x w) =
    (fun x => bracket w x / 2 - bracket (fderiv 𝕜 A.f x w) (A.f x) / 2)
    from funext fun _ => h.dk _ _]
  exact ((db.div 2).sub (dbf.div 2)).2

private theorem skew_aux {x y z : 𝕜}
    (h : x / 2 - (y + z) / 2 = -x / 2 - (-y + z) / 2) : y = x := by
  linear_combination -h

theorem bracket_fderiv_of_analytic (h : A.Exact) {z : Pairs d 𝕜}
    (hf : AnalyticAt 𝕜 A.f z) (hk : AnalyticAt 𝕜 A.k z) (v w : Pairs d 𝕜) :
    bracket (fderiv 𝕜 A.f z v) (fderiv 𝕜 A.f z w) = bracket v w := by
  have sf := (hf.contDiffAt.isSymmSndFDerivAt le_rfl).eq w v
  have sk := (hk.contDiffAt.isSymmSndFDerivAt le_rfl).eq w v
  rw [h.Hess hf hk, h.Hess hf hk, sf, ← bracket_swap v w,
    ← bracket_swap (fderiv 𝕜 A.f z v) (fderiv 𝕜 A.f z w)] at sk
  exact skew_aux sk

end Lift.Exact

private theorem det_aux {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (e : V ≃ₗ[K] Module.Dual K V) (f : V →ₗ[K] V)
    (h : ∀ x y, e (f x) (f y) = e x y) :
    f.det ^ 2 = 1 := by
  have c : (e.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ e.symm.symm.toLinearMap) ∘ₗ f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change e.symm (f.dualMap (e (f x))) = x
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.ext (h x)
  have p := congrArg LinearMap.det c
  rw [LinearMap.det_comp, LinearMap.det_id, LinearMap.det_conj f.dualMap e.symm,
    LinearMap.det_dualMap] at p
  exact (sq _).trans p

theorem Pairs.norm_det (F : Pairs d 𝕜 →L[𝕜] Pairs d 𝕜)
    (h : ∀ v w, bracket (F v) (F w) = bracket v w) :
    ‖F.det‖ = 1 := by
  let e : Pairs d 𝕜 ≃ₗ[𝕜] Module.Dual 𝕜 (Pairs d 𝕜) :=
    LinearMap.linearEquivOfInjective bracket
      (fun _ _ h => Sp.bracket_ext (DFunLike.congr_fun h))
      (by rw [Subspace.dual_finrank_eq])
  have : F.det ^ 2 = 1 := det_aux e F.toLinearMap h
  rcases sq_eq_one_iff.mp this with hp | hp
  · rw [hp, norm_one]
  · rw [hp, norm_neg, norm_one]

/-! ## Real biholomorphic lifts -/

namespace Lift.Good

theorem one : (1 : Lift d ℂ).Good :=
  ⟨Exact.one, Real.one, by rw [inv_one]; exact Exact.one⟩

variable {A B : Lift d ℂ}

theorem mul (ha : A.Good) (hb : B.Good) : (A * B).Good :=
  ⟨ha.toExact.mul hb.toExact, ha.real.mul hb.real, by
    rw [mul_inv_rev]; exact hb.invExact.mul ha.invExact⟩

theorem linear (F : Sp d ℝ) :
    (linear (Sp.map Complex.ofRealHom F)).Good :=
  ⟨Exact.linear _, ⟨_, Rel.linear _ F⟩, by rw [← map_inv]; exact Exact.linear _⟩

theorem central (c : ℝ) :
    (central (d := d) (c : ℂ)).Good :=
  ⟨Exact.central _, ⟨_, Rel.central Complex.ofRealHom c⟩, Exact.central (-(c : ℂ))⟩

theorem translate (v : Pairs d ℝ) :
    (translate (castVec Complex.ofRealHom v)).Good :=
  ⟨Exact.translate _, ⟨_, Rel.translate _ v⟩, by rw [← translate_neg]; exact Exact.translate _⟩

theorem center (v : Pairs d ℝ) :
    (center (castVec Complex.ofRealHom v)).Good :=
  ⟨Exact.center _, ⟨_, Rel.center _ v⟩, by
    rw [Lift.center, mul_inv_rev, ← translate_neg, ← central_neg]
    exact (Exact.translate _).mul (Exact.central _)⟩

theorem shape (s : Shape d) (t : ℝ) : (s.lift (t : ℂ)).Good :=
  ⟨Exact.shape .., ⟨_, Rel.shape Complex.ofRealHom s t⟩, by
    rw [← Shape.lift_neg]; exact Exact.shape ..⟩

theorem rescale (ha : A.Good) (u : ℝˣ) :
    (rescale (Units.map Complex.ofRealHom.toMonoidHom u) A).Good :=
  ⟨ha.toExact.rescale _, ⟨_, ha.real.rel.rescale u⟩, by
    rw [← rescale_inv]; exact ha.invExact.rescale _⟩

theorem analyticAt_f (h : A.Good) (z : Pairs d ℂ) :
    AnalyticAt ℂ A.f z :=
  DifferentiableOn.analyticAt_banach h.f.differentiableOn Filter.univ_mem

theorem analyticAt_k (h : A.Good) (z : Pairs d ℂ) :
    AnalyticAt ℂ A.k z :=
  DifferentiableOn.analyticAt_banach h.k.differentiableOn Filter.univ_mem

theorem analyticAt_cot (h : A.Good) (z : Pairs d ℂ) :
    AnalyticAt ℂ A.cot z :=
  DifferentiableOn.analyticAt_banach h.toExact.cot.differentiableOn Filter.univ_mem

theorem bracket_fderiv (h : A.Good) (z v w : Pairs d ℂ) :
    bracket (fderiv ℂ A.f z v) (fderiv ℂ A.f z w) = bracket v w :=
  h.toExact.bracket_fderiv_of_analytic (h.analyticAt_f z) (h.analyticAt_k z) v w

private def inc : Pairs d ℝ →L[ℝ] Pairs d ℂ :=
  pi fun a => Complex.ofRealCLM.comp (proj a)

private def re : Pairs d ℂ →L[ℝ] Pairs d ℝ :=
  pi fun a => Complex.reCLM.comp (proj a)

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {f : Pairs d ℝ → E} {g : Pairs d ℂ → F}

private theorem restrict_aux (i : E →L[ℝ] F) (r : F →L[ℝ] E) (ri : Function.LeftInverse r i)
    (h : ∀ z, g (inc z) = i (f z)) (z : Pairs d ℝ) (hg : AnalyticAt ℂ g (inc z)) :
    AnalyticAt ℝ f z := by
  have eq : r ∘ g ∘ inc = f :=
    funext fun x => (congrArg r (h x)).trans (ri _)
  rw [← eq]
  exact (r.analyticAt _).comp (hg.restrictScalars.comp (inc.analyticAt z))

private theorem restrict_deriv (i : E →L[ℝ] F)
    (h : ∀ z, g (inc z) = i (f z)) (z : Pairs d ℝ)
    (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℂ g (inc z)) (v : Pairs d ℝ) :
    fderiv ℂ g (inc z) (inc v) = i (fderiv ℝ f z v) := by
  have dg := hg.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have dg' := dg.comp z inc.hasFDerivAt
  have df := i.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt
  rw [show g ∘ inc = i ∘ f from funext h] at dg'
  exact DFunLike.congr_fun (dg'.unique df) v

end

theorem realPart_analyticAt_f (h : A.Good) (z : Pairs d ℝ) :
    AnalyticAt ℝ A.realPart.f z :=
  restrict_aux inc re (fun _ => rfl) h.real.rel.f z (h.analyticAt_f _)

theorem realPart_analyticAt_k (h : A.Good) (z : Pairs d ℝ) :
    AnalyticAt ℝ A.realPart.k z :=
  restrict_aux Complex.ofRealCLM Complex.reCLM (fun _ => rfl) h.real.rel.k z (h.analyticAt_k _)

theorem realPart_analyticAt_cot (h : A.Good) (z : Pairs d ℝ) :
    AnalyticAt ℝ A.realPart.cot z :=
  restrict_aux Complex.ofRealCLM Complex.reCLM (fun _ => rfl) h.real.rel.cot z (h.analyticAt_cot _)

local notation "ι" => castVec Complex.ofRealHom

theorem fderiv_f_castVec (h : A.Good) (z v : Pairs d ℝ) :
    fderiv ℂ A.f (ι z) (ι v) = ι (fderiv ℝ A.realPart.f z v) :=
  restrict_deriv inc h.real.rel.f z (h.realPart_analyticAt_f z) (h.analyticAt_f _) v

theorem fderiv_k_castVec (h : A.Good) (z v : Pairs d ℝ) :
    fderiv ℂ A.k (ι z) (ι v) = (fderiv ℝ A.realPart.k z v : ℝ) :=
  restrict_deriv Complex.ofRealCLM h.real.rel.k z (h.realPart_analyticAt_k z) (h.analyticAt_k _) v

theorem realPart_exact (h : A.Good) : A.realPart.Exact where
  f z := (h.realPart_analyticAt_f z).differentiableAt
  k z := (h.realPart_analyticAt_k z).differentiableAt
  dk z v := by
    apply Complex.ofReal_injective
    rw [← h.fderiv_k_castVec, h.dk, h.fderiv_f_castVec, h.real.rel.f,
      bracket_castVec, bracket_castVec, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    rfl

theorem realPart_bracket_fderiv (h : A.Good) (z v w : Pairs d ℝ) :
    bracket (fderiv ℝ A.realPart.f z v) (fderiv ℝ A.realPart.f z w) = bracket v w :=
  h.realPart_exact.bracket_fderiv_of_analytic
    (h.realPart_analyticAt_f z) (h.realPart_analyticAt_k z) v w

theorem realPart_abs_det (h : A.Good) (z : Pairs d ℝ) :
    |(fderiv ℝ A.realPart.f z).det| = 1 :=
  Pairs.norm_det _ (h.realPart_bracket_fderiv z)

end Lift.Good
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Norm estimates

Sup norm on pairs. Also, for an exact lift, if input and output *reduced* values
are bounded on an analytic family, the variation of the contact along that family
is automatically bounded on a smaller domain (`cot_variation`).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

variable {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]

open Pairs

@[simp] theorem Axis.norm_sign (a : Axis d) : ‖(a.sign : 𝕜)‖ = 1 := by
  cases a <;> simp [sign]

@[simp] theorem Axis.norm_vec (a : Axis d) : ‖(a.vec : Pairs d 𝕜)‖ = 1 := by
  rw [vec, Pi.norm_single, norm_sign]

namespace Pairs

theorem norm_pq_le (z w : Pairs d 𝕜) :
    ‖pq z w‖ ≤ d * ‖z‖ * ‖w‖ := by
  rw [pq_apply, mul_assoc]
  apply le_trans (b := ∑ _ : Fin d, ‖z‖ * ‖w‖)
  · apply (norm_sum_le ..).trans
    exact Finset.sum_le_sum fun _ _ => (norm_mul_le ..).trans
      (mul_le_mul (norm_le_pi_norm ..) (norm_le_pi_norm ..) (norm_nonneg _) (norm_nonneg _))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem norm_bracket_le (z w : Pairs d 𝕜) :
    ‖bracket z w‖ ≤ 2 * d * ‖z‖ * ‖w‖ := by
  refine (norm_sub_le ..).trans ((add_le_add (norm_pq_le w z) (norm_pq_le z w)).trans ?_)
  rw [mul_right_comm _ ‖w‖, ← two_mul, ← mul_assoc, ← mul_assoc]

/-- Estimate a vector using its pairings. -/
theorem norm_le_of_bracket (z : Pairs d 𝕜) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w, ‖w‖ = 1 → ‖bracket w z‖ ≤ r) : ‖z‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun a => by
    rw [← bracket_vec_left a z]
    exact h _ (Axis.norm_vec a)

theorem norm_adjoint_le {A B : Pairs d 𝕜 →L[𝕜] Pairs d 𝕜}
    (h : ∀ w z, bracket w (A z) = bracket (B w) z) :
    ‖A‖ ≤ 2 * d * ‖B‖ := by
  have hd : 0 ≤ 2 * (d : ℝ) := by positivity
  have hn := mul_nonneg hd (norm_nonneg B)
  refine A.opNorm_le_bound hn fun z =>
    norm_le_of_bracket _ (mul_nonneg hn (norm_nonneg z)) ?_
  intro w hw
  rw [h]
  have hw' := B.le_opNorm w
  rw [hw, mul_one] at hw'
  exact (norm_bracket_le ..).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw' hd) (norm_nonneg z))

end Pairs

namespace Shape

variable (s : Shape d) (t : 𝕜) (z : Pairs d 𝕜)

private theorem mix_bound {a b : Axis d} (h : a.pair ≠ b.pair) :
    ‖z a • (b.vec : Pairs d 𝕜) + z b • (a.vec : Pairs d 𝕜)‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
  intro c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Axis.vec_apply]
  split
  · subst c
    have hn : b.swap ≠ a.swap := by
      intro e
      exact h (by rw [← a.pair_swap, ← b.pair_swap, e])
    rw [ite_eq_right hn, mul_zero, add_zero, norm_mul, Axis.norm_sign, mul_one]
    exact norm_le_pi_norm ..
  · rw [mul_zero, zero_add]
    split
    · rw [norm_mul, Axis.norm_sign, mul_one]
      exact norm_le_pi_norm ..
    · rw [mul_zero, norm_zero]
      exact norm_nonneg z

theorem norm_X_le : ‖s.X z‖ ≤ ‖z‖ ^ (s.degree - 1) := by
  cases s with
  | ct | lin => simp [X, degree]
  | quad a =>
    simp only [X, norm_smul, Axis.norm_vec, mul_one, degree]
    exact (norm_le_pi_norm z a).trans (pow_one ‖z‖).symm.le
  | cubic a =>
    rw [X, norm_smul, Axis.norm_vec, mul_one, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ..) 2
  | mix =>
    rw [X, degree, show 2 - 1 = 1 from rfl, pow_one]
    split
    · rw [norm_zero]
      exact norm_nonneg z
    · exact mix_bound z ‹_›

theorem norm_step_sub_le :
    ‖s.step t z - z‖ ≤ ‖t‖ * ‖z‖ ^ (s.degree - 1) := by
  rw [step, add_sub_cancel_left, norm_smul]
  exact mul_le_mul_of_nonneg_left (s.norm_X_le z) (norm_nonneg _)

theorem norm_step_le :
    ‖s.step t z‖ ≤ ‖z‖ + ‖t‖ * ‖z‖ ^ (s.degree - 1) :=
  (norm_add_le ..).trans <| add_le_add le_rfl <|
    (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (s.norm_X_le z) (norm_nonneg _))

private theorem rat_mul_le {x : 𝕜} {M : ℝ} (h : ‖x‖ ≤ M) (r : ℚ) (hr : |r| ≤ 1) :
    ‖r • x‖ ≤ M := by
  have hr' : ‖r‖ ≤ 1 := by
    rw [← Rat.norm_cast_real, Real.norm_eq_abs]
    exact_mod_cast hr
  exact (norm_smul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hr').trans h)

private theorem pow_bound (a : Axis d) (n : ℕ) : ‖z a ^ n‖ ≤ ‖z‖ ^ n := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ..) _

theorem norm_contact_le : ‖s.contact z‖ ≤ ‖z‖ ^ s.degree := by
  cases s with
  | ct => rw [contact, degree, pow_zero, norm_one]
  | lin =>
    rw [contact, degree, pow_one]
    exact rat_mul_le (norm_le_pi_norm ..) _ (by norm_num)
  | quad | mix =>
    rw [contact, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  | cubic =>
    rw [contact, degree]
    exact rat_mul_le (pow_bound ..) _ (by norm_num)

theorem norm_H_le : ‖s.H z‖ ≤ ‖z‖ ^ s.degree := by
  cases s with
  | ct => rw [H, degree, pow_zero, norm_one]
  | lin =>
    rw [H, degree, pow_one]
    exact norm_le_pi_norm ..
  | quad | cubic =>
    rw [H, degree]
    exact rat_mul_le (pow_bound ..) _ (by norm_num)
  | mix =>
    rw [H, degree]
    split
    · rw [norm_zero]
      exact sq_nonneg _
    · rw [norm_mul, sq]
      exact mul_le_mul (norm_le_pi_norm ..) (norm_le_pi_norm ..) (norm_nonneg _) (norm_nonneg _)

end Shape

namespace Sp

theorem norm_apply_le (A : Sp d 𝕜) (z : Pairs d 𝕜) : ‖A z‖ ≤ ‖A.clm‖ * ‖z‖ :=
  A.clm.le_opNorm z

theorem norm_clm_one_le : ‖(1 : Sp d 𝕜).clm‖ ≤ 1 :=
  ContinuousLinearMap.norm_id_le

theorem norm_clm_mul_le (A B : Sp d 𝕜) :
    ‖(A * B).clm‖ ≤ ‖A.clm‖ * ‖B.clm‖ :=
  A.clm.opNorm_comp_le B.clm

theorem norm_clm_inv_le (A : Sp d 𝕜) :
    ‖(A⁻¹).clm‖ ≤ 2 * d * ‖A.clm‖ :=
  norm_adjoint_le fun w z => by
    rw [clm_apply, clm_apply, ← A.bracket_apply w, apply_inv_apply]

theorem norm_clm_inv_sub_le (A B : Sp d 𝕜) :
    ‖(A⁻¹).clm - (B⁻¹).clm‖ ≤ 2 * d * ‖A.clm - B.clm‖ :=
  norm_adjoint_le fun w z => by
    change bracket w (A⁻¹ z - B⁻¹ z) = bracket (A w - B w) z
    rw [map_sub, map_sub, LinearMap.sub_apply,
      ← A.bracket_apply w, apply_inv_apply, ← B.bracket_apply w, apply_inv_apply]

theorem norm_clm_scale_le {r : Fin d → 𝕜ˣ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a : Axis d, ‖(a.factor r : 𝕜)‖ ≤ M) :
    ‖(scale r).clm‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro z
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg z))).2
  intro a
  rw [clm_apply, scale_apply, norm_mul]
  exact mul_le_mul (h a) (norm_le_pi_norm ..) (norm_nonneg _) hM

theorem norm_clm_squeeze_le (i : Fin d) {u : 𝕜ˣ} {M : ℝ} (hM : 1 ≤ M)
    (hu : ‖(u : 𝕜)‖ ≤ M) (hu' : ‖((u⁻¹ : 𝕜ˣ) : 𝕜)‖ ≤ M) :
    ‖(squeeze i u).clm‖ ≤ M := by
  apply norm_clm_scale_le (zero_le_one.trans hM)
  rintro (a | a)
  · rw [Axis.factor]
    split
    · exact hu
    · rwa [Units.val_one, norm_one]
  · rw [Axis.factor]
    split
    · exact hu'
    · rwa [inv_one, Units.val_one, norm_one]

end Sp

namespace Root

variable (r : Root d) (t u : 𝕜)

@[simp] theorem degree_shape : r.shape.degree = 2 := by cases r <;> rfl

theorem norm_clm_sp_sub_le :
    ‖(r.sp t).clm - (r.sp u).clm‖ ≤ ‖t - u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  rw [sub_apply, Sp.clm_apply, Sp.clm_apply, sp_apply, sp_apply,
    Shape.step, Shape.step, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (r.shape.norm_X_le z).trans (by rw [degree_shape, pow_one])

theorem norm_clm_sp_le : ‖(r.sp t).clm‖ ≤ 1 + ‖t‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [Sp.clm_apply, sp_apply, add_mul, one_mul]
  exact (r.shape.norm_step_le t z).trans (by rw [degree_shape, pow_one])

end Root

namespace Lift.Exact

open Metric

private theorem deriv_aux {q : ℂ → Pairs d ℂ} {M : ℝ}
    (hd : Differentiable ℂ q) (h : ∀ t, ‖t‖ < 2 → ‖q t‖ ≤ M) {t : ℂ}
    (ht : ‖t‖ ≤ 1) :
    ‖pq (q t) (deriv q t)‖ ≤ d * M * (M + M) := by
  have hn := h t (ht.trans_lt one_lt_two)
  have hd' : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  refine (norm_pq_le ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left hn hd') ?_
    (norm_nonneg _) (mul_nonneg hd' ((norm_nonneg _).trans hn)))
  rw [← div_one (M + M)]
  apply Complex.norm_deriv_le_div_of_mapsTo_ball hd.differentiableOn _ zero_lt_one
  intro u hu
  rw [mem_closedBall, dist_eq_norm]
  apply (norm_sub_le ..).trans
  refine add_le_add (h u ?_) hn
  calc
    ‖u‖ = dist u 0 := (dist_zero_right _).symm
    _ ≤ dist u t + dist t 0 := dist_triangle ..
    _ < 1 + 1 := add_lt_add_of_lt_of_le hu (by rwa [dist_zero_right])
    _ = 2 := one_add_one_eq_two

/-- Uniform bound for variation of contact along disks under boundedness
of both reduced coordinates. -/
theorem cot_variation {A : Lift d ℂ} (ha : A.Exact)
    {q : ℂ → Pairs d ℂ} {M : ℝ} (hd : Differentiable ℂ q)
    (hin : ∀ t, ‖t‖ < 2 → ‖q t‖ ≤ M) (hout : ∀ t, ‖t‖ < 2 → ‖A.f (q t)‖ ≤ M) :
    ‖A.cot (q 1) - A.cot (q 0)‖ ≤ 4 * d * M ^ 2 := by
  have hf := ha.cot.comp hd
  have hder (t) (ht : t ∈ closedBall (0 : ℂ) 1) :
      ‖deriv (A.cot ∘ q) t‖ ≤ 4 * d * M ^ 2 := by
    rw [mem_closedBall, dist_zero_right] at ht
    have hq := (hd t).hasDerivAt
    rw [((ha.cot _).hasFDerivAt.comp_hasDerivAt t hq).deriv, ha.dcot,
      ← ((ha.f _).hasFDerivAt.comp_hasDerivAt t hq).deriv]
    exact (norm_sub_le ..).trans ((add_le_add (deriv_aux hd hin ht)
      (deriv_aux (ha.f.comp hd) hout ht)).trans_eq (by ring))
  have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have ho : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall, dist_zero_right, norm_one]
  have := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hf t) hder hz ho
  rw [sub_zero, norm_one, mul_one] at this
  exact this

end Lift.Exact
end OAI.MathematicalPhysics.NewtonianGravity.Three
