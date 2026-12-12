module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PolynomialGrowth
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Big-O and Soft, and matrix formulas

Forward Soft bridge as FlagGeneration.CurveDetection.PolylogGrowth; inverse matrix by direct computation.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open Matrix Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Elementwise

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

lemma tiles_inv (B : GL k ℂ) (V : k → GL n ℂ) (W : GL (k × n) ℂ)
    (h : ∀ i u j v, W.val (i,u) (j,v) = B.val i j * (V i).val u v) :
    W⁻¹.val = Matrix.of fun a b => B⁻¹.val a.1 b.1 * (V b.1)⁻¹.val a.2 b.2 := by
  let R := Matrix.of fun a b : k × n => B⁻¹.val a.1 b.1 * (V b.1)⁻¹.val a.2 b.2
  suffices e : R * W.val = 1 by
    change W⁻¹.val = R
    rw [← one_mul W⁻¹.val, ← e, mul_assoc, Units.mul_inv,mul_one]
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,h,R,Matrix.of_apply]
  simp_rw [mul_mul_mul_comm (B⁻¹.val i _) _ (B.val _ j), ← Finset.mul_sum,
    ← Matrix.mul_apply, Units.inv_mul]
  rw [← Finset.sum_mul, ← Matrix.mul_apply, Units.inv_mul]
  by_cases g : u = v <;> simp [Matrix.one_apply,g]

variable {X : Type} {l : Filter X} {b : X → ℝ}

def drift (l : Filter X) (b : X → ℝ) (W : X → GL n ℂ) :=
  Soft l b (fun x => (W x).val) ∧ Soft l b (fun x => (W x)⁻¹.val)

variable {E : Type} [Norm E]

private lemma soft_big {f : X → E} (h : ∀ x, 1 ≤ b x) (d : ℕ)
    (t : ∀ᶠ x in l, ‖f x‖ ≤ Soft.cap (b x)^d) :
    f =O[l] fun x => b x ^ d := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨2^d, t.mono fun x e => e.trans ?_⟩
  have := h x
  have p : 0 ≤ b x := zero_le_one.trans this
  rw [norm_pow, Real.norm_of_nonneg p, ← mul_pow]
  apply pow_le_pow_left₀ (Soft.cap_nonneg _)
  rw [Soft.cap, Real.norm_of_nonneg p,max_le_iff]
  constructor <;> linarith

private lemma big_soft {f : X → E} {d : ℕ}
    (t : f =O[l] fun x => b x ^ d) : Soft l b f := by
  obtain ⟨c,h⟩ := Asymptotics.isBigO_iff.mp t
  exact ((Soft.const c).mul (Soft.self.pow d).norm).of_le h

lemma drift_iff (W : X → GL n ℂ) (p : ∀ x, 1 ≤ b x) :
    drift l b W ↔
      ∃ d : ℕ, ((fun x => (W x).val) =O[l] fun x => b x ^ d) ∧
        ((fun x => (W x)⁻¹.val) =O[l] fun x => b x ^ d) := by
  constructor
  · rintro ⟨t,u⟩
    obtain ⟨d,e⟩ := t.both u
    exact ⟨d, soft_big p d (e.mono fun _ => And.left), soft_big p d (e.mono fun _ => And.right)⟩
  · rintro ⟨d,t,u⟩
    exact ⟨big_soft t,big_soft u⟩

omit [DecidableEq n] in
private lemma grid (f : X → Matrix n n ℂ) :
    Soft l b f ↔ ∀ i j, Soft l b (fun x => f x i j) := by
  change Soft l b (fun x i j => f x i j) ↔ _
  exact ⟨fun h i j => (h.apply i).apply j, fun h => Soft.pi fun i => Soft.pi (h i)⟩

lemma drift_induce (B : X → Matrix k k ℂ) {B₀ : Matrix k k ℂ}
    (V : k → X → GL n ℂ) (W : X → GL (k × n) ℂ)
    (lim : Tendsto B l (𝓝 B₀)) (unit : IsUnit B₀)
    (h : ∀ x i u j v, (W x).val (i,u) (j,v) = B x i j * (V i x).val u v)
    (t : ∀ i, drift l b (V i)) :
    drift l b W := by
  constructor
  · apply (grid _).mpr
    rintro ⟨i,u⟩ ⟨j,v⟩
    simp_rw [h]
    exact ((grid _).mp (Soft.of_tendsto lim) i j).mul ((grid _).mp (t i).1 u v)
  · apply (grid _).mpr
    rintro ⟨i,u⟩ ⟨j,v⟩
    have d := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
    have it := (continuousAt_matrix_inv B₀ (by
      simp only [funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ d)).tendsto.comp lim
    refine (((grid _).mp (Soft.of_tendsto it) i j).mul
      ((grid _).mp (t j).2 u v)).congr ?_
    filter_upwards [((continuous_id.matrix_det.tendsto B₀).comp lim).eventually_ne d] with x dx
    have e := (Matrix.isUnit_iff_isUnit_det _).mpr dx.isUnit
    rw [tiles_inv e.unit (fun i => V i x) _ (h x)]
    simp only [Matrix.of_apply,Matrix.coe_units_inv]
    rfl

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
