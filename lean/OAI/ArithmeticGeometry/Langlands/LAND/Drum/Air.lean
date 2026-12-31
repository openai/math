module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Pool
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # All boards in one Hilbert space -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {S F K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Field K]
    {a : S} {g : Price S F}
open scoped RealInnerProductSpace

abbrev Air : Type := lp (fun _ : ℕ ↦ ℝ) 2
abbrev Grid (d : ℕ) := EuclideanSpace ℝ (Fin d)


namespace Air

def e (n : ℕ) : Air := lp.single 2 n 1

lemma dot (m n : ℕ) : ⟪e m,e n⟫ = if m=n then 1 else 0 := by
  rw [e,e,lp.inner_single_left,lp.single_apply,Pi.single_apply]
  split <;> simp

lemma unit (n : ℕ) : ‖e n‖ = 1 := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity),← real_inner_self_eq_norm_sq,dot]
  simp

def lift (d : ℕ) : Grid d →ₗᵢ[ℝ] Air where
  toFun x := ∑ i : Fin d, x i • e (i.val+2)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t x := by simp [mul_smul,Finset.smul_sum]
  norm_map' x := by
    change ‖∑ i : Fin d, x i • e (i.val+2)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      ← real_inner_self_eq_norm_sq,sum_inner]
    simp [inner_sum, real_inner_smul_left,real_inner_smul_right,dot,
      Fin.val_inj,Real.norm_eq_abs]
    simp [sq]

lemma perp {d : ℕ} (x : Grid d) : ⟪e 1,lift d x⟫ = 0 := by
  change ⟪_,∑ i : Fin d, x i • e (i.val+2)⟫ = _
  simp [inner_sum,real_inner_smul_right,dot]


def vertices : ℕ ⊕ ℕ → Air
  | .inl n => ((1/2:ℝ)^n) • e n
  | .inr n => (-((1/2:ℝ)^n)) • e n

def pool : Set Air := convexHull ℝ (Set.range vertices)

lemma node (i) : vertices i ∈ pool := subset_convexHull _ _ ⟨i,rfl⟩

lemma cover : ∃ k, (runway (e 1)).Cover pool k := by
  apply hull_cover
  apply Summable.sum <;>
    simpa [Function.comp_def,vertices,norm_smul,unit] using
      summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)

private lemma axis (n : ℕ) {t : ℝ} (ht : |t| ≤ (1/2)^n) : t • e n ∈ pool := by
  let r := (1/2:ℝ)^n
  let a := (r+t)/(2*r)
  let b := (r-t)/(2*r)
  have hr : 0 < r := by unfold r; positivity
  have h : -r ≤ t ∧ t ≤ r := abs_le.mp ht
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hx := (convex_convexHull ℝ _) (node (.inl n)) (node (.inr n)) ha hb
    (by unfold a b; field_simp; ring)
  rw [vertices,vertices,smul_smul,smul_smul,← add_smul,
    show a * r + b * -r = t by unfold a b; field_simp; ring] at hx
  exact hx


lemma local_pool {d : ℕ} (x : Grid d) : ∀ᶠ t in 𝓝 (0:ℝ), t • lift d x ∈ pool := by
  change ∀ᶠ t in 𝓝 (0:ℝ), t • (∑ i : Fin d, x i • e (i.val+2)) ∈ pool
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty =>
    have hz : (0:Air) ∈ pool := by simpa using axis 0 (t := 0) (by simp)
    simp [hz]
  | @insert i s hi ih =>
    have two : Tendsto (fun t : ℝ ↦ 2*t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul 2
    have near : Tendsto (fun t ↦ |2*t*x i|) (𝓝 0) (𝓝 0) := by
      simpa using (two.mul_const (x i)).abs
    filter_upwards [two.eventually ih,near.eventually (ge_mem_nhds
      (show (0:ℝ)<(1/2)^(i.val+2) by positivity))] with t h k
    have p : (0:ℝ) ≤ 1/2 := by norm_num
    have tz := convex_convexHull ℝ _ (axis _ k) h p p (by norm_num)
    rw [Finset.sum_insert hi,smul_add]
    rw [← smul_smul (2*t), smul_smul, smul_smul (1/2:ℝ),
      show 1/2 * (2*t) = t by ring] at tz
    exact tz

end Air

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
