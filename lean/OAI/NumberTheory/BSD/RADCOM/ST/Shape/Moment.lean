module
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.RealParts
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Minimal second moment gives fullness
-/

noncomputable section

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QGroup

open scoped RealInnerProductSpace

variable (G : QGroup)

/-- Second moment of the real part. -/
@[expose] public def moment : ℝ := ∫ g : G, (g : ℍ).re ^ 2 ∂G.haar

private lemma Mint (x : ℍ) :
    Integrable (fun g : G => ⟪(g : ℍ), x⟫ • (g : ℍ)) G.haar :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

private def M : ℍ →ₗ[ℝ] ℍ where
  toFun x := ∫ g : G, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂G.haar
  map_add' x y := by
    simp only [inner_add_right, add_smul, integral_add (Mint G x) (Mint G y)]
  map_smul' c x := by simp only [real_inner_smul_right, mul_smul, integral_smul, RingHom.id_apply]

private lemma inner_M (y x : ℍ) :
    ⟪y, M G x⟫ = ∫ g : G, ⟪x, (g : ℍ)⟫ * ⟪y, (g : ℍ)⟫ ∂G.haar := by
  refine ((innerSL ℝ y).integral_comp_comm (Mint G x)).symm.trans ?_
  congr 1 with g
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm x]

private lemma diag_M (x : G) :
    ⟪M G x, (x : ℍ)⟫ = moment G := by
  rw [real_inner_comm, inner_M, moment]
  symm
  rw [← integral_mul_left_eq_self _ x⁻¹]
  congr 1 with g

  rw [real_inner_quat_def', ← inv_coe_eq_star, pow_two]
  rfl

private lemma hs_M (T : ℍ →ₗ[ℝ] ℍ) :
    ∑ i, ⟪T (qb i), M G (qb i)⟫ = ∫ g : G, ⟪T g, (g : ℍ)⟫ ∂G.haar := by
  simp only [inner_M]
  rw [← integral_finsetSum]
  · congr 1 with g
    have h : ∑ i, ⟪qb i, (g : ℍ)⟫ • T (qb i) = T g := by
      simpa using congrArg T (qb.sum_repr' (g : ℍ))
    rw [← h, sum_inner]
    simp only [real_inner_smul_left]
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

private lemma hs_trace :
    ∑ i, ⟪qb i, M G (qb i)⟫ = 1 := by
  simpa [real_inner_self_eq_norm_sq] using hs_M G LinearMap.id

private lemma hs_norm :
    ∑ i, ‖M G (qb i)‖ ^ 2 = moment G := by
  simpa [real_inner_self_eq_norm_sq, diag_M] using hs_M G (M G)

private lemma frob_diff :
    ∑ i, ‖(4⁻¹ : ℝ) • qb i - M G (qb i)‖ ^ 2 = moment G - 1/4 := by
  simp only [norm_sub_sq_real, norm_smul, qb.orthonormal.1, mul_one, real_inner_smul_left,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_norm, hs_trace]
  norm_num
  ring

public lemma le_moment : 1/4 ≤ moment G := by
  rw [← sub_nonneg, ← frob_diff]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma covariance (h : moment G ≤ 1/4) (x : ℍ) :
    M G x = (4⁻¹ : ℝ) • x := by
  have e : M G = (4⁻¹ : ℝ) • LinearMap.id := by
    apply qb.toBasis.ext
    intro i
    change M G (qb i) = (4⁻¹ : ℝ) • qb i
    have hz := frob_diff G
    rw [le_antisymm h (le_moment G), sub_self] at hz
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i
      (Finset.mem_univ _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))).symm
  rw [e]
  rfl

private def SumRep (x : ℍ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ g : Fin n → G, ∑ i, (g i : ℍ) = x

variable {G}

private lemma sum_unit (x : G) : SumRep G x :=
  ⟨1, by decide, fun _ => x, by simp⟩

private lemma SumRep.add {x y : ℍ} (hx : SumRep G x) (hy : SumRep G y) :
    SumRep G (x + y) := by
  obtain ⟨n,hn,f,rfl⟩ := hx
  obtain ⟨m,hm,g,rfl⟩ := hy
  exact ⟨n+m, by omega, Fin.append f g, by simp [Fin.sum_univ_add]⟩

private lemma SumRep.left {x : ℍ} (hx : SumRep G x) (g : G) :
    SumRep G ((g : ℍ) * x) := by
  obtain ⟨n,hn,f,rfl⟩ := hx
  exact ⟨n, hn, fun i => g * f i, by simp [Finset.mul_sum]⟩

variable [Infinite G]

private lemma SumRep.neg {x : ℍ} (hx : SumRep G x) : SumRep G (-x) := by
  simpa using hx.left ⟨_, G.neg_one_mem_of_infinite⟩

private lemma sum_zero : SumRep G 0 := by
  have h := sum_unit (1 : G)
  simpa using h.add h.neg

private lemma SumRep.zsmul {x : ℍ} (hx : SumRep G x) (n : ℤ) : SumRep G (n • x) := by
  induction n using Int.induction_on with
  | zero => simpa using (sum_zero (G := G))
  | succ n ih => simpa [add_smul] using ih.add hx
  | pred n ih => simpa [sub_smul, sub_eq_add_neg, add_smul] using ih.add hx.neg

private lemma SumRep.scale {x : ℍ} (hx : SumRep G x) (a : ℝ) :
    SumRep G (a • x) := by
  obtain ⟨g,hg⟩ := exists_re (G := G) (a := Int.fract a / 2)
    (by linarith [Int.fract_nonneg a]) (by linarith [Int.fract_lt_one a])
  have hs := (hx.left g).add (hx.left g⁻¹)
  have e : 2 * (g : ℍ).re = Int.fract a := by rw [hg]; ring
  rw [← add_mul, coe_inv, inv_coe_eq_star, Quaternion.self_add_star,
    show (2 : ℍ) = ((2 : ℝ) : ℍ) from (map_ofNat (algebraMap ℝ ℍ) 2).symm,
    ← Quaternion.coe_mul, e, Quaternion.coe_mul_eq_smul] at hs
  rw [← Int.floor_add_fract a, add_smul, Int.cast_smul_eq_zsmul]
  exact (hx.zsmul _).add hs

private def sums (G : QGroup) [Infinite G] : Submodule ℝ ℍ where
  carrier := {x | SumRep G x}
  zero_mem' := sum_zero
  add_mem' := SumRep.add
  smul_mem' a _ hx := SumRep.scale hx a

public lemma full_of_moment (h : moment G ≤ 1/4) : G.Full where
  neg_one_mem := G.neg_one_mem_of_infinite
  integral_coe := by
    have e := integral_mul_left_eq_self (μ := G.haar) (fun g : G => (g : ℍ))
      ⟨_, G.neg_one_mem_of_infinite⟩
    simp [integral_neg] at e
    exact neg_eq_self.mp e
  cov := covariance G h
  sum y := by
    change y ∈ sums G
    suffices sums G = ⊤ by rw [this]; trivial
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply le_bot_iff.mp
    intro x hx
    have p (g : G) : ⟪(g : ℍ), x⟫ = 0 := hx _ (sum_unit g)
    have e : M G x = 0 := by simp [M, p]
    rw [covariance G h, smul_eq_zero] at e
    exact e.resolve_left (by norm_num)

end OAI.NumberTheory.BSD.RADCOM.QGroup
