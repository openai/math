module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
An elementary lattice comparison: a finite-group module of finite type over ℤ,
realized up to finite torsion as a full lattice in a real permutation module,
contains the integral permutation module up to finite index. Approximate a
large multiple of the standard basis; sum over the group to retain equivariance.
Used for S-units and also to compare two integral permutation modules.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open Filter Topology

variable {I G A : Type} [AddCommGroup A]

private theorem approx
    (f : A →+ (I → ℝ)) {x : I → ℝ} (hx : x ∈ Submodule.span ℝ (Set.range f)) :
    ∀ c : ℝ, ∃ u : ℝ → A, Tendsto (fun t => t⁻¹ • f (u t)) atTop (𝓝 (c • x)) := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    have hu (a : ℝ) (ha : 0 ≤ a) :
        Tendsto (fun t => t⁻¹ • f (⌊a * t⌋₊ • x)) atTop (𝓝 (a • f x)) := by
      simpa only [Nat.cast_smul_eq_nsmul, map_nsmul, div_eq_inv_mul, mul_smul] using
        (tendsto_nat_floor_mul_div_atTop ha).smul_const (f x)
    intro c
    rcases le_total 0 c with h | h
    · exact ⟨_, hu c h⟩
    · exact ⟨fun t => -(⌊(-c) * t⌋₊ • x), by simpa using (hu (-c) (neg_nonneg.mpr h)).neg⟩
  | zero => exact fun c => ⟨fun _ => 0, by simp⟩
  | add x y _ _ h₁ h₂ =>
    intro c
    obtain ⟨u, hu⟩ := h₁ c
    obtain ⟨v, hv⟩ := h₂ c
    exact ⟨fun t => u t + v t, by simpa [smul_add] using hu.add hv⟩
  | smul a x _ ih =>
    intro c
    simpa [smul_smul] using ih (c * a)

variable [Group G] [MulAction G I]

private theorem find_vectors [Fintype I] [Fintype G]
    (r : G →* AddMonoid.End A) (f : A →+ (I → ℝ))
    (hf : ∀ g x i, f (r g x) i = f x (g⁻¹ • i))
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    ∃ (v : I → A) (c : ℝ), (∀ g i, r g (v i) = v (g • i)) ∧
      LinearIndependent ℝ (fun i => c • f (v i)) := by
  classical
  let b := Pi.basisFun ℝ I
  let n : ℝ := Fintype.card G
  choose u hu using fun i => approx f (show b i ∈ _ by rw [hspan]; trivial) n⁻¹
  let v (t : ℝ) (i : I) := ∑ g : G, r g (u (g⁻¹ • i) t)
  have heq (t : ℝ) (g : G) (i : I) : r g (v t i) = v t (g • i) := by
    unfold v
    rw [map_sum]
    refine Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ (fun h => ?_)
    rw [mul_inv_rev, mul_smul, inv_smul_smul, map_mul]
    rfl
  have hc (g : G) (i j : I) :
      Tendsto (fun t => t⁻¹ * f (r g (u (g⁻¹ • i) t)) j) atTop
        (𝓝 (n⁻¹ * b i j)) := by
    simpa [hf, b, Pi.single_apply] using
      tendsto_pi_nhds.mp (hu (g⁻¹ • i)) (g⁻¹ • j)
  have hlim : Tendsto (fun t i => t⁻¹ • f (v t i)) atTop (𝓝 (fun i => b i)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simpa [v, Finset.mul_sum, n, ← mul_assoc] using
      tendsto_finsetSum Finset.univ (fun g _ => hc g i j)
  have ev := hlim.eventually (isOpen_setOfPred_linearIndependent.mem_nhds b.linearIndependent)
  obtain ⟨t, ht⟩ := ev.exists
  exact ⟨v t, _, heq t, ht⟩

/-- A full equivariant lattice (up to finite torsion) in a real permutation module
contains a permutation lattice of finite index. -/
theorem permutation_lattice [Finite I] [Finite G] [Module.Finite ℤ A]
    (r : G →* AddMonoid.End A) (f : A →+ (I → ℝ))
    (hf : ∀ g x i, f (r g x) i = f x (g⁻¹ • i))
    (hspan : Submodule.span ℝ (Set.range f) = ⊤)
    (hdim : Module.finrank ℤ A = Nat.card I) :
    ∃ e : (I → ℤ) →+ A, (∀ g x, e (fun i => x (g⁻¹ • i)) = r g (e x)) ∧
      Function.Injective e ∧ Finite (A ⧸ e.range) := by
  cases nonempty_fintype I
  cases nonempty_fintype G
  obtain ⟨v, c, heq, hv⟩ := find_vectors r f hf hspan
  let e : (I → ℤ) →+ A := {
    toFun x := ∑ i, x i • v i
    map_zero' := by simp
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  }
  have hi : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).mpr fun x hx => ?_
    have h0 : ∑ i, (x i : ℝ) • (c • f (v i)) = 0 := by
      simp_rw [smul_comm (_ : ℝ) c, Int.cast_smul_eq_zsmul, ← map_zsmul]
      rw [← Finset.smul_sum, ← map_sum]
      change c • f (e x) = 0
      rw [hx, map_zero, smul_zero]
    ext i
    simpa using linearIndependent_iff'.mp hv Finset.univ _ h0 i (Finset.mem_univ _)
  refine ⟨e, ?_, hi, ?_⟩
  · intro g x
    simp only [e, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul, heq]
    symm
    refine Fintype.sum_bijective _ (MulAction.bijective g) _ _ fun i => ?_
    rw [inv_smul_smul]
  · let f' := e.toIntLinearMap
    change Finite (A ⧸ f'.range)
    let := Submodule.Quotient.module f'.range
    apply Module.finite_of_fg_torsion
    apply Module.finrank_eq_zero_iff_isTorsion.mp
    simpa [f'.finrank_range_of_inj hi, hdim, Nat.card_eq_fintype_card] using
      f'.range.finrank_quotient_add_finrank
