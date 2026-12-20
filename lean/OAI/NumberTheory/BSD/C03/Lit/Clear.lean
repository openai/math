module

public import OAI.NumberTheory.BSD.C03.Lit.Consequences
public import OAI.NumberTheory.BSD.C03.Lit.ApproxBudget
import OAI.NumberTheory.BSD.C03.Lit.Approx

/-!
# Clearing literal denominators

With a budget at infinity and zero budget at all finite places,
denominators can be cleared by a common zero-cost scalar.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Classical Topology Kronecker

namespace OAI.NumberTheory.BSD.Lit

variable {F : Amb}

namespace Budget

variable [NumberField F]

/-- Finite-place minimal nonnegative log bound for one element. -/
def den {x : ℂ} (hx : x ∈ F) : Budget F :=
  of_av le_rfl
    (fun w => if w.base = none then 0 else Real.log (max 1 (w.v x)))
    (OnField.base.comp₂ (OnField.abs hx)
      (fun p r => if p = none then 0 else Real.log (max 1 r)))
    (by
      filter_upwards [cofinite_v_le_one (le_alg F hx)] with p hp e
      rw [max_eq_left (hp e)]
      simp)

theorem den_apply {x : ℂ} (hx : x ∈ F) (w) :
    den hx w = if w.base = none then 0 else Real.log (max 1 (w.v x)) :=
  rfl

theorem exp_den {x : ℂ} (hx : x ∈ F) (w : World) (hw : w.base ≠ none) :
    Real.exp (den hx w) = max 1 (w.v x) := by
  rw [den_apply, ite_eq_right hw, Real.exp_log (zero_lt_one.trans_le (le_max_left ..))]

theorem fits_den {x : ℂ} (hx : x ∈ F) : (den hx).Fits := by
  intro w hw
  rw [exp_den hx w hw]
  rcases le_total 1 (w.v x) with h|h
  · exact ⟨⟨x,hx⟩,(max_eq_right h).symm⟩
  · exact ⟨1,by simp [max_eq_left h]⟩

private theorem exists_den {ι : Type*} (s : Finset ι) (x : ι → ℂ)
    (h : ∀ i ∈ s, x i ∈ F) :
    ∃ d : Budget F, d.Fits ∧
      ∀ (w : World) (r : ℝ), d w ≤ r ↔
        0 ≤ r ∧ (w.base ≠ none → ∀ i ∈ s, w.v (x i) ≤ Real.exp r) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,.zero, by simp⟩
  | @insert i s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨d,fd,hd⟩ := ih h.2
    refine ⟨den h.1 ⊔ d, (fits_den h.1).sup fd, fun w r => ?_⟩
    rw [sup_apply, sup_le_iff, hd, Finset.forall_mem_insert]
    by_cases hw : w.base = none
    · simp [hw,den_apply]
    · rw [← Real.exp_le_exp, exp_den h.1 w hw, max_le_iff, Real.one_le_exp_iff]
      tauto

end Budget

/-- A common nonzero integral denominator for a finite tuple. Log size
at infinity bounded by mean finite-place cost plus a field constant. -/
theorem exists_clear (F : Amb) [NumberField F] :
    ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (x : ι → ℂ), (∀ i, x i ∈ F) →
      ∃ z ∈ F, z ≠ 0 ∧ IsIntegral ℤ z ∧ (∀ i, IsIntegral ℤ (z * x i)) ∧
        ∀ g : World → ℝ, WFinite g → (∀ w, 0 ≤ g w) →
          (∀ w : World, w.base ≠ none → ∀ i, w.v (x i) ≤ Real.exp (g w)) →
          ∀ w : World, w.base = none → w.v z ≤ Real.exp (C + asum g) := by
  obtain ⟨C,-,hC⟩ := Budget.approx_cost F
  refine ⟨C,?_⟩
  intro ι inst x hx
  obtain ⟨d,fd,hd⟩ := Budget.exists_den Finset.univ x (fun i _ => hx i)
  simp only [Finset.mem_univ, forall_true_left] at hd
  have nd (w) := ((hd w _).mp le_rfl).1
  obtain ⟨z,hz,z0,h⟩ := (hC _ (fd.neg.add (.arch (C+d.degree))) (by simp)).zero
  simp only [Budget.add_apply,Budget.neg_apply,Budget.smul_apply,Budget.rat_apply] at h
  have hfin (w : World) (hw : w.base ≠ none) : w.v z ≤ Real.exp (-d w) := by
    simpa [hw] using h w
  refine ⟨z,hz,z0,?_,?_,?_⟩
  · exact isIntegral_of_v_le_one (le_alg F hz) fun w hw =>
      (hfin w hw).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nd w)))
  · intro i
    apply isIntegral_of_v_le_one (le_alg F (mul_mem hz (hx i)))
    intro w hw
    rw [map_mul]
    refine (mul_le_mul (hfin w hw) (((hd w _).mp le_rfl).2 hw i)
      (w.v.nonneg _) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · intro g fg ng hg w hw
    have hle : d.degree ≤ asum g :=
      asum_mono d.wFinite fg fun w => (hd w _).mpr ⟨ng w,hg w⟩
    refine (h w).trans (Real.exp_le_exp.mpr ?_)
    rw [ite_eq_left hw, mul_one]
    linarith [nd w]

namespace Space.Mat

variable {Ω : Amb} {X Y : Space} {A : X.Mat Y} {r : ℝ}

theorem Cost.clear (h : A.Cost (r • Budget.rat none : Budget Ω)) :
    ∃ z : ℕ+ → ℂ, (∀ D, z D ≠ 0) ∧ (Mat.scalar unit z).Cost (0 : Budget Ω) ∧
      (∀ D, IsIntegral ℤ (z D)) ∧
      ∀ᶠ D in dlarge, ∀ i j, IsIntegral ℤ ((z • A) D i j) := by
  obtain ⟨F,hF,i,hA⟩ := h.over_nf
  obtain ⟨C,hC⟩ := exists_clear F
  let x (D : ℕ+) (p : Y.idx D × X.idx D) :=
    if A D p.1 p.2 ∈ F then A D p.1 p.2 else 0
  have hx (D p) : x D p ∈ F := by
    unfold x; split; assumption; exact zero_mem _
  choose z mem ne int prod arch using (fun D => hC _ (x D) (hx D))
  have hp : ∀ᶠ D in dlarge, ∀ i j, IsIntegral ℤ ((z • A) D i j) := by
    filter_upwards [hA] with D hD i j
    simpa [x,hD] using prod D (i,j)
  refine ⟨z,ne,?_,int,hp⟩
  rw [← zero_smul ℝ (Budget.rat none : Budget Ω)]
  apply Cost.of_integral hF ((Over.scalar_unit_iff z).mpr (Eventually.of_forall mem))
  · refine Eventually.of_forall (fun D i j => ?_)
    cases i; cases j; simpa using int D
  intro ε hε
  filter_upwards [hA,h.bound _ (half_pos hε),
    eventually_le_radius (half_pos hε) (Real.exp C)] with D hD hh hc w hw i j
  obtain ⟨g,fg,ng,sg,hg⟩ := hh
  have hfin (w : World) (hw : w.base ≠ none) (p) :
      w.v (x D p) ≤ Real.exp (K D * g w) := by
    simpa [x,hD,hw] using hg w p.1 p.2
  have hz := arch D _ (fg.const_mul (K D))
    (fun w => mul_nonneg (K_cast_pos D).le (ng w)) hfin w hw
  have hz' : w.v (z D) ≤ radius D ε := by
    refine hz.trans ?_
    rw [asum_const_mul, radius, Real.exp_le_exp]
    rw [radius, Real.exp_le_exp] at hc
    linarith [mul_le_mul_of_nonneg_left sg (K_cast_pos D).le]
  cases i; cases j; simpa using hz'

theorem Cost.clear_nonneg {d : Budget Ω} (h : A.Cost d) (hd : 0 ≤ d) :
    ∃ z : ℕ+ → ℂ, (∀ D, z D ≠ 0) ∧
      (Mat.scalar unit z).Cost (d.degree • Budget.rat none - d) ∧
      (∀ᶠ D in dlarge, IsIntegral ℤ (z D)) ∧
      ∀ᶠ D in dlarge, ∀ i j, IsIntegral ℤ ((z • A) D i j) := by
  obtain ⟨x,x0,hx⟩ := Mat.principal (d.degree • Budget.rat none - d) (by simp)
  obtain ⟨u,u0,hu,iu,iux⟩ := (hx.mono (sub_le_self _ hd)).clear
  have hxA := h.smul hx
  rw [sub_add_cancel] at hxA
  obtain ⟨v,v0,hv,iv,ivx⟩ := hxA.clear
  refine ⟨u*v*x,fun D => mul_ne_zero (mul_ne_zero (u0 D) (v0 D)) (x0 D),?_,?_,?_⟩
  · simpa only [zero_add,scalar_mul_scalar] using (hu.mul hv).mul hx
  · filter_upwards [iux] with D hD
    rw [mul_comm u v,_root_.mul_assoc,Pi.mul_apply]
    apply (iv D).mul
    simpa using hD () ()
  · filter_upwards [ivx] with D hD i j
    rw [SemigroupAction.mul_smul,SemigroupAction.mul_smul]
    exact (iu D).mul (hD i j)

end Space.Mat
end OAI.NumberTheory.BSD.Lit

end
end
