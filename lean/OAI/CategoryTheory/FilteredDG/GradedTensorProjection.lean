import OAI.CategoryTheory.FilteredDG.AssociatedGraded

/-!
Linear extensions of the leading-term maps detect each pair of filtration degrees. This proves that
the tensor comparison on associated graded complexes is injective.
-/

/-!
## Leading coefficient products are independent

Split each leading coefficient map at vector level by extending it to all vectors.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

namespace ChangeBounds.GradedTensorProjection

open Limits
variable (P : WeightFiltration X) (Q : WeightFiltration Y)

def extendLead (i : ℕ) : X →ₗ[ℂ] P.gr :=
  (LinearMap.exists_extend (p := P.F i) (P.lead i).map).choose

lemma extendLead_on (i x hx) :
    extendLead P i x = P.leadingTerm i x hx :=
  DFunLike.congr_fun
    (LinearMap.exists_extend (p := P.F i) (P.lead i).map).choose_spec ⟨x, hx⟩

lemma extendLead_lt {m i} (h : m < i) {x} (hx : x ∈ P.F m) :
    extendLead P i x = 0 := by
  rw [extendLead_on P i x (P.F_mono h.le hx)]
  exact (P.leadingTerm_zero _).mpr (P.below_of_lt h hx)

section
variable (n : ℕ) (f : X →ₗ[ℂ] Z)
  (h : ∀ x, x ∈ (P.below n).σ → f x = 0)

def atOrder : P.gr →ₗ[ℂ] Z :=
  ((P.lower n).σ.liftQ (f.comp (P.stage n).inclusion.map)
    (fun x hx => h x.val hx)).comp (Sigma.π P.layer n).map

lemma atOrder_leadingTerm (m x hx) :
    atOrder P n f h (P.leadingTerm m x hx) = if m = n then f x else 0 := by
  let g : P.layer n →ₗ[ℂ] Z :=
    (P.lower n).σ.liftQ (f.comp (P.stage n).inclusion.map)
      (fun x hx => h x.val hx)
  change g ((Sigma.ι P.layer m ≫ Sigma.π P.layer n) ((P.lower m).projection ⟨x, hx⟩)) = _
  split
  next e =>
    subst m
    rw [Sigma.ι_π, dite_eq_left rfl]
    rfl
  next e =>
    rw [Sigma.ι_π_of_ne _ e]
    exact map_zero g

end

attribute [local irreducible] WeightFiltration.gr WeightFiltration.leadingTerm
  WeightFiltration.grMul

def tensorLead (i j : ℕ) :
    tensor X Y →ₗ[ℂ] tensor P.gr Q.gr :=
  TensorProduct.map (extendLead P i) (extendLead Q j)

lemma tensorLead_pair (i j x y) :
    tensorLead P Q i j ((product X Y).e x y) =
      (product P.gr Q.gr).e (extendLead P i x) (extendLead Q j y) :=
  rfl

lemma tensorLead_kills (i j : ℕ) {a b} (h : a < i ∨ b < j)
    {x y} (hx : x ∈ P.F a) (hy : y ∈ Q.F b) :
    tensorLead P Q i j ((product X Y).e x y) = 0 := by
  rw [tensorLead_pair]
  rcases h with h|h
  · rw [extendLead_lt _ h hx, map_zero, LinearMap.zero_apply]
  · rw [extendLead_lt _ h hy, map_zero]

lemma tensorLead_vanish (i j z) (hz : z ∈ ((P.convolution Q).below (i+j)).σ) :
    tensorLead P Q i j z = 0 := by
  cases e : i+j with
  | zero =>
    rw [e] at hz
    rw [show z = 0 from hz, map_zero]
  | succ n =>
    rw [e] at hz
    revert z
    refine P.tensorStage_ind Q n (map_zero _)
      (fun _ _ a b => by rw [map_add, a, b, zero_add]) ?_
    intro a b h x y hx hy
    exact tensorLead_kills P Q i j (by omega : a < i ∨ b < j) hx hy

def gradedProj (p : ℕ × ℕ) :
    (P.convolution Q).gr →ₗ[ℂ] tensor P.gr Q.gr :=
  atOrder (P.convolution Q) (p.1+p.2) (tensorLead P Q p.1 p.2) (tensorLead_vanish P Q _ _)

lemma gradedProj_mul (p : ℕ × ℕ) (m n x y hx hy) :
    gradedProj P Q p (P.grMul Q ((product _ _).e (P.leadingTerm m x hx) (Q.leadingTerm n y hy))) =
      if p = (m, n) then (product _ _).e (P.leadingTerm m x hx) (Q.leadingTerm n y hy) else 0 := by
  rw [P.grMul_leadingTerm, gradedProj, atOrder_leadingTerm]
  by_cases h : p = (m, n)
  · subst p
    rw [ite_eq_left rfl, ite_eq_left rfl, tensorLead_pair, extendLead_on _ m x hx,
        extendLead_on _ n y hy]
  rw [ite_eq_right h]
  split
  · exact tensorLead_kills P Q _ _ (by
      have ne : ¬ (p.1 = m ∧ p.2 = n) := fun hp => h (Prod.ext hp.1 hp.2)
      omega : m < p.1 ∨ n < p.2) hx hy
  · rfl

lemma reconstruction (z : tensor P.gr Q.gr) :
    ∃ s : Finset (ℕ × ℕ), ∀ t : Finset (ℕ × ℕ), s ⊆ t →
      ∑ p ∈ t, gradedProj P Q p (P.grMul Q z) = z := by
  induction z using P.tensor_gr_induction Q with
  | zero => exact ⟨∅, fun _ _ => by simp⟩
  | add a b h k =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨t, ht⟩ := k
    refine ⟨s ∪ t, fun u e => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hs u (Finset.subset_union_left.trans e), ht u (Finset.subset_union_right.trans e)]
  | pair m n _ _ x y hx hy _ _ =>
    refine ⟨{(m, n)}, fun t e => ?_⟩
    simp only [gradedProj_mul]
    simp [Finset.singleton_subset_iff.mp e]

lemma inj : Function.Injective (P.grMul Q) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨s, hs⟩ := reconstruction P Q x
  rw [← hs s le_rfl, hx]
  simp

end ChangeBounds.GradedTensorProjection

instance (P : WeightFiltration X) (Q : WeightFiltration Y) : IsIso (P.grMul Q) :=
  (Chains.iso_iff _).mpr ⟨ChangeBounds.GradedTensorProjection.inj P Q, P.grMul_surj Q⟩

end

end OAI.CategoryTheory.FilteredDG
