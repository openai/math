module

public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Spectrum of weights

Applied to a geometric `X`, the intrinsic set of weights of simple constituents.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)}
  {ι : QpBar p ≃+* ℂ} {s : Set ℤ} {j : ℤ}

/-- The set of weights of simple constituents (for geometric X). -/
def weightSet (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ) : Set ℤ :=
  {j | ∃ Y : FRep (QpBar p) (AbsGal F),
    Y.Simple ∧ Y.IsSubquotient X ∧ Y.HasWeight ι j}

lemma WeightsIn.weightSet_subset (h : X.WeightsIn ι s) : X.weightSet ι ⊆ s := by
  rintro j ⟨Y,hs,sub,w⟩
  exact (h.of_isSubquotient sub).mem w hs.dim_pos

open Filter in
lemma HasWeight.real_eq (h : X.HasWeight ι j) (hd : 0 < X.dim) (w : ℝ) :
    (∀ᶠ v : FinPlace F in cofinite, ∀ z ∈ X.gFrobRoots v,
      ‖ι z‖ = (v.q : ℝ) ^ (w / 2)) ↔ w = j := by
  refine ⟨fun hw => ?_, fun hw => hw.symm ▸ h⟩
  obtain ⟨v,h₁,h₂⟩ := (hw.and h).exists
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (X.gFrobRoots v).card by rwa [gFrobRoots, card_roots])
  have q : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  exact (div_left_inj' (two_ne_zero' ℝ)).mp
    ((Real.strictMono_rpow_of_base_gt_one q).injective ((h₁ z hz).symm.trans (h₂ z hz)))

namespace Geometric

variable [PeriodRings] [GeoWeightPurity]

lemma weightsIn_change (h : X.Geometric) (w : X.WeightsIn ι s) (i : QpBar p ≃+* ℂ) :
    X.WeightsIn i s :=
  (h.weightsIn_iff i s).mpr ((h.weightsIn_iff ι s).mp w)

lemma finite_weightSet (h : X.Geometric) (ι : QpBar p ≃+* ℂ) :
    (X.weightSet ι).Finite := by
  obtain ⟨_,fin,w⟩ := h.finite_weights ι
  exact fin.subset w.weightSet_subset

variable [GeoAPI]

lemma of_weightSet_subset (h : X.Geometric) (w : X.weightSet ι ⊆ s) :
    X.WeightsIn ι s := by
  apply (h.weightsIn_iff ι s).mpr
  intro Y hs sub
  have g := h.of_subquotient sub
  obtain ⟨j,w'⟩ := g.simple_weight hs ι
  exact ⟨j,w ⟨Y,hs,sub,w'⟩,g.arithWeight_eq w' hs.dim_pos⟩

lemma weightSet_independent (h : X.Geometric) (ι i : QpBar p ≃+* ℂ) :
    X.weightSet ι = X.weightSet i :=
  le_antisymm (h.weightsIn_change (h.of_weightSet_subset (Set.Subset.refl _)) _).weightSet_subset
    (h.weightsIn_change (h.of_weightSet_subset (Set.Subset.refl _)) _).weightSet_subset

lemma hasWeight_by_simple (h : X.Geometric)
    (w : ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X → Y.HasWeight ι j) :
    X.HasWeight ι j := by
  apply WeightsIn.hasWeight
  apply h.of_weightSet_subset
  rintro k ⟨Y,hs,sub,hk⟩
  exact hk.unique (w Y hs sub) hs.dim_pos

lemma separate_weights (h : X.Geometric) (g : Y.Geometric)
    (w : ∀ j ∈ X.weightSet ι, ∀ k ∈ Y.weightSet ι, k < j) :
    ∃ a : ℤ, X.WeightsIn ι (Set.Ioi a) ∧ Y.WeightsIn ι (Set.Iic a) := by
  by_cases ne : (Y.weightSet ι).Nonempty
  · obtain ⟨k,mem,max⟩ := Set.exists_max_image _ id (g.finite_weightSet ι) ne
    exact ⟨k,h.of_weightSet_subset (fun j hj => w j hj k mem),
      g.of_weightSet_subset (fun _ hj => max _ hj)⟩
  · obtain ⟨b,hb⟩ := (h.finite_weightSet ι).bddBelow
    exact ⟨b-1,h.of_weightSet_subset (fun j hj => (sub_one_lt b).trans_le (hb hj)),
      g.of_weightSet_subset (fun j hj => False.elim (ne ⟨j,hj⟩))⟩

end Geometric
end OAI.NumberTheory.Langlands.FRep
