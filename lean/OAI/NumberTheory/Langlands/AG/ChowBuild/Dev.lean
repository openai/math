module

public import OAI.NumberTheory.Langlands.AG.GPush
public import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Closed carriers on G
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

/-- Ordinary closed-immersion carrier. -/
structure Holds (i : Y ⟶ X) (s : Set X.Pt) : Prop where
  immersion : ClosedImm i
  range : Set.range (ptMap i) = s
  proper : Proper i

/-- Dévissage for classes with the indicated support. -/
def dev (i : Y ⟶ X) (s : Set X.Pt) : G s →ₗ[ℚ] G.all Y :=
  Classical.epsilon fun d => ∀ x, G.push i _ _ (d x) = x

namespace Holds

open Langlands

variable {i : Y ⟶ X} {s : Set X.Pt}

lemma closed (h : Holds i s) : IsClosed s := h.range ▸ h.immersion.pt.isClosed_range
lemma mem (h : Holds i s) (x : Y.Pt) : ptMap i x ∈ s := h.range ▸ ⟨x,rfl⟩
lemma maps (h : Holds i s) : Set.MapsTo (ptMap i) Set.univ s := fun _ _ => h.mem _

lemma base (h : Holds i s) {v : U ⟶ Y} {g : U ⟶ T} {u : T ⟶ X}
    (sq : IsPullback v g i u) : Holds g (ptMap u ⁻¹' s) :=
  ⟨h.immersion.base sq, by rw [sq.flip.range_ptMap,h.range], h.proper.base sq⟩

lemma id (X : Space k) : Holds (𝟙 X) Set.univ :=
  ⟨.of_isIso _, Set.eq_univ_of_forall fun x => ⟨x,ptMap_id x⟩, .of_isIso _⟩

lemma comp (h : Holds i s) {j : Z ⟶ Y} {t : Set X.Pt}
    (hj : Holds j (ptMap i ⁻¹' t)) : Holds (j ≫ i) (s ∩ t) :=
  ⟨hj.immersion.comp h.immersion, by
    have e : ptMap (j ≫ i) = ptMap i ∘ ptMap j := funext fun x => ptMap_comp _ _ _
    rw [e, Set.range_comp, hj.range, Set.image_preimage_eq_inter_range, h.range, Set.inter_comm],
    hj.proper.comp h.proper⟩

variable [FTSep X] [FTSep Y] [GPushAPI k]

lemma bijective (h : Holds i s) : Function.Bijective (G.push i Set.univ s) :=
  G.closed_devissage h.immersion (by rw [Set.image_univ, h.range])

lemma push_dev (h : Holds i s) (x : G s) : G.push i _ _ (dev i s x) = x :=
  let e := LinearEquiv.ofBijective _ h.bijective
  Classical.epsilon_spec (p := fun d : G s →ₗ[ℚ] G.all Y => ∀ x, G.push i _ _ (d x) = x)
    ⟨e.symm.toLinearMap,e.apply_symm_apply⟩ x

lemma dev_push (h : Holds i s) (x : G.all Y) : dev i s (G.push i _ _ x) = x :=
  h.bijective.1 (h.push_dev _)

lemma dev_bijective (h : Holds i s) : Function.Bijective (dev i s) :=
  ⟨Function.LeftInverse.injective h.push_dev, Function.LeftInverse.surjective h.dev_push⟩

variable [FTSep T] [FTSep U] {v : U ⟶ Y} {g : U ⟶ T} {u : T ⟶ X} {t : Set T.Pt}

lemma dev_push_eq (h : Holds i s) (hg : Holds g t)
    (hu : Proper u) (hv : Proper v) (e : v ≫ i = g ≫ u)
    (mt : Set.MapsTo (ptMap u) t s) (x : G t) :
    dev i s (G.push u _ _ x) = G.push v _ _ (dev g t x) := by
  apply h.bijective.1
  rw [h.push_dev, ← G.push_comp hv h.proper (Set.mapsTo_univ ..) h.maps,
    e, G.push_comp hg.proper hu hg.maps mt, hg.push_dev]

lemma dev_pull_eq (h : Holds i s) (hg : Holds g t) (sq : IsPullback v g i u)
    (hu : Flat u) (ht : ptMap u ⁻¹' s ⊆ t) (x : G s) :
    dev g t (G.pull u _ _ x) = G.pull v _ _ (dev i s x) := by
  apply hg.bijective.1
  rw [hg.push_dev, ← G.pull_push sq h.proper hu h.maps ht (Set.subset_univ _) hg.maps, h.push_dev]

end Holds
end ChowBuild
end OAI.NumberTheory.Langlands.AG
