module

public import OAI.NumberTheory.Langlands.AG.Rep
public import OAI.NumberTheory.Langlands.AG.BEquiv.EquivComp
public import OAI.NumberTheory.Langlands.AG.Pullback

/-!
# Carrying a closed subset
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space locus

lemma locus.sub_pb {k : Type} [CommRing k] {X : Space k} (s t : Set X.Pt) :
    IsPullback
      (sub (show s ∩ t ⊆ s from Set.inter_subset_left))
      (sub (show s ∩ t ⊆ t from Set.inter_subset_right))
      (incl s) (incl t) := by
  refine IsPullback.mk' rfl ?_ ?_
  · intro _ _ _ h _
    apply (cancel_mono (incl (s ∩ t))).mp
    exact ((Category.assoc ..).symm.trans (congrArg (· ≫ incl s) h)).trans (Category.assoc ..)
  · intro _ a b e
    have m (x) : ptMap (a ≫ incl s) x ∈ s ∩ t := by
      constructor
      · rw [ptMap_comp]; exact mem _
      · rw [e,ptMap_comp]; exact mem _
    exact ⟨lift _ m,(cancel_mono (incl s)).mp rfl,(cancel_mono (incl t)).mp e⟩

variable {k : Type} [Field k] [ChowBM k] {X Y Z W : Space k}

/-- A model of a closed subset: the comparison to it is an equivalence
for bivariant purposes. -/
structure Carries (f : X ⟶ Y) (s : Set Y.Pt) : Prop where
  closed : IsClosed s
  mem : ∀ x, ptMap f x ∈ s
  equiv : BEquiv (locus.lift f mem)

namespace Carries

variable {f : X ⟶ Y} {s t : Set Y.Pt}

/-- Comparison. -/
def map (h : Carries f s) : X ⟶ locus s :=
  locus.lift f h.mem

lemma map_incl (h : Carries f s) : h.map ≫ incl s = f := rfl

lemma bequiv (h : Carries f s) : BEquiv h.map := h.equiv

lemma mk' (hs : IsClosed s) {a : X ⟶ locus s} (ha : BEquiv a)
    (e : a ≫ incl s = f) : Carries f s := by
  subst f
  have m (x) : ptMap (a ≫ incl s) x ∈ s := by rw [ptMap_comp]; exact locus.mem _
  have l : locus.lift _ m = a := (cancel_mono (incl s)).mp rfl
  exact ⟨hs,m,l.symm ▸ ha⟩

variable [BMLaws (Space k)]

lemma of_closed (hs : IsClosed s) : Carries (incl s) s :=
  mk' hs (.iso _) (Category.id_comp _)

lemma id (X : Space k) : Carries (𝟙 X) Set.univ :=
  mk' isClosed_univ (.iso _) (IsIso.inv_hom_id _)

lemma of_equiv (h : Carries f s) {g : Z ⟶ X} (hg : BEquiv g) : Carries (g ≫ f) s :=
  mk' h.closed (hg.comp h.bequiv) (Category.assoc ..)

lemma base (h : Carries f s) {a : Z ⟶ Y} {b : W ⟶ X} {f' : W ⟶ Z}
    (p : IsPullback b f' f a) :
    Carries f' (ptMap a ⁻¹' s) := by
  obtain ⟨c,l,e⟩ := split_pb (show IsPullback b f' (h.map ≫ incl s) a from p)
    (locus.pb a s).flip
  exact mk' (h.closed.preimage (continuous_ptMap a)) (h.bequiv.base l) e

lemma comp (h : Carries f s) (ht : IsClosed t) {g : Z ⟶ X}
    (hg : Carries g (ptMap f ⁻¹' t)) : Carries (g ≫ f) (s ∩ t) := by
  obtain ⟨c,l,e⟩ := split_pb
    (show IsPullback _ _ (h.map ≫ incl s) _ from locus.pb f t)
    (locus.sub_pb s t)
  refine mk' (h.closed.inter ht) (hg.bequiv.comp (h.bequiv.base l)) ?_
  change (hg.map ≫ c) ≫ locus.sub Set.inter_subset_right ≫ incl t = _
  rw [Category.assoc, ← Category.assoc c, e, ← (locus.pb f t).w,
    ← Category.assoc, hg.map_incl]

variable [CycleAPI k]

lemma proper (h : Carries f s) : BProper f :=
  h.bequiv.proper.comp (locus.proper h.closed)

lemma rep (h : Carries f s) : BRep f := h.proper.rep

end Carries
end OAI.NumberTheory.Langlands.AG
