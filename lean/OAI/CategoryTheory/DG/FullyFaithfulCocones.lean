import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.DGCat.TrivialFibration
import OAI.CategoryTheory.DG.ProjectiveCofibrations

/-!
We study Morita cocones whose comparison from the homotopy colimit is fully faithful.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor Limits _root_.OAI.CategoryTheory.DG.DGCat

variable {J : Type} [SmallCategory J] {X Y : J ⥤ DG.DGCat}
  {A B : DG.DGCat}

def FullyFaithfulHocolim.comparison (t : X ⟶ (const J).obj A) :
    colimit ((cofibrantReplacement _).obj X) ⟶ A :=
  colimit.desc _ ⟨A, augment.app X ≫ t⟩

def FullyFaithfulHocolim (t : X ⟶ (const J).obj A) : Prop :=
  QuasiFullyFaithful (FullyFaithfulHocolim.comparison t)

namespace FullyFaithfulHocolim

variable {t : X ⟶ (const J).obj A} {s : Y ⟶ (const J).obj B}

@[reassoc]
lemma leg (t : X ⟶ (const J).obj A) (j : J) :
    colimit.ι _ j ≫ comparison t = (augment.app X).app j ≫ t.app j :=
  colimit.ι_desc _ j

lemma legs (t : X ⟶ (const J).obj A) :
    (colimit.cocone ((cofibrantReplacement _).obj X)).ι ≫ (const J).map (comparison t) =
      augment.app X ≫ t :=
  NatTrans.ext (funext (leg t))

lemma square (f : X ⟶ Y) (g : A ⟶ B)
    (e : ∀ j, t.app j ≫ g = f.app j ≫ s.app j) :
    comparison t ≫ g = colim.map ((cofibrantReplacement _).map f) ≫ comparison s := by
  apply colimit.hom_ext
  intro j
  rw [leg_assoc, e, colimit.ι_map_assoc, leg]
  rw [← assoc, ← assoc]
  exact congrArg (fun p => p.app j ≫ s.app j) (augment.naturality f).symm

variable [CofCategory DG.DGCat]

lemma comparison_morita (h : IsHocolim (ho t)) :
    MoritaEquivalence (comparison t) := by
  have iso : IsIso (ho (comparison t)) :=
    ((cofibrant_replacement X).colimit.post_iff (ho (comparison t))).mp (by
      erw [hoConst_ho, ← ho_comp, legs, ho_comp]
      exact h.pre _)
  exact morita_sat _

lemma of_universal (h : IsHocolim (ho t)) : FullyFaithfulHocolim t :=
  (comparison_morita h).1

private lemma map_morita (f : X ⟶ Y) (w : WeakEq f) :
    MoritaEquivalence (colim.map ((cofibrantReplacement _).map f)) := by
  refine preservesTrivialCof_colim.brown (cofibrant_replacement X) (cofibrant_replacement Y) ?_
  apply (WeakEq.left (weakEq_augment Y)).mp
  rw [augment.naturality]
  exact (weakEq_augment X).comp w

/-- Invariance across changing the diagram by equivalences, even across changing the cocone
point by `QuasiFullyFaithful`. -/
lemma transfer (f : X ⟶ Y) (g : A ⟶ B)
    (e : ∀ j, t.app j ≫ g = f.app j ≫ s.app j)
    (w : WeakEq f) (v : QuasiFullyFaithful g) :
    FullyFaithfulHocolim t ↔ FullyFaithfulHocolim s := by
  constructor
  · intro h
    have p := QuasiFullyFaithful.comp h v
    rw [square f g e] at p
    exact p.right (map_morita f w)
  · intro h
    have p := (map_morita f w).1.comp h
    rw [← square f g e] at p
    exact p.left v

/-- Given a colimiting cocone, a comparison to another strict cocone that is an equivalence on
the diagram entries, the comparison map on the points is `QuasiFullyFaithful` iff the second
cocone is a `FullyFaithfulHocolim`. -/
lemma ff_iff (h : IsHocolim (ho t))
    (f : X ⟶ Y) (g : A ⟶ B)
    (e : ∀ j, t.app j ≫ g = f.app j ≫ s.app j)
    (w : WeakEq f) :
    QuasiFullyFaithful g ↔ FullyFaithfulHocolim s := by
  constructor
  · intro k
    exact (transfer f g e w k).mp (of_universal h)
  · intro k
    have p := (map_morita f w).1.comp k
    rw [← square f g e] at p
    exact p.right (comparison_morita h)

lemma res_iff {I : Type} [SmallCategory I] (u : I ⥤ J)
    (h : PreservesHocolim u X) :
    FullyFaithfulHocolim t ↔ FullyFaithfulHocolim (whiskerLeft u t) := by
  have h' := (PreservesHocolim.iso_iff u (ho (augment.app X))).mpr h
  have v := h'.cocone (cofibrant_replacement X).colimit
  erw [res_ho] at v
  exact ff_iff v (whiskerLeft u (augment.app X)) (comparison t)
    (fun i => leg t (u.obj i)) (fun i => weakEq_augment X _)

end FullyFaithfulHocolim

end

end OAI.CategoryTheory.DG
