import OAI.CategoryTheory.DG.BoundaryFillers
import OAI.CategoryTheory.DG.NerveCocone
import OAI.CategoryTheory.DG.SimplicialHomotopy.FilteredColimits

/-!
Finite deformations into a full subcategory give a criterion for its inclusion
to induce a weak equivalence of nerves.
-/

namespace OAI

noncomputable section

open _root_.CategoryTheory Functor Category Limits Opposite

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.NerveInclusion

open SimplicialHomotopy

variable {A I J : Type} [SmallCategory A] [SmallCategory I] [SmallCategory J]

variable (i : A ⥤ I) (Q : ObjectProperty J)

abbrev LandsIn (u : I ⥤ J) := ∀ a, Q (u.obj (i.obj a))

def square (u : I ⥤ J) (hu : LandsIn i Q u) :
    Arrow.mk (nerveMap i) ⟶ Arrow.mk (nerveMap Q.ι) :=
  Arrow.homMk (nerveMap (Q.lift (i ⋙ u) hu)) (nerveMap u) rfl

theorem square_testedLift (u : I ⥤ J) (h : ∀ a, Q (u.obj a)) :
    TestedLift (square i Q u (fun _ => h _)) :=
  Lifts.testedLift ⟨nerveMap (Q.lift u h), rfl, rfl⟩

private def graph {u v : I ⥤ J} (t : u ⟶ v) : I ⥤ Comma u (𝟭 J) where
  obj x := ⟨x, v.obj x, t.app x⟩
  map f := ⟨f, v.map f, t.naturality f⟩
  map_id _ := CommaMorphism.ext rfl (v.map_id _)
  map_comp _ _ := CommaMorphism.ext rfl (v.map_comp _ _)

private theorem weakEq_graph {u v : I ⥤ J} (t : u ⟶ v) : WeakEq (nerveMap (graph t)) := by
  have h : WeakEq (nerveMap (Comma.fst u (𝟭 J))) := by
    refine weakEq_nerveMap_zigzag _ (graph (𝟙 u)) (.of_hom ?_) (.refl _)
    exact {
      app := fun x => ⟨𝟙 _, x.hom, by
        change u.map (𝟙 _) ≫ _ = 𝟙 _ ≫ _
        rw [u.map_id]; rfl⟩
      naturality := fun x y a => CommaMorphism.ext
        ((comp_id a.left).trans (id_comp _).symm)
        a.w
    }
  apply h.left.mp
  exact WeakEq.id _

private def compare {u : I ⥤ J} (hu : LandsIn i Q u) :
    Comma (Q.lift (i ⋙ u) hu) (𝟭 _) ⥤ Comma u (𝟭 J) where
  obj x := ⟨i.obj x.left, x.right.obj, Q.ι.map x.hom⟩
  map f := ⟨i.map f.left, Q.ι.map f.right, congrArg Q.ι.map f.w⟩
  map_id _ := CommaMorphism.ext (i.map_id _) rfl
  map_comp _ _ := CommaMorphism.ext (i.map_comp _ _) rfl

private def cylinder {u : I ⥤ J} (hu : LandsIn i Q u) :=
  square (compare i Q hu) Q (Comma.snd u (𝟭 J)) (fun x => x.right.property)

private theorem cylinder_iff {u v : I ⥤ J} (t : u ⟶ v)
    (hu : LandsIn i Q u) (hv : LandsIn i Q v) :
    TestedLift (cylinder i Q hu) ↔ TestedLift (square i Q v hv) := by
  let s : Q.lift (i ⋙ u) hu ⟶ Q.lift (i ⋙ v) hv := {
    app := fun x => ⟨t.app (i.obj x)⟩
    naturality := fun _ _ f => Q.ι.map_injective (t.naturality (i.map f))
  }
  let e : Arrow.mk (nerveMap i) ⟶ Arrow.mk (nerveMap (compare i Q hu)) :=
    Arrow.homMk (nerveMap (graph s)) (nerveMap (graph t)) rfl
  exact testedLift_iff_pre e (weakEq_graph s) (weakEq_graph t) (cylinder i Q hu)

theorem square_testedLift_iff {u v : I ⥤ J} (t : u ⟶ v)
    (hu : LandsIn i Q u) (hv : LandsIn i Q v) :
    TestedLift (square i Q u hu) ↔ TestedLift (square i Q v hv) :=
  (cylinder_iff i Q (𝟙 u) hu hu).symm.trans (cylinder_iff i Q t hu hv)

open FiniteParts

private def sub (s : Finset J) : ObjectProperty Q.FullSubcategory :=
  fun x => x.obj ∈ s

private def subPieces : Finset J ⥤ SmallSSet where
  obj s := nerve (sub Q s).FullSubcategory
  map {s t} f := nerveMap (ObjectProperty.ιOfLE
    (show sub Q s ≤ sub Q t from fun _ h => (leOfHom f) h))
  map_id _ := rfl
  map_comp _ _ := rfl

private def subTotal : Cocone (subPieces Q) where
  pt := nerve Q.FullSubcategory
  ι :=
    { app := fun s => nerveMap (sub Q s).ι
      naturality := fun _ _ _ => (comp_id _).symm }

private theorem inj (p : ObjectProperty I) {F G : J ⥤ p.FullSubcategory}
    (h : F ⋙ p.ι = G ⋙ p.ι) : F = G := by
  change p.lift (F ⋙ p.ι) (fun x => (F.obj x).property) =
    p.lift (G ⋙ p.ι) (fun x => (G.obj x).property)
  congr 1

private def subColimit : IsColimit (subTotal Q) := by

  classical
  apply evaluationJointlyReflectsColimits
  intro θ
  apply Types.FilteredColimit.isColimitOf
  · intro x
    change Fin (θ.unop.len + 1) ⥤ Q.FullSubcategory at x
    let s := Finset.univ.image (x ⋙ Q.ι).obj
    exact ⟨s, (sub Q s).lift x
      (fun _ => Finset.mem_image_of_mem (x ⋙ Q.ι).obj (Finset.mem_univ _)), rfl⟩
  · intro s t x y h
    refine ⟨s ∪ t, homOfLE Finset.subset_union_left, homOfLE Finset.subset_union_right,
      NerveInclusion.inj (sub Q (s ∪ t)) ?_⟩
    exact h

private def step (s : Finset J) : (sub Q s).FullSubcategory ⥤ (pred s).FullSubcategory :=
  (pred s).lift ((sub Q s).ι ⋙ Q.ι) (fun x => x.property)

private def stages : subPieces Q ⟶ pieces J where
  app s := nerveMap (step Q s)
  naturality _ _ _ := rfl

/-- A lifting criterion on finite restrictions suffices for weak equivalence. -/
theorem weakEq_of_testedLift (h :
    ∀ {A I : Type} [SmallCategory A] [SmallCategory I] [Finite I] (i : A ⥤ I)
      (u : I ⥤ J) (hu : LandsIn i Q u), TestedLift (square i Q u hu)) :
    WeakEq (nerveMap Q.ι) :=
  weakEq_testedLift_filtered (subColimit Q) (isColimit J)
    (stages Q) _ (fun _ => rfl)
    (fun s => h (step Q s) (pred s).ι (fun a => a.obj.property))

/-- Finite deformation criterion for a full subcategory. -/
theorem weakEq_of_deform
    (h : ∀ (I : Type) [SmallCategory I] [Finite I] (u : I ⥤ J),
      ∃ m v : I ⥤ J, Nonempty (m ⟶ u) ∧ Nonempty (m ⟶ v) ∧
      (∀ x, Q (u.obj x) → Q (m.obj x)) ∧ (∀ x, Q (v.obj x))) :
    WeakEq (nerveMap Q.ι) := by
  apply weakEq_of_testedLift
  intro A I _ _ _ i u hu
  obtain ⟨m, v, ⟨t⟩, ⟨s⟩, hm, hv⟩ := h I u
  rw [← square_testedLift_iff i Q t (fun a => hm _ (hu a)),
    square_testedLift_iff i Q s (hv := fun _ => hv _)]
  exact square_testedLift i Q _ hv

end CategoryTheory.DG.NerveInclusion

end

end OAI
