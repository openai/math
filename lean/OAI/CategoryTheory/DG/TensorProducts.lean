import OAI.CategoryTheory.DG.PureGenerators
import OAI.Geometry.Skein.FamiliesOfLabels
import OAI.Geometry.Skein.VacuumPlacement.Tensor

/-!
Finite indexed tensor products factor one input at a time. Binary maps on the factors induce maps
on the product.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.CategoryTheory.DG.MarkedDG

variable {I : Type}

def CategoryTheory.DG.TensorProducts.middleSwapIso (A B C D : MarkedDG) :
    (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D) :=
  asIso ((α_ _ _ _).hom ≫
    (A ◁ ((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ _ ≫ (α_ _ _ _).hom)) ≫
    (α_ _ _ _).inv)

universe u

lemma CategoryTheory.DG.TensorProducts.middleSwapIso_apply {A B C D : MarkedDG}
    (F : LaxLabels.{u} MarkedDG)
    (x : F.obj A) (y : F.obj B) (z : F.obj C) (w : F.obj D) :
    F.map (TensorProducts.middleSwapIso A B C D).hom (F.pair (F.pair x y) (F.pair z w)) =
      F.pair (F.pair x z) (F.pair y w) := by
  simp only [TensorProducts.middleSwapIso, asIso_hom, LaxLabels.map_comp, LaxLabels.assoc,
      LaxLabels.assoc_inv,
    LaxLabels.map_whiskerLeft, LaxLabels.map_whiskerRight, LaxLabels.flip]

namespace CategoryTheory.DG.TensorProducts

variable {X Y Z : I → MarkedDG} {s : Set I}

abbrev block (B : IndexedTensor X) (s : Set I) := B.diagram.obj s

def factorSlot (B : IndexedTensor X) {i} (h : i ∈ s) :
    block B s ≅ X i ⊗ block B (s \ {i}) :=
  asIso ((B.assemble (DisjointUnion.singleton h)).inv ≫ ((B.singletonIso i).hom ▷ _))

variable (B : IndexedTensor X) (C : IndexedTensor Y) (D : IndexedTensor Z)
variable (m : ∀ i, X i ⊗ Y i ⟶ Z i)

inductive Tensorwise :
    {s : Set I} → (block B s ⊗ block C s ⟶ block D s) → Prop
  | nil : Tensorwise ((B.diagram.unit.hom ⊗ₘ C.diagram.unit.hom) ≫
      (λ_ _).hom ≫ D.diagram.unit.inv)
  | step {s : Set I} {i} (h : i ∈ s) {f}
      (k : Tensorwise (s := s \ {i}) f) :
      Tensorwise (((factorSlot B h).hom ⊗ₘ (factorSlot C h).hom) ≫ (middleSwapIso _ _ _ _).hom ≫
        (m i ⊗ₘ f) ≫ (factorSlot D h).inv)

variable [Finite I]

lemma exists_tensorwise (s : Set I) : ∃ f, Tensorwise B C D m (s := s) f := by
  induction s using (wellFounded_lt (α:=Set I)).induction with | h s ih =>
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨i,h⟩
  · exact ⟨_, .nil⟩
  obtain ⟨f, k⟩ := ih _ (Set.sdiff_singleton_ssubset.mpr h)
  exact ⟨_, .step h k⟩

abbrev evalFamily (s : Set I) (F : LaxLabels.{u} MarkedDG)
    (x : ∀ i, F.obj (X i)) : F.obj (block B s) :=
  (B.input x).get s

lemma factorSlot_evalFamily {i} (h : i ∈ s) (F : LaxLabels.{u} MarkedDG) (x : ∀ i, F.obj (X i)) :
    F.map (factorSlot B h).hom (evalFamily B s F x) =
      F.pair (x i) (evalFamily B (s \ {i}) F x) := by
  rw [factorSlot, asIso_hom, IndexedTensor.assemble_inv, F.map_comp]
  unfold evalFamily
  rw [(B.input x).decompose, F.map_whiskerRight, B.get_singleton, F.map_inv_hom, B.input_var]

lemma unit_evalFamily (F : LaxLabels.{u} MarkedDG) (x : ∀ i, F.obj (X i)) :
    F.map B.diagram.unit.hom (evalFamily B ∅ F x) = F.unit :=
  (B.input x).unit

variable {B C D m}

lemma Tensorwise.evalFamily {f} (t : Tensorwise B C D m (s := s) f)
    (F : LaxLabels.{u} MarkedDG) (x : ∀ i, F.obj (X i)) (y : ∀ i, F.obj (Y i)) :
    F.map f (F.pair (evalFamily B s F x) (evalFamily C s F y)) =
      evalFamily D s F (fun i => F.map (m i) (F.pair (x i) (y i))) := by
  induction t with
  | nil =>
    rw [F.map_comp, F.map_tensor, unit_evalFamily, unit_evalFamily, F.map_comp, F.left]
    apply F.map_injective D.diagram.unit.hom
    rw [F.map_inv_hom, unit_evalFamily]
  | step h _ ih =>
    rw [F.map_comp, F.map_tensor, factorSlot_evalFamily, factorSlot_evalFamily, F.map_comp,
        middleSwapIso_apply, F.map_comp,
      F.map_tensor, ih]
    apply F.map_injective (factorSlot D h).hom
    rw [F.map_inv_hom, factorSlot_evalFamily]

omit [Finite I] in
lemma Tensorwise.special {f} {P : MapClass} (t : Tensorwise B C D m (s := s) f)
    (p : ∀ i, P.Special (m i)) :
    P.Special f := by
  induction t with
  | nil =>
    have a := P.post P.unit (dk_of_iso D.diagram.unit.inv)
    rw [id_comp] at a
    exact P.pre (dk_of_iso _) (P.pre (dk_of_iso _) a)
  | step _ _ ih =>
    exact P.pre (dk_of_iso _) (P.pre (dk_of_iso _) (P.post (P.tensor (p _) ih) (dk_of_iso _)))

lemma block_pureGenerators (B : IndexedTensor X) (q : ∀ i, HasPureGenerators (X i)) (s : Set I) :
    HasPureGenerators (block B s) := by
  induction s using (wellFounded_lt (α:=Set I)).induction with | h s ih =>
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨i,h⟩
  · exact (dk_of_iso B.diagram.unit.hom).hasPureGenerators.mp hasPureGenerators_unit
  exact (dk_of_iso (factorSlot B h).hom).hasPureGenerators.mp
    ((q i).tensor (ih _ (Set.sdiff_singleton_ssubset.mpr h)))

abbrev label (B : IndexedTensor X) (s : Set I)
    (x : ∀ i, (X i).Obj) : (block B s).Obj := evalFamily B s objectLabels x

lemma factorSlot_label (B : IndexedTensor X) {i} (h : i ∈ s) (x : ∀ i, (X i).Obj) :
    (factorSlot B h).hom.obj (label B s x) = (x i, label B (s \ {i}) x) :=
  factorSlot_evalFamily B h objectLabels x

lemma positiveSimple_label (B : IndexedTensor X) (s : Set I) {x : ∀ i, (X i).Obj}
    (b : ∀ i, PositiveSimple _ (x i)) : PositiveSimple _ (label B s x) := by
  induction s using (wellFounded_lt (α:=Set I)).induction with | h s ih =>
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨i,h⟩
  · exact ((qff_of_iso B.diagram.unit.hom).positiveSimple _).mp (positiveSimple_unit _)
  rw [← (qff_of_iso (factorSlot B h).hom).positiveSimple, factorSlot_label]
  exact (b i).tensor (ih _ (Set.sdiff_singleton_ssubset.mpr h))

lemma equivalentObject_label (B : IndexedTensor X) (s : Set I) {x y : ∀ i, (X i).Obj}
    (a : ∀ i, IsoObj (x i) (y i)) : IsoObj (label B s x) (label B s y) := by
  induction s using (wellFounded_lt (α:=Set I)).induction with | h s ih =>
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨i,h⟩
  · exact ((qff_of_iso B.diagram.unit.hom).isoObj ..).mp (.refl _)
  rw [← (qff_of_iso (factorSlot B h).hom).isoObj, factorSlot_label, factorSlot_label]
  exact (a i).pair (ih _ (Set.sdiff_singleton_ssubset.mpr h))

lemma label_surjective (B : IndexedTensor X) (s : Set I) (n : ∀ i, Nonempty (X i).Obj) :
    Function.Surjective (label B s) := by
  intro j
  obtain ⟨a, rfl⟩ := B.diagram.get_surjective B.strong ⟨B.input (fun i => (n i).some)⟩ s j
  exact ⟨_, congrArg (fun b => b.get s) (B.input_eta a)⟩

lemma pair_ext {J : Type} [Finite J] {Y : J → MarkedDG} {t : Set J}
    {C : IndexedTensor Y} {A : MarkedDG} {f g : block B s ⊗ block C t ⟶ A}
    (e : ∀ (F : LaxLabels.{1} MarkedDG) x y,
      F.map f (F.pair (evalFamily B s F x) (evalFamily C t F y)) =
      F.map g (F.pair (evalFamily B s F x) (evalFamily C t F y))) :
    f = g := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let U := IndexedTensor.choose (Sum.elim X Y)
  let q := B.pack (fun i => U.var (.inl i))
    (fun _ _ h => U.var_decompose (fun d => h (Sum.inl.inj d))) s
  let r := C.pack (fun i => U.var (.inr i))
    (fun _ _ h => U.var_decompose (fun d => h (Sum.inr.inj d))) t
  have d : Disjoint q.support r.support := by
    simp only [q, r, IndexedTensor.pack_support, IndexedTensor.var_support]
    simp
  have i : IsIso (q.pair r d).map :=
    Geometry.Skein.VacuumPlacement.monoidalPropertyIso.pair
      (Geometry.Skein.VacuumPlacement.monoidalPropertyIso.pack U.strong B _ _
        (fun _ => inferInstanceAs (IsIso (U.singletonIso _).hom)) _)
      (Geometry.Skein.VacuumPlacement.monoidalPropertyIso.pack U.strong C _ _
        (fun _ => inferInstanceAs (IsIso (U.singletonIso _).hom)) _)
      d U.strong
  rw [← cancel_epi (q.pair r d).map]
  apply SubsetDiagram.ext_eval
  intro F a
  rw [F.map_comp, F.map_comp]
  change F.map f ((q.pair r d).eval a) = F.map g ((q.pair r d).eval a)
  simp only [SupportedMap.pair_eval, q, r, IndexedTensor.pack_eval]
  exact e F _ _

end CategoryTheory.DG.TensorProducts

end

end OAI
