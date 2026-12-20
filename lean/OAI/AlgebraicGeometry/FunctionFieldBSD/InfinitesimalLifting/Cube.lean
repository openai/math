module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Law

/-! # Graphs of binary operations. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open SFT

variable {S T : Scheme.{0}} {u : S ⟶ T} {X : SFT S} {Y : SFT T}

abbrev sq (X : SFT S) := X.prod X
abbrev cube (X : SFT S) := (sq X).prod X

namespace Cb

variable {i : X.X ⟶ Y.X} (h : i ≫ Y.π = X.π ≫ u) (m : sq X ⟶ X)

open CategoryTheory.Limits in
def square : (sq X).X ⟶ (sq Y).X :=
  pullback.mapDesc X.π X.π u ≫ pullback.map _ _ _ _ i i (𝟙 _)
    (by simp [h]) (by simp [h])

@[reassoc] lemma square_fst : square h ≫ (fst _ _).hom = (fst _ _).hom ≫ i := by
  unfold square
  change (_ ≫ _) ≫ Limits.pullback.fst Y.π Y.π = Limits.pullback.fst X.π X.π ≫ i
  unfold Limits.pullback.map Limits.pullback.mapDesc
  erw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc, Category.comp_id]
@[reassoc] lemma square_snd : square h ≫ (snd _ _).hom = (snd _ _).hom ≫ i := by
  unfold square
  change (_ ≫ _) ≫ Limits.pullback.snd Y.π Y.π = Limits.pullback.snd X.π X.π ≫ i
  unfold Limits.pullback.map Limits.pullback.mapDesc
  erw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc, Category.comp_id]

lemma square_over : square h ≫ (sq Y).π = (sq X).π ≫ u := by
  rw [← (fst Y Y).over, square_fst_assoc, h, (fst X X).over_assoc]

lemma square_cart (a : Cart u X Y) : square a.over = (a.prod a).hom :=
  (prod_pb Y Y).hom_ext (by rw [square_fst,a.prod_fst]) (by rw [square_snd,a.prod_snd])

instance [IsClosedImmersion i] [IsSeparated u] : IsClosedImmersion (square h) := by
  let : MorphismProperty.IsStableUnderComposition (@IsClosedImmersion.{0}) :=
    ⟨fun _ _ ha hb => by
      let := ha
      let := hb
      infer_instance⟩
  exact MorphismProperty.comp_mem (@IsClosedImmersion.{0}) (Limits.pullback.mapDesc X.π X.π u) _
    (inferInstanceAs (IsClosedImmersion (Limits.pullback.mapDesc X.π X.π u)))
    (MorphismProperty.pullbackMap (P := @IsClosedImmersion) inferInstance inferInstance h.symm h.symm)

def graph : (sq X).X ⟶ (cube Y).X :=
  (prod_pb (sq Y) Y).lift (square h) (m.hom ≫ i)
    (by rw [square_over, Category.assoc, h, m.over_assoc])

@[reassoc] lemma graph_fst : graph h m ≫ (fst _ _).hom = square h :=
  (prod_pb (sq Y) Y).lift_fst ..
@[reassoc] lemma graph_snd : graph h m ≫ (snd _ _).hom = m.hom ≫ i :=
  (prod_pb (sq Y) Y).lift_snd ..

lemma graph_over : graph h m ≫ (cube Y).π = (sq X).π ≫ u := by
  rw [← (fst (sq Y) Y).over, graph_fst_assoc, square_over]

instance [IsClosedImmersion i] [IsSeparated u] : IsClosedImmersion (graph h m) := by
  have : IsClosedImmersion (graph h m ≫ (fst _ _).hom) := by rw [graph_fst]; infer_instance
  exact IsClosedImmersion.of_comp _ (fst _ _).hom

@[reassoc] lemma graph_cart (a : Cart u X Y) :
    graph a.over m = (pair (𝟙 _) m).hom ≫ ((a.prod a).prod a).hom := by
  apply (prod_pb _ _).hom_ext
  · rw [graph_fst, square_cart]
    simp
  · rw [graph_snd]
    simp

end Cb
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
