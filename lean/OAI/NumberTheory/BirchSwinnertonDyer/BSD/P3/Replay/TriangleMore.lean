module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Triangle
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex.PiHomology

/-!
# Triangle: wire commutation, concrete palette, short exactness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

attribute [local instance] Abelian.hasFiniteBiproducts
open CochainComplex.mappingFiber
open scoped ZeroObject

namespace Palette
set_option backward.isDefEq.respectTransparency false
variable {D E : Type*} [Category* D] [Abelian D] [Category* E] [Abelian E]
  {V : Type} (P : Palette V D) (Q : Palette V E)

abbrev star (W : D ⥤ E) [W.Additive] := W.mapHomologicalComplex (.up ℤ)

variable (W : D ⥤ E) [W.Additive] {X Y : ChDiagram (Leg V) D}

def wireProd (X : ChDiagram (Leg V) D) :
    (star W).obj (P.prod X) ⟶ Q.prod (X ⋙ star W) :=
  Q.lift _ fun v ↦ (star W).map (P.out X v)

@[reassoc] lemma wireProd_out (v : V) :
    P.wireProd Q W X ≫ Q.out _ v = (star W).map (P.out X v) :=
  Q.lift_out ..

lemma loc_wireProd (X : ChDiagram (Leg V) D) :
    (star W).map (P.loc X) ≫ P.wireProd Q W X = Q.loc (X ⋙ star W) :=
  Q.ext (fun v ↦ by
    rw [Category.assoc, wireProd_out, ← Functor.map_comp, loc_out, loc_out]; rfl)

lemma wireProd_nat (f : X ⟶ Y) :
    (star W).map (P.onto f) ≫ P.wireProd Q W Y =
    P.wireProd Q W X ≫ Q.onto (Functor.whiskerRight f (star W)) :=
  Q.ext (fun v ↦ by
    rw [Category.assoc, wireProd_out, ← Functor.map_comp, onto_out, Functor.map_comp,
      Category.assoc, onto_out, wireProd_out_assoc]
    rfl)


instance [Finite V] (X : ChDiagram (Leg V) D) :
    IsIso (P.wireProd Q W X) :=
  iso_fans (P.mappedFan (star W) X)
    (b := Q.out (X ⋙ star W)) (Q _).isLimit
    _ (fun v ↦ 𝟙 ((star W).obj (locals X v)))
    (fun _ ↦ inferInstance)
    (fun v ↦ by rw [wireProd_out, Category.comp_id])


def switch (X : ChDiagram (Leg V) D) (i : Node V) :
    (star W).obj (P.obj X i) ⟶ Q.obj (X ⋙ star W) i :=
  match i with
  | .lag => mapOver W (0 : 0 ⟶ P.prod X) (0 : 0 ⟶ Q.prod (X ⋙ star W)) 0
      (P.wireProd Q W X) (by simp)
  | .compact => mapOver W (P.loc X) (Q.loc (X ⋙ star W)) (𝟙 _) (P.wireProd Q W X)
      (by rw [Category.id_comp]; exact (P.loc_wireProd Q W X).symm)
  | .allLoc => P.wireProd Q W X
  | .glob => 𝟙 _
  | .one _ => 𝟙 _

instance [Finite V] (X : ChDiagram (Leg V) D) (i : Node V) :
    IsIso (P.switch Q W X i) := by
  have : IsIso (0 : (star W).obj 0 ⟶ 0) :=
    ⟨0,((star W).map_isZero (isZero_zero _)).eq_of_src .., (isZero_zero _).eq_of_src ..⟩
  cases i <;> simp only [switch, obj] <;> infer_instance


lemma switch_line (X : ChDiagram (Leg V) D) {i j : Node V} (s : i ⟶ j) :
    (star W).map ((P.diagram X).map s) ≫ P.switch Q W X j =
    P.switch Q W X i ≫ (Q.diagram (X ⋙ star W)).map s := by
  cases s <;> dsimp only [switch, diagram, obj]
  · unfold ι
    rw [map_mapOver, mapOver_map]
    simp
  · rw [mapOver_π, Category.comp_id]
  · rw [loc_wireProd, Category.id_comp]
  · rw [Category.comp_id, wireProd_out]

lemma switch_nat (f : X ⟶ Y) (i : Node V) :
    (star W).map (P.app f i) ≫ P.switch Q W Y i =
    P.switch Q W X i ≫ Q.app (Functor.whiskerRight f (star W)) i := by
  cases i <;> dsimp only [app, obj, switch, loopMap]
  · rw [map_mapOver, mapOver_map]
    congr 1
    · simp
    · exact wireProd_nat ..
  · rw [map_mapOver, mapOver_map]
    congr 1
    · rw [Category.comp_id, Category.id_comp]; rfl
    · exact wireProd_nat ..
  · rw [Category.comp_id, Category.id_comp]; rfl
  · exact wireProd_nat ..
  · rw [Category.comp_id, Category.id_comp]; rfl


variable [Finite V]

def switchObj (X : ChDiagram (Leg V) D) :
    P.inflate.obj X ⋙ star W ≅ Q.inflate.obj (X ⋙ star W) :=
  NatIso.ofComponents (fun i ↦ asIso (P.switch Q W X i)) (by
    intro i j s
    exact path_nat (P.inflate.obj X ⋙ star W) (Q.inflate.obj (X ⋙ star W)) (P.switch Q W X)
      (fun e ↦ by
        rw [Functor.comp_map, edge, edge]
        exact switch_line ..) s)

def switchWire :
    P.inflate ⋙ post (Tri V) (star W) ≅ post (Leg V) (star W) ⋙ Q.inflate :=
  NatIso.ofComponents (P.switchObj Q W)
    (fun f ↦ NatTrans.ext (funext (P.switch_nat Q W f)))

variable {J : Type*} [Category* J]


section

variable {K A B : Type*} [Category* K] [Category* A] [Category* B]

def postOut (G : J ⥤ K ⥤ A) (F : A ⥤ B) :
    Functor.uncurry.obj G ⋙ F ≅ Functor.uncurry.obj (G ⋙ post K F) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    rw [Functor.comp_map, Functor.uncurry_obj_map, Iso.refl_hom, F.map_comp,
      Category.comp_id, Iso.refl_hom, Category.id_comp]
    rfl)

end

def amplifyWire (A : ChDiagram (J × Leg V) D) :
    (P.amplify J).obj A ⋙ star W ≅ (Q.amplify J).obj (A ⋙ star W) :=
  postOut (Functor.curry.obj A ⋙ P.inflate) (star W) ≪≫
    Functor.uncurry.mapIso (Functor.isoWhiskerLeft (Functor.curry.obj A) (P.switchWire Q W))

/-- Wire realization lifts to the localization triangle. -/
lemma realize {A : ChDiagram (J × Leg V) D} {B : ChDiagram (J × Leg V) E}
    (h : DQRel (A ⋙ star W) B) :
    DQRel ((P.amplify J).obj A ⋙ star W) ((Q.amplify J).obj B) :=
  (DQRel.iso (P.amplifyWire Q W A)).trans (Q.amplify_dq h)

end Palette


open BSD.Common

variable {R V : Type} [CommRing R]

/-- Triangle with the concrete product of complexes. -/
def standard (V R : Type) [CommRing R] : Palette V (ModuleCat.{0} R) :=
  fun f ↦ ⟨piComplex.fan f, piComplex.isLimit f⟩

variable {X Y Z : ChDiagram (Leg V) (ModuleCat.{0} R)}

lemma standard_loc :
    (standard V R).loc X = piComplex.lift (fun v ↦ X.map (.loc v)) :=
  rfl

lemma standard_onto (f : X ⟶ Y) :
    (standard V R).onto f = piComplex.map (fun v ↦ f.app (.place v)) :=
  rfl

private lemma zero_ses {C : Type*} [Category* C] [Abelian C] {x : C} (h : IsZero x) :
    IsSES (𝟙 x) (𝟙 x) := by
  exact IsSES.of_split (𝟙 x) (𝟙 x)
    (h.eq_of_src ..) (h.eq_of_src ..) (h.eq_of_src ..) (h.eq_of_src ..)

lemma standard_ses {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    IsSES ((standard V R).inflate.map f) ((standard V R).inflate.map g) := by
  have u : IsSES ((standard V R).onto f) ((standard V R).onto g) :=
    piComplex.map_isSES _ _ (fun v ↦ h.app (.place v))
  apply IsSES.of_app
  intro i
  cases i
  · exact isSES_map (h := by simp) (h' := by simp) (zero_ses (isZero_zero _)) u
  · exact isSES_map (h := Palette.loc_nat ..) (h' := Palette.loc_nat ..) (h.app .star) u
  · exact h.app _
  · exact u
  · exact h.app _


lemma standard_zero (h : IsZero X) :
    IsZero ((standard V R).inflate.obj X) := by
  have s := (standard_ses (zero_ses h)).zero
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at s
  exact (IsZero.iff_id_eq_zero _).mpr s

variable {J : Type*} [Category* J]
  (A : ChDiagram (J × Leg V) (ModuleCat.{0} R))
  {x y z : J}

lemma standard_amplify_zero (h : ∀ v, IsZero (A.obj (x,v))) (i : Tri V) :
    IsZero ((((standard V R).amplify J).obj A).obj (x,i)) :=
  (Functor.isZero_iff _).mp
    (standard_zero ((Functor.isZero_iff ((Functor.curry.obj A).obj x)).mpr h)) i

lemma Palette.amplify_map {D : Type*} [Category* D] [Abelian D] (P : Palette V D)
    (G : ChDiagram (J × Leg V) D) (f : x ⟶ y) (i : Tri V) :
    ((P.amplify J).obj G).map (Prod.mkHom f (𝟙 i)) =
      (P.inflate.map ((Functor.curry.obj G).map f)).app i := by
  change _ ≫ (P.inflate.obj _).map (𝟙 i) = _
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl


lemma standard_amplify_ses (f : x ⟶ y) (g : y ⟶ z)
    (h : ∀ v, IsSES (A.map (Prod.mkHom f (𝟙 v))) (A.map (Prod.mkHom g (𝟙 v))))
    (i : Tri V) :
    IsSES ((((standard V R).amplify J).obj A).map (Prod.mkHom f (𝟙 i)))
      ((((standard V R).amplify J).obj A).map (Prod.mkHom g (𝟙 i))) := by
  rw [Palette.amplify_map, Palette.amplify_map]
  exact (standard_ses (IsSES.of_app h)).app i

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
