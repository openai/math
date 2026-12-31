module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Side
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.FieldRead
import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Album

/-!
Affine rigidity for the bounded case via reconstruction of full
affine categories (Album).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Opposite Functor

set_option backward.isDefEq.respectTransparency.types false in
lemma common {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F : A ⥤ C) (G : B ⥤ C)
    [F.Full] [G.Full] [F.Faithful] [G.Faithful]
    (h : ∀ X, G.essImage (F.obj X))
    (j : ∀ X, F.essImage (G.obj X)) :
    ∃ H : A ⥤ B, H.IsEquivalence ∧ Nonempty (F ≅ H ⋙ G) := by
  let P := G.essImage
  let L := P.lift F h
  let R := P.lift G (fun X => ⟨X,⟨Iso.refl _⟩⟩)
  have : R.IsEquivalence := { essSurj := ⟨fun X => by
    obtain ⟨x,⟨e⟩⟩ := X.property
    exact ⟨x,⟨P.isoMk e⟩⟩⟩ }
  have : L.IsEquivalence := { essSurj := ⟨fun X => by
    obtain ⟨x,⟨e⟩⟩ := X.property
    obtain ⟨y,⟨f⟩⟩ := j x
    exact ⟨y,⟨P.isoMk (f ≪≫ e)⟩⟩⟩ }
  let E := R.asEquivalence
  let d := associator L E.inverse R ≪≫ isoWhiskerLeft _ E.counitIso ≪≫ rightUnitor L
  exact ⟨_,inferInstance,⟨isoWhiskerRight d.symm P.ι ≪≫ associator _ _ _⟩⟩

variable {k l : Type} [Field k] [Field l] {s t : Size}

private lemma unique_size (h : ∀ ι, s.fits ι ↔ t.fits ι) : s = t := by
  have e : s.fits = t.fits := funext fun _ => propext (h _)
  cases s; cases t; congr

section
variable {C : Type 1} [Category.{0} C]

private lemma edge (L : Album s C k) : Nonempty ((yoneda (C := C)) ≅ L.i ⋙ L.nerve) := by
  let c : (yoneda (C := C)) ⟶ L.i ⋙ L.nerve := {
    app X := {
      app _ := ↾(fun f => L.i.map f)
      naturality _ _ g := ConcreteCategory.hom_ext _ _ (fun f =>
        L.i.map_comp g.unop f)
    }
    naturality X Y f := NatTrans.ext (funext (fun _ =>
      ConcreteCategory.hom_ext _ _ (fun g => L.i.map_comp g f)))
  }
  have : IsIso c := (NatTrans.isIso_iff_isIso_app _).mpr (fun X =>
    (NatTrans.isIso_iff_isIso_app _).mpr (fun _ => (isIso_iff_bijective _).mpr
      ⟨L.i.map_injective,L.i.map_surjective⟩))
  exact ⟨asIso c⟩

private lemma liftRig (L : Album s C k) (R : Album s C l) :
    ∃ H : CommAlgCat.{0} k ⥤ CommAlgCat.{0} l, H.IsEquivalence ∧ Nonempty (L.i ⋙ H ≅ R.i) := by
  obtain ⟨H,e,⟨c⟩⟩ := common L.nerve R.nerve
    (fun A => (L.write A).some.represent R) (fun A => (R.write A).some.represent L)
  let iso := associator L.i H R.nerve ≪≫ isoWhiskerLeft _ c.symm ≪≫
    (edge L).some.symm ≪≫ (edge R).some
  exact ⟨H,e,⟨((whiskeringRight ..).obj R.nerve).preimageIso iso⟩⟩

end

abbrev emb : Baff s k ⥤ Aff k := ObjectProperty.ι _

private def album {C : Type 1} [Category.{0} C] (h : s.fits k)
    (F : C ⥤ Baff s k) [F.IsEquivalence] : Album s Cᵒᵖ k where
  i := (F ⋙ emb).leftOp
  fits X := (F.obj X.unop).property
  field := h
  hit A b := by
    let X : Baff s k := ⟨op A,b⟩
    exact ⟨op (F.objPreimage X),⟨(emb.mapIso (F.objObjPreimageIso X)).symm.unop⟩⟩

lemma same_size (hk : s.fits k) (hl : t.fits l)
    (F : Baff s k ⥤ Baff t l) [F.IsEquivalence] : s = t :=
  unique_size (fun _ => ((album hk (𝟭 (Baff s k))).measure _).trans
    ((album hl F).measure _).symm)

theorem rigid [CharZero k] [CharZero l] (hk : s.fits k) (hl : s.fits l)
    (F : Baff s k ⥤ Baff s l) [F.IsEquivalence] :
    ∃ e : Retag k l, Nonempty (retag s e ≅ F) := by
  obtain ⟨H,h,⟨i⟩⟩ := liftRig (album hk (𝟭 _)) (album hl F)
  obtain ⟨e,⟨c⟩⟩ := Ambient.FieldRead.retag H.op
  let a : emb ⋙ H.op ≅ F ⋙ emb :=
    isoWhiskerLeft (opOp _) (NatIso.op i.symm)
  let b : retag s e ⋙ emb ≅ F ⋙ emb := isoWhiskerLeft emb c ≪≫ a
  exact ⟨e,⟨((whiskeringRight ..).obj emb).preimageIso b⟩⟩

/-- Given full presentations with same essential image, compare the
bounded affine categories by field retagging only. (First identify
the sizes.) -/
lemma synchronize {C : Type*} [Category* C] [CharZero k] [CharZero l]
    (hk : s.fits k) (hl : s.fits l)
    (F : Baff s k ⥤ C) (G : Baff s l ⥤ C)
    [F.Full] [G.Full] [F.Faithful] [G.Faithful]
    (h : ∀ X, G.essImage (F.obj X)) (j : ∀ X, F.essImage (G.obj X)) :
    ∃ e : Retag k l, Nonempty (F ≅ retag s e ⋙ G) := by
  obtain ⟨H,_,⟨p⟩⟩ := common F G h j
  obtain ⟨e,⟨q⟩⟩ := rigid hk hl H
  exact ⟨e,⟨p ≪≫ isoWhiskerRight q.symm G⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
