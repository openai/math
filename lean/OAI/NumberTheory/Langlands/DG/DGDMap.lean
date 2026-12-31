module

public import OAI.NumberTheory.Langlands.DG.Enh
import OAI.NumberTheory.Langlands.DG.Post
import OAI.NumberTheory.Langlands.DG.Underlying

/-! # Arrows of small dg categories -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {A B C D : DGCat.{0}}

namespace DX

theorem congr_post (G : Enh B C) {F F' : Enh A B} (e : F ≅ F') :
    Nonempty (G.comp F ≅ G.comp F') := ⟨(G.post _).h.mapIso e⟩

end DX

@[instance_reducible]
def DMap.instSetoid (A B : DGCat.{0}) : Setoid (Enh A B) where
  r F G := Nonempty (F ≅ G)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩⟩

/-- Arrow (iso class of enhanced functors). Usually written `A ⟶ B`. -/
def DMap (A B : DGCat.{0}) := Quotient (DMap.instSetoid A B)

namespace DMap

def mk' (F : Enh A B) : DMap A B := Quotient.mk _ F

theorem eq' {F G : Enh A B} : mk' F = mk' G ↔ Nonempty (F ≅ G) :=
  ⟨Quotient.exact, @Quotient.sound _ (instSetoid A B) F G⟩

def comp : DMap A B → DMap B C → DMap A C :=
  Quotient.lift₂ (fun F G => mk' (G.comp F))
    fun _ G _ _ ⟨e⟩ ⟨i⟩ => eq'.mpr <| (DX.congr_post G e).map
      fun j => j ≪≫ (DGCat.Obj.pre _ C).h.mapIso i

theorem comp' (F : Enh A B) (G : Enh B C) : comp (mk' F) (mk' G) = mk' (G.comp F) := rfl


@[elab_as_elim] theorem ind' {p : DMap A B → Prop} (h : ∀ F, p (mk' F)) (G) : p G :=
  Quotient.ind h G

instance : Category DGCat.{0} where
  Hom := DMap
  id A := mk' A.eta
  comp := comp
  id_comp {A B} f := by induction f using ind' with | _ F => exact (comp' _ F).trans (congrArg mk' F.comp_eta)
  comp_id {A B} f := by induction f using ind' with | _ F => exact (comp' F _).trans (congrArg mk' F.eta_comp)
  assoc {A B C D} F G H := by
    induction F using ind' with | _ f =>
    induction G using ind' with | _ g =>
    induction H using ind' with | _ h =>
    rw [comp',comp',comp',comp',h.comp_assoc]

/-- Iso class. -/
def mk (F : Enh A B) : A ⟶ B := mk' F

/-- Chosen representative. -/
def rep (F : A ⟶ B) : Enh A B := Quotient.out (s := instSetoid A B) F

theorem mk_rep (F : A ⟶ B) : mk F.rep = F := Quotient.out_eq F

theorem mk_eq {F G : Enh A B} : mk F = mk G ↔ Nonempty (F ≅ G) := eq'

def mkRepIso (F : Enh A B) : (mk F).rep ≅ F := Classical.choice (mk_eq.mp (mk_rep _))

theorem mk_eta (A : DGCat.{0}) : mk A.eta = 𝟙 A := rfl

theorem mk_comp (G : Enh B C) (F : Enh A B) : mk (G.comp F) = mk F ≫ mk G := rfl


@[elab_as_elim] theorem ind {p : (A ⟶ B) → Prop} (h : ∀ F, p (mk F)) (G) : p G :=
  ind' h G

def isoOfEq {F G : Enh A B} (h : mk F = mk G) : F ≅ G :=
  Classical.choice (mk_eq.mp h)

def repId (A : DGCat.{0}) : rep (𝟙 A) ≅ A.eta := mkRepIso _

def repComp (F : A ⟶ B) (G : B ⟶ C) : (F ≫ G).rep ≅ G.rep.comp F.rep :=
  isoOfEq (by rw [mk_rep, mk_comp, mk_rep, mk_rep])

end DMap

namespace Strict

/-- Arrow of dg categories induced by a strict functor. -/
def arr (F : Strict A B) : A ⟶ B := DMap.mk F.enh

theorem arr_comp (G : Strict B C) (F : Strict A B) : (G.comp F).arr = F.arr ≫ G.arr := by
  unfold arr; rw [comp_enh, DMap.mk_comp]

theorem arr_id (A : DGCat.{0}) : (id A).arr = 𝟙 A := by rw [arr, id_enh, DMap.mk_eta]

end Strict
end OAI.NumberTheory.Langlands.DG
