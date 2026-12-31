module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Guild
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Reed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Offer

/-!
# Voice of the guild
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law]

open DG.Brand Press
open scoped Ac

namespace Vat

def voice : Hue (rainbow p) (stem x.Ws) (plain p) where
  act _ {A B} f :=
    ((addFit p).cmp (x.t A)).inv ≫ printWire (rainbow p) f ≫ ((addFit p).cmp (x.t B)).hom

def ear (i : DyeIndex) : Hue (rainbow p) (stem x.Ws) (η g) where
  act _ {A B} f :=
    ((loadFit g).cmp (x.t A)).inv ≫ printWire y.W ((pin p i).map f) ≫
      ((loadFit g).cmp (x.t B)).hom

variable {A B : x.Spool}

lemma sings (f : (rainbow p).arr A B) :
    Across (added p (x.t A)) (added p (x.t B)) (printWire (rainbow p) f)
      ((voice p).act () f) :=
  (across _ _).mpr (((addFit p).cmp (x.t A)).hom_inv_id_assoc _).symm

lemma hears (i) (f : (rainbow p).arr A B) :
    Across (loaded g (x.t A)) (loaded g (x.t B))
      (printWire y.W ((pin p i).map f)) ((ear p i).act () f) :=
  (across _ _).mpr (((loadFit g).cmp (x.t A)).hom_inv_id_assoc _).symm


lemma reed : Reed (voice p) (fun A => added p (x.t A)) where
  fits A := (addMark p).fits (x.t A)
  across := sings p
  full {A B} f :=
    ⟨_, (sings p (p.add.map f)).unique ((addMark p).across (X := x.t A) (Y := x.t B) f)⟩

private lemma salute (i) (f : (rainbow p).arr A B) :
    Across (vertex (x.W.wearing (x.t A)) ((guild p).bond i))
      (vertex (x.W.wearing (x.t B)) ((guild p).bond i))
      ((bell p i).h.map ((voice p).act () f))
      ((Db y.W.C).eta.h.map ((ear p i).act () f)) := by
  rw [(Db y.W.C).eta_h_map]
  rw [eq_inv_mul_iff_mul_eq.mpr (guildBond p i (x.t A)),
      eq_inv_mul_iff_mul_eq.mpr (guildBond p i (x.t B))]
  exact (((pinMark p i).across (X := x.t A) (Y := x.t B) f).trans
    ((sings p f).push (bell p i))).symm.trans (hears p i f)

lemma nods : Nods (X := guild p) (voice p) (ear p) :=
  fun i => ⟨guildFits p i, fun _ {_ _} f => salute p i f⟩

end Vat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
