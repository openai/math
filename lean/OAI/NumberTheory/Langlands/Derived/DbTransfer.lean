module

public import OAI.NumberTheory.Langlands.Derived.Heart.Closed
public import OAI.NumberTheory.Langlands.Derived.Heart.DimensionShift
public import OAI.NumberTheory.Langlands.Derived.EnhSync
public import OAI.NumberTheory.Langlands.DG.Db

/-! Transfer ordinary heart proof to derived API. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open ArithmeticGeometry.Langlands

open CategoryTheory Limits
open scoped Ac ZeroObject

open DG

variable {A : Ac.{0}} {C D : DGCat.{0}} [Stable C] [Stable D]

lemma fits {i : A ⥤ C.Obj} [Abel A] (h : Db.Fits i) :
    ExactShort (C := C.triCat) i ∧
    ∀ X, Orth (C := C.triCat) i (C.triCat.shift (i.obj X) (-1)) := by
  refine ⟨fun _ _ _ _ _ s => h.short (shortA_iff.mp s), fun X Y => ?_⟩
  have g := h.neg Y X
  rw [DGCat.noNeg_shift] at g
  exact fun _ => (g (-1) (by decide)).allEq _ _

namespace Heart

variable [Abel A] {i : A ⥤ C.triCat}
    (h : Heart i)
include h

lemma effaces : Db.Effaces (D := C) i := fun _ hn X Y => h.pos Y hn X

lemma ff_enh (F : Enh C D)
    (full : (i ⋙ F.h).Full) (faithful : (i ⋙ F.h).Faithful)
    (neg : ∀ X Y, D.NoNeg ((i ⋙ F.h).obj X) ((i ⋙ F.h).obj Y))
    (eff : Db.Effaces (D := D) (i ⋙ F.h)) :
    F.h.Full ∧ F.h.Faithful := by
  apply h.ff (sync F) _ _ (fun Y n hn X => eff n hn X Y)
  · constructor
    · intro X Y a b e
      exact (i ⋙ F.h).map_injective (a₁ := a.cat) (a₂ := b.cat) e
    · intro X Y f
      exact (i ⋙ F.h).map_surjective f
  · intro Y n hn X f
    have g := neg X Y
    rw [DGCat.noNeg_shift] at g
    exact (g n hn).allEq _ _

end Heart

lemma seed [QLinear A] [Abel A] (h : Heart (C := (Db A).triCat) (Db.up A)) :
    IntegralSeed (Db.embed A) where
  full := fun _ _ f => h.full f
  faithful := fun _ _ _ _ e => h.inject e
  short s := h.short (shortA_iff.mpr s)
  neg _ hn X Y := h.neg Y hn X
  closed e := h.closed e
  gen := h.generates

end OAI.NumberTheory.Langlands.Derived
