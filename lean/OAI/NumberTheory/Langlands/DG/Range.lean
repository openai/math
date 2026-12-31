module

public import OAI.NumberTheory.Langlands.DG.Horizon
public import OAI.NumberTheory.Langlands.DG.PostH
public import OAI.NumberTheory.Langlands.DG.Discrete
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.DGCat.Equiv
import OAI.NumberTheory.Langlands.DG.BarInd

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open CategoryTheory

universe u

variable {C : DGCat.{0}} {D : DGCat.{u}}

def DGCat.Obj.FFAt (F : Enh C D) (X Y : C.Obj) (n : ℤ) : Prop :=
  Function.Bijective ((F.first (X := X) (Y := Y)).homology n)

def DGCat.Obj.FFIn (F : Enh C D) (X Y : C.Obj) (p : ℤ → Prop) : Prop :=
  ∀ n, p n → F.FFAt X Y n

/-- Postcomposition preserves full faithfulness, also through bounded degrees
for a negative shape (proof separate). -/
class RangeLaw : Prop where

  post {C : DGCat.{0}} {D : DGCat.{u}} [Stable C] [Stable D]
    {K : Shape} {p} (r : Horizon K p)
    {F : Enh C D} {x y : Diag K C} (w : ∀ i j, F.FFIn (x.ob i) (y.ob j) p) :
    (F.post K).FFIn x y p
  lift {C : DGCat.{0}} {D : DGCat.{u}} [Stable C] [Stable D]
    {K : Shape} {p} (r : Horizon K p) (z : p 0)
    {F : Enh C D} {X : K.Obj → C.Obj} (w : ∀ i j, F.FFIn (X i) (X j) p)
    (g : Diag K D) (e : ∀ i, F.ob (X i) ≅ g.ob i) :
    ∃ (x : Diag K C) (α : F.comp x ≅ g), x.ob = X ∧ ∀ i, atV α.hom i ≍ (e i).hom

theorem DGCat.Nonpos.negative (h : C.Nonpos) : C.bar.Negative := C.bar_negative h

namespace DGCat.Obj

theorem ffAt_zero (F : Enh C D) (X Y : C.Obj) :
    F.FFAt X Y 0 ↔ Function.Bijective (F.h.map (X := X) (Y := Y)) := Iff.rfl

theorem FFIn.bijective {F : Enh C D} {X Y p} (h : F.FFIn X Y p) (z : p 0) :
    Function.Bijective (F.h.map (X := X) (Y := Y)) := (F.ffAt_zero _ _).mp (h 0 z)


theorem transfer_iff {X X' Y Y' : Type*} (e : X ≃ X') (d : Y ≃ Y')
    {f : X → Y} {g : X' → Y'} (comm : ∀ x, d (f x) = g (e x)) :
    Function.Bijective f ↔ Function.Bijective g := by
  rw [← d.bijective.of_comp_iff' f,show d ∘ f = g ∘ e from funext comm,e.bijective.of_comp_iff]

variable [Stable C] [Stable D]

theorem ffAt_shift (F : Enh C D) (X Y : C.Obj) (n) :
    F.FFAt X Y n ↔ Function.Bijective (F.h.map (X := X) (Y := C.triCat.shift Y n)) := by
  let v := (C.shift Y n).obj
  have e : F.FFAt X Y n ↔ Function.Bijective (F.h.map (X := X) (Y := v)) := by
    rw [← (asIso (F.shiftMap n Y)).homToEquiv.bijective.of_comp_iff']
    exact transfer_iff ((C.shift Y n).target X).toEquiv
      ((D.shift (F.ob Y) n).target (F.ob X)).toEquiv (F.shift_target X Y n)
  obtain ⟨i⟩ := (C.shift Y n).tri_iso
  exact e.trans (transfer_iff i.homToEquiv (F.h.mapIso i).homToEquiv
    (fun _ => (F.h.map_comp _ _).symm))

end DGCat.Obj
end OAI.NumberTheory.Langlands.DG
