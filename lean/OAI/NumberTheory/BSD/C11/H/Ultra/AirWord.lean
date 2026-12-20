module

public import OAI.NumberTheory.BSD.C11.Word
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Words along transport

A family of words with a shared shape, one for each stage and one
for the limit. This file constructs the word link given a letter link.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {I : Type*} {C : I → Stage} {D : Stage}
  [∀ i, (C i).Tensor] [D.Tensor]
  {X : ∀ i, (C i).Obj} {x : D.Obj} {ι : Type}

namespace OAI.NumberTheory.BSD.C11

/-- Shared-shape words on stages and on limit. -/
structure AirWord (X : ∀ i, (C i).Obj) (x : D.Obj) (ι : Type) extends Shape ι where
  hiObj (i : I) : (C i).Obj
  loObj : D.Obj
  hiRepr (i : I) : hiObj i ≅ₒ tensor (fun _ : idx => X i)
  loRepr : loObj ≅ₒ tensor (fun _ : idx => x)

instance : CoeOut (AirWord X x ι) (Shape ι) := ⟨AirWord.toShape⟩

/-- Extend limit word canonically to stages. -/
abbrev Word.air (X : ∀ i, (C i).Obj) (w : Word x ι) : AirWord X x ι where
  toShape := w.toShape
  hiObj i := tensor (fun _ : w.idx => X i)
  loObj := w.obj
  hiRepr _ := .refl _
  loRepr := w.repr

/-- Use canonical words on both levels. -/
abbrev Shape.air (s : Shape ι) (X : ∀ i, (C i).Obj) (x : D.Obj) : AirWord X x ι :=
  (s.word x).air X

namespace AirWord

variable (X x ι) in
abbrev of [Fintype ι] [DecidableEq ι]
    (j : Type) [Fintype j] [DecidableEq j] [Nonempty j] :
    AirWord X x ι := (Shape.of ι j).air X x

variable (w : AirWord X x ι)

/-- Word at stage. -/
abbrev hi (i : I) : Word (X i) ι where
  toShape := w.toShape
  obj := w.hiObj i
  repr := w.hiRepr i

/-- Word at limit. -/
abbrev lo : Word x ι where
  toShape := w.toShape
  obj := w.loObj
  repr := w.loRepr

end AirWord
end OAI.NumberTheory.BSD.C11

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
open BSD.C11

variable {P : Transport C D} [P.Monoidal]
variable (l : P.Link X x) (w : AirWord X x ι)

/-- Word link induced by a letter link. -/
@[xfer]
def air : P.Link w.hiObj w.loObj :=
  (tensor (fun _ : w.idx => l)).move (fun i => (w.hiRepr i).symm) w.loRepr.symm

@[xfer]
theorem rel_air_repr :
    (l.air w).relIso (tensor (fun _ : w.idx => l)) w.hiRepr w.loRepr := by
  have h := ((tensor (fun _ : w.idx => l)).rel_move (fun i => (w.hiRepr i).symm) w.loRepr.symm).symm
  simp only [Iso.symm_symm] at h
  exact h

theorem eq_air {p : P.Link w.hiObj w.loObj}
    (h : p.relIso (tensor (fun _ : w.idx => l)) w.hiRepr w.loRepr) :
    p = l.air w :=
  eq_of_mono h.hom (l.rel_air_repr w).hom w.loRepr.injective

theorem air_shape (s : Shape ι) :
    l.air (s.air X x) = tensor (fun _ : s.idx => l) :=
  (l.eq_air (s.air X x) (rel_refl (tensor (fun _ : s.idx => l)))).symm

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
