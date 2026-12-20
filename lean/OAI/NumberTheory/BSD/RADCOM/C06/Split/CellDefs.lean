module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Retention

/-! Regular generic intervals, greatest optimizer in unbundled form. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open OAI.NumberTheory.HeckeWeil.AR Sheet
variable {W : Coh} {P : W.C.Ob} {x y : W.G.Cut}

/-- A regular interval. -/
structure Box (P : W.C.Ob) (x y : W.G.Cut) : Prop where
  left : W.Reg P x
  right : W.Reg P y
  le : x ≤ y

open Classical in
/-- Greatest optimizer in an interval. -/
def peak (P : W.C.Ob) (x y : W.G.Cut) (t : ℝ) : W.G.Cut :=
  if _h : Nonempty (Set.Icc x y) then (((W.D P).interval x y).hi t).val else x

lemma peak_eq [Nonempty (Set.Icc x y)] (P : W.C.Ob) (t : ℝ) :
    peak P x y t = (((W.D P).interval x y).hi t).val :=
  dite_eq_left ‹_›

lemma Box.bundle (h : Box P x y) : W.Bundle P := h.left.bundle

lemma Box.fact (h : Box P x y) : Fact (x ≤ y) := ⟨h.le⟩

lemma Box.nonempty (h : Box P x y) : Nonempty (Set.Icc x y) := ⟨⟨x, le_rfl, h.le⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Split
