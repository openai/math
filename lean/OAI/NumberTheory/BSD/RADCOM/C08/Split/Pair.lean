module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Slot

/-!
# Placements for paired tests

A test on BBH. We use a bipartite array of tests on row vertices B,
column vertices B and one distinct auxiliary H per edge.

We need two commutators to vanish: for two edges meeting at one column
or at one row. The two slots `Slot.test₁`, `Slot.test₂` cover the first case; for the
second precompose each with `Slot.revTest`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split

open Sheet

variable {C : Sheet} [C.Tensor]

/-- Host for two tests: two rows, a column, two auxiliaries. -/
abbrev pairHost (B H : C.Ob) : C.Ob := B * B * (B * (H * H))

namespace Slot
variable [C.Rectangle]

/-- Place a test on the first row, the column, the first auxiliary. -/
def test₁ (B H : C.Ob) : Slot (B * B * H) (pairHost B H) :=
  (mid B B (B * (H * H))).comp <|
    (ofEq (mul_assoc ..)).comp <|
    (ofEq (mul_assoc ..)).comp <|
    right _ H

/-- Place a test on the second row, the column, the second auxiliary. -/
def test₂ (B H : C.Ob) : Slot (B * B * H) (pairHost B H) :=
  (ofEq (mul_assoc ..).symm).comp <|
    (left B _).comp <|
    (ofEq (mul_assoc ..)).comp <|
    (ofEq (mul_assoc ..)).comp <|
    mid (B * B) H H

/-- Switch row and column. -/
def revTest (B H : C.Ob) : Slot (B * B * H) (B * B * H) :=
  ofIso (B.swap B * H.id) (by wt) (by wt)

/-- From vertex X to B=X*S with auxiliary H. -/
def ampTest (X S H : C.Ob) : Slot (X * X) (X * S * (X * S) * H) :=
  (right _ H).comp (amp X S)

end Slot
end OAI.NumberTheory.BSD.RADCOM.Split
