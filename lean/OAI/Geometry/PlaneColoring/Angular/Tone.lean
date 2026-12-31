module

public import OAI.Geometry.PlaneColoring.Angular.RecurrentKeys
public import OAI.Geometry.PlaneColoring.Angular.Setup
meta import OAI.Tactic.SIMD.PackedTable

/-!
# Signed letters and quiet pipes
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular

open OAI.Tactic
open Pipes Book SIMD

/-- A letter plus its near subset (for readings from crowns). -/
structure Signed where
  letter : Mask
  near : Mask
deriving DecidableEq, Inhabited, Repr, Codec

def signed (q : Q) (side : Bool) : Signed :=
  ⟨q.letter side, if q.ty.crown then q.near &&& q.letter side else 0⟩

/-- Signed keys satisfy the interpolation criterion in any slot and
ambient orientation. -/
def RegularSigned {H : Cover} (s : Score H) : Prop :=
  ∀ rev (v : View s) (j : SlotId),
    RegularKey s rev (fun a side =>
      signed (v.pipe (shift v.f a j)) (side ^^ (v.f.rev ^^ rev)))

/-!
## Tone keys and quiet padding

A tone is a four-bit key computed from a signed letter. A quiet pipe is a valid inactive
pipe whose two letters agree. Among quiet pipes of a given type the tone determines
the pipe uniquely. For padding, `hush` looks up the pipe by type and tone.
`hush_tone` proves that this lookup recovers every quiet pipe.
-/

abbrev Tone := BitVec 4

def Signed.tone (s : Signed) : Tone :=
  (s.near.extractLsb' 1 1 ^^^ s.near.extractLsb' 2 1) ++
  (s.letter.extractLsb' 4 1 ^^^ s.near.extractLsb' 0 1) ++
  (s.letter.extractLsb' 2 1 ^^^ s.letter.extractLsb' 5 1) ++
  s.letter.extractLsb' 0 1

def tone (q : Q) (side : Bool) : Tone :=
  (signed q side).tone

set_option simd.tableDir "Book/Frames" in
/-- The quiet pipe of the given type and tone, or zero when that tone is unused. -/
noncomputable def hushTable : Table Q :=
  packed_table% "quiet-pipes"

def hush (ty : Ty) (tone : Tone) : Q := hushTable.row (ty ++ tone).toNat

private def offQ (ty : Ty) (i : BitVec 4) : Q :=
  ty ++ (ty.countOn + i.setWidth 10)

private theorem hush_offQ : ∀ t i, let q := offQ t i
    q.valid → q.l = q.r → hush q.ty (tone q false) = q := by
  decide +kernel

private theorem offQ_rep : ∀ q : Q, q.valid → ¬ q.on →
    q = offQ q.ty ((q.idx - q.ty.countOn).setWidth 4) := by
  intro q hv hoff
  have : q.ty.count.toNat ≤ q.ty.countOn.toNat + 16 := by
    generalize q.ty = t; revert t; decide
  have ei : q.ty.countOn + ((q.idx - q.ty.countOn).setWidth 4).setWidth 10 = q.idx := by
    simp only [Q.valid, Q.on, BitVec.ult_iff_lt, BitVec.lt_def] at hv hoff
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (not_lt.mp hoff))]
    omega
  rw [offQ, ei]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append (x := q.ty) (y := q.idx)]
  by_cases h : i < 10
  · simp [Q.idx, h]
  · simp [Q.ty, h, show i - 10 < 2 from by omega,
      Nat.add_sub_of_le (not_lt.mp h)]

theorem hush_tone (q : Q) (hv : q.valid) (hoff : ¬ q.on) (h : q.l = q.r) :
    hush q.ty (tone q false) = q := by
  obtain ⟨t,i,rfl⟩ : ∃ t i, q = offQ t i := ⟨_, _, offQ_rep q hv hoff⟩
  exact hush_offQ t i hv h

end OAI.Geometry.PlaneColoring.Angular
