module

public import OAI.NumberTheory.BSD.RADCOM.QMat.Split
public import OAI.NumberTheory.BSD.RADCOM.C12.Unitary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12

open scoped Quaternion

/-- Rotations acting on quaternionic columns. -/
abbrev Rot (a : ℕ) := ↥(unitary (QMat (Fin a) (Fin a)))

/-- A compact set of bases. -/
structure FrameSet (a : ℕ) (I : Type) [Finite I] where
  carrier : Set (QMat (Fin a) I)
  compact : IsCompact carrier
  nonempty : carrier.Nonempty
  bijective {A} : A ∈ carrier → Function.Bijective A.vec

namespace FrameSet

variable {a : ℕ} {I : Type} [Finite I] (S : FrameSet a I)

instance : CompactSpace ↥S.carrier := isCompact_iff_compactSpace.mp S.compact

instance : Nonempty ↥S.carrier := S.nonempty.to_subtype

/-- The compact value space. -/
abbrev Val := ↥S.carrier

/-- Coarse paired values. -/
abbrev PairVal := (S.Val × S.Val) × Rot a

/-- Pair reading at nonzero quaternion settings (or also at zero),
using relative rotation of the second frame. -/
def pairRead (z w : ℍ) (p : S.PairVal) (x y : I → ℝ) : QCol (Fin a) :=
  p.1.1.val.vec x * QMat.scalar z + p.2.val * (p.1.2.val.vec y * QMat.scalar w)

end FrameSet

/-- Realization setting. `Z` stands for the parameter type
for vertical translations; later translation sequences. -/
inductive Setting (Z : Type*) where
  | hor (q : ℍˣ)
  | vert (q : ℍˣ) (t : Z)

namespace Setting

variable {Z : Type*}

def lhs : Setting Z := .hor 1

def rhs [One Z] : Setting Z := .vert 1 1

def val (ρ : Setting Z) (s : Z → ℍ) : ℍ :=
  match ρ with
  | .hor q => q
  | .vert q t => q.val * s t

variable (s : Z → ℍ)

@[simp] lemma val_hor (q : ℍˣ) : (hor q).val s = q := rfl

@[simp] lemma val_vert (q : ℍˣ) (t : Z) : (vert q t).val s = q.val * s t := rfl

@[simp] lemma val_lhs : lhs.val s = 1 := rfl

@[simp] lemma val_rhs [One Z] : rhs.val s = s 1 := one_mul _

lemma val_ne {s : Z → ℍ} (hs : ∀ t, s t ≠ 0) (ρ : Setting Z) : ρ.val s ≠ 0 := by
  cases ρ
  · exact Units.ne_zero _
  · exact mul_ne_zero (Units.ne_zero _) (hs _)

end Setting

end OAI.NumberTheory.BSD.RADCOM.C12
