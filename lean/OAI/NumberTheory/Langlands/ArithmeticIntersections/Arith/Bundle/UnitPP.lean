module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.ArrayLift
public import OAI.NumberTheory.Langlands.PacketArray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.OfCategoryRank

/-!
# Array PP of a bundle

Array entries of bundle `A`. `A.arrays` functor, `A.array a` bundle.
Array predicate = generic cut. Normalized length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Packet

variable {R : Arith} (A : R.Bundle)

/-- Array bundle functor. Use `Mat.lift` for extending maps on the base coordinate. -/
def arrays : AF Mat R.B :=
  Mat.array A.inB

/-- Copy of the bundle per array entry. -/
def array (a : Mat) : R.Bundle := A.arrays a

@[simp] theorem array_one : A.array Mat.one = A := rfl

def arrayPP : PP Mat := R.gen.pp.pull A.arrays


/-- Generic rank on arrays. -/
def arrayRank : A.arrayPP.Length :=
  (A.arrays.seq R.gen).rankPP.len

theorem arrayRank_strict : A.arrayRank.Strict :=
  (A.arrays.seq R.gen).rankPP.strict

/-- Generic rank normalized by base rank. -/
def arrayLen : A.arrayPP.Length where
  val x := A.arrayRank x / A.rank
  bot {_} := by rw [RawPP.Length.bot, zero_div]
  add f p := by rw [A.arrayRank.add f p, add_div]

/-- The normalized array system on `A`. -/
def unitPP (h : 0 < A.rank) : UnitPP ℝ where
  toPP := A.arrayPP
  len := A.arrayLen
  strict := fun _ _ _ hp => div_lt_div_of_pos_right (A.arrayRank_strict hp) h
  len_one := by
    change (len R.G).sb (⊤ : A.Cut) / A.rank = 1
    rw [Length.sb_top]
    exact div_self h.ne'


variable {a : Mat}

/-- Array predicates are definitionally cuts; sometimes useful to write an explicit
conversion, especially when distinguishing normalized from ordinary rank. -/
def arrayCut (a : Mat) : A.arrayPP.pred a ≃o (A.array a).Cut :=
  OrderIso.refl _

def unitCut (h : 0 < A.rank) (a : Mat) : (A.unitPP h).pred a ≃o (A.array a).Cut :=
  OrderIso.refl _

theorem arrayLen_eq (p : A.arrayPP.pred a) :
    A.arrayLen p = (len R.G).sb (A.arrayCut _ p) / A.rank := rfl

theorem unitPP_len (h : 0 < A.rank) (p : (A.unitPP h).pred a) :
    (A.unitPP h).len p = (len R.G).sb (A.unitCut h _ p) / A.rank := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
