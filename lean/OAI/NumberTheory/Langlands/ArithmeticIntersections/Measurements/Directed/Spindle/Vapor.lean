module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Natural
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-! # All Gaussian assignments as a small space -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

variable {I : Type} {c : Clock I}
  {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
  {F : Frame c D}

/-- All Gaussian assignments, represented by value at the bit. -/
structure Vapor (_ : F.Valid) where
  bit : F.Flag c.bit
  isBit : ∃ x : Assignment F, x.flag c.bit = bit ∧ ∃ v, x.Gaussian v

namespace Vapor

open MeasureTheory ProbabilityTheory

variable (h : F.Valid)

include h in
lemma gaussian_zero : (0 : Assignment F).Gaussian 0 := by
  refine ⟨(Assignment.regular_zero F).charge h, le_rfl, fun X ↦ ?_⟩
  simp
  rw [← h.len_obj X]
  refine (Score.constant 0).law_unique ⟨?_, fun t ↦ ?_⟩
  · exact ⟨by simp⟩
  · by_cases ht : t ≤ 0 <;> simp [Measure.real, ht]
    exact (len D).nonneg _

instance : Zero (Vapor h) :=
  ⟨⟨0, 0, rfl, 0, gaussian_zero h⟩⟩

open Classical in
def encode (x : Assignment F) : Vapor h :=
  if hx : ∃ v, x.Gaussian v then ⟨_, x, rfl, hx⟩ else 0

variable {h}

def read (a : Vapor h) : Assignment F := a.isBit.choose

lemma flag_bit (a : Vapor h) : a.read.flag c.bit = a.bit :=
  a.isBit.choose_spec.1

lemma gaussian (a : Vapor h) : ∃ v, a.read.Gaussian v :=
  a.isBit.choose_spec.2

lemma ext {a b : Vapor h} (e : a.bit = b.bit) : a = b := by cases a; cases b; congr

lemma encode_read (a : Vapor h) : encode h a.read = a := by
  unfold encode
  rw [dite_eq_left a.gaussian]
  exact ext a.flag_bit

variable (h)

lemma encode_zero : encode h 0 = 0 := by
  unfold encode
  rw [dite_eq_left ⟨0, gaussian_zero h⟩]
  rfl

variable [PairAPI.{0}]

lemma read_encode {x : Assignment F} {v} (hx : x.Gaussian v) :
    (encode h x).read = x := by
  obtain ⟨_, ha⟩ := (encode h x).gaussian
  apply (PairAPI.pair h ha hx).d_eq_zero.mp
  unfold Assignment.d
  rw [flag_bit, encode, dite_eq_left ⟨v, hx⟩]
  simp

lemma read_zero : (0 : Vapor h).read = 0 := by
  rw [← encode_zero, read_encode h (gaussian_zero h)]

end Vapor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
