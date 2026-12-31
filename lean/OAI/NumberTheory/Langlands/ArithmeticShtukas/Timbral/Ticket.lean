module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Echo
import OAI.NumberTheory.Langlands.Low.Door.GenOn

/-! Choose a matching generic cut, if possible. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open Display Showroom LatticeModifications

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable [GenericKit.{0}]
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

variable {A : Lab B.K}

open Classical in
def ticket (Y : Flow d a m A) (size cost : ℝ) : t.DCut a m A :=
  if h : ∃ X, t.Reply a m Y cost X ∧ rk X = size then h.choose else ⊥

lemma ticket_on (Y : Flow d a m A) (size cost : ℝ) :
    t.OpenCut a m (t.ticket a m Y size cost) := by
  unfold ticket; split
  · rename_i h
    exact h.choose_spec.1.on
  · exact Low.Door.genOn_bot _ _

lemma ticket_le (Y : Flow d a m A) (size cost : ℝ) (hs : 0 ≤ size) :
    rk (t.ticket a m Y size cost) ≤ size := by
  unfold ticket; split
  · rename_i h
    exact h.choose_spec.2.le
  · simpa

lemma ticket_paid (Y : Flow d a m A) (size cost : ℝ)
    (h : ∃ X, t.Reply a m Y cost X ∧ rk X = size) :
    t.Reply a m Y cost (t.ticket a m Y size cost) ∧ rk (t.ticket a m Y size cost) = size := by
  unfold ticket; rw [dite_eq_left h]; exact h.choose_spec

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
