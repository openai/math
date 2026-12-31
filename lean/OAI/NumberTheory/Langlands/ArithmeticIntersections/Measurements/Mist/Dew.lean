module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Nozzle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Stock

/-! Termwise samples for finite nozzle tests on array coordinates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Arith Filter _root_.Topology
open scoped Ac NNReal NNRat

variable {I : Type} (c : Clock I) (i : I)
  {R : Arith} (J : Ribbon R.B)

abbrev glass (a : ℚ≥0) : R.Bundle :=
  (shelf J (c.binary a) i).obj

variable {c}

def tap (q : Nozzle c) :
    Mor ((glass c i J q.a).tensor (glass c i J q.b)).gen (glass c i J (q.a+q.b)).gen :=
  R.gen.map ((shelfMul J (c.binary q.a) (c.binary q.b) i).hom ≫ₐ
    shelfMap J _ (c.binary (q.a+q.b)) i (q.tip.mat i))

variable (c) [Coherent R]

structure Dew where
  H : R.Spectator
  z (a : ℚ≥0) : BFlag (H.obj.tensor (glass c i J a))

variable {c i J}

def Damp (d : Dew c i J) (v : ℚ≥0 → ℝ≥0) (q : Nozzle c) (ε : ℝ) : Prop :=
  Drop (d.z q.a) (d.z q.b) (d.z (q.a+q.b))
    (v q.a) (v q.b) (v (q.a+q.b)) (tap i J q) ε

def slotsVar (m : ℕ) (a : ℚ≥0) : ℝ≥0 := m * (a : ℝ≥0)

/-- Finite sampling target: variance can be a common natural mesh
multiple of binary time. -/
def Dampens (c : Clock I) {T : I → Arith} [∀ i, Coherent (T i)]
    (J : ∀ i, Ribbon (T i).B) (S : Finset (Nozzle c)) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ (ds : ∀ i, Dew c i (J i)) (ε : I → ℝ),
    Tendsto ε c.U.f (𝓝 0) ∧
    ∀ q ∈ S, ∀ᶠ i in c.U.f, Damp (ds i) (slotsVar m) q (ε i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
