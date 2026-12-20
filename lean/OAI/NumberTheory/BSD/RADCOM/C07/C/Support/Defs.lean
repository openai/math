module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.Box
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Phase
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet
open scoped Quaternion

variable [EvalTheory] {W : Coh} [W.Here] {P : GoodSet}

section Witness

variable {G : QGroup} (F : PhaseRF W P G) (p : Nat.Primes)
/-- Component of stabilized crossing by one log-prime (measurable masks). -/
def component (d : ℝ) (B : Box) (w : ℝ) (m n : Set (Z G)) : W.C.Arr :=
  F.loc p d B w m ⊚
    F.fam.cross p d (B.mid p d) B w ⊚
      F.loc p d (B.mid p d) w n

/-- Pair in support. -/
def Witness {p : Nat.Primes} (ω : (W.place p).Ev)
    (d : ℝ) (B : Box) (w : ℝ) (a b : Z G) : Prop :=
  ∀ ⦃m n⦄, IsOpen m → IsOpen n → a ∈ m → b ∈ n →
    0 < ω.len.arr (F.component p d B w m n)

end Witness

/-- The relation sufficient for extracting a joint rotation. -/
structure Tested (tr : Nat.Primes → ℤ) (c : ℕ → PhaseRF W P ⊤ → Prop) : Prop where
  valid {i F} : c i F → F.Valid
  rich (i j : ℕ) : ∃ k F, k ≠ i ∧ k ≠ j ∧ c k F
  test {i j F H} :
    i ≠ j → c i F → c j H → ∀ {p : Nat.Primes}, p ∈ P →
    ∀ {d}, 0 < d → ∀ (ω : (W.place p).Ev) {B C w u a b x y},
      F.Witness ω d B w a b → H.Witness ω d C u x y →
      a.s⁻¹ * b.s - (tr p : ℍ) + p.val * (y.s⁻¹ * x.s) = 0

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
