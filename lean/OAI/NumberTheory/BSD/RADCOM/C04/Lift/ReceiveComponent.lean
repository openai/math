module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Receive
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.TwistPlace

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift

open OAI.NumberTheory.HeckeWeil AR G
open scoped ENNReal

section
variable {K : NF} (B : Arith.{1} (Tape.weight K)) (Λ : ℝ)

/-- Cost for the component receiver, before restriction or any length scaling. -/
def rxCost (x : B.L) : ℝ≥0∞ := ENNReal.ofReal Λ⁻¹ * B.eht x

/-- Reception condition in one system with coordinates. -/
def ReceivesHere {W : Coh} (L : W.Lit K) : Prop :=
  ∃ r : Receiver W (rxCost B Λ), ∀ (p : Nat.Primes) (F : NF) (s : Sector F (some p)), F ≤ K →
    r.Matches (L.sectorPlace s) (fun t x y => B.delta p F s (Λ * t) x y / Λ)
end

class ReceiveComponent : Prop where
  receive [RecognitionAPI.{1}] (D₀ : ℕ → ℕ) (K : NF)
    (T : Stage (Tape.weight K))
    (href : T.Refined)
    (hprod : C02.Productive K (fun v x => ‖v.2 x‖) (fun _ => True) D₀ T)
    (hpaged : T.Paged) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ (W : Coh) (_ : W.Core) (_ : W.C.Linear ℚ) (L : W.Lit K),
      W.Scaled ∧ W.Bookable ∧ Sep.CatSep D₀ W.N ∧ ∀ A, ReceivesHere (T.arch A) Λ L

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
