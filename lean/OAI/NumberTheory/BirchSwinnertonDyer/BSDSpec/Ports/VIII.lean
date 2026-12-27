module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Missing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pantry.Receipt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Crystal


set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
open Abelian

def PaperVIII (X : Machine) (P : Pantry X.M) : Prop :=
  ∀ (A : Points ℚ) (ha : A.IsAV) (b : A.Coeff), IsIdempotentElem b →
  ProjectionOk A b ∧ ∀ D, IsProj A b D →
    (∃! c, D.HasLeading (projRank A b) c) ∧
    ∀ S, Guard S → A.GoodOutside S →
      gap D S 0 ≠ 0 ∧
      (∃! τ, P.center X S A ha b τ) ∧
      ∀ τ, P.center X S A ha b τ →
        Central (P.marked X A ha b S) 0 0 τ ∧
        ∀ c, D.HasLeading (projRank A b) c →
          ‖c‖ = Real.exp (τ / 2) / (‖gap D S 0‖ *
              (∏ p ∈ S, (1 - ((p : ℕ) : ℝ)⁻¹)) ^ projRank A b)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
