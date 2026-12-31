module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points.ReverseTune
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductSolo
import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.Solo
/-! Changing Gaussian orientation in unary FC pairing. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
open CategoryTheory

variable {k : Type} [Field k]
variable (P Q : Points k)


open Sites Retune HeckeLFunctions Lift Product
attribute [local instance low] InnerProductSpace.complexToReal

variable {D : Display k} {G : Ground} [ContinuousConstSMul G.Z G.Pt] (S : Deck D G.Z)
  (U : Setup D (Div G)) (H : Harmonic G.K) (deg : Div G →ₗ[ℝ] ℝ)

def plays : Prop :=
  letI := P; ∃ b : U.Leaf H, Product.Solo G S b deg

variable [IsSite D] {S U H deg}

variable {P Q} in
theorem plays_tune [h : @HaveOmega k _ P] [j : @HaveOmega k _ Q]
    {neg} (t : P.SameTune Q neg) (g : Q.plays S U H deg) :
    P.plays S U H deg := by
  obtain ⟨b,p⟩ := g
  obtain ⟨a,q,_⟩ := @Tune.soloPull k k _ _ P Q h j _ _ t D _ G _ S U H b deg p
  exact ⟨a,q⟩

theorem plays_reverse [@HaveOmega k _ P] [@HaveOmega k _ P.reverse] :
    P.reverse.plays S U H deg ↔ P.plays S U H deg :=
  ⟨plays_tune P.reverseTune, plays_tune P.reverseTune'⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
