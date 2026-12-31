module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Slip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Pulse

/-! Certificate of applicability of Gaussian transport, once digit lines
transmit. Does not mention annuli or the through-category. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands
open LatticeModifications EN Lab ArithmeticIntersections.Meters
open scoped Ac

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {ρ : KitRep K (FB C)}
variable {p : Nat.Primes} {R : RateAtlas K}

inductive Hailer (vol : Vocal ρ G) (M : ∀ v, PhysicalModel p (G.pull (R v))) {Z : Type}
    (bits : ℕ → Z → AinfC p) (δ k : ℝ) :
    (A : Lab K) → (Z → Sb (ρ.fiber.wire A)) → Prop where
| mk (a : Gang K) (Y : Z → Trip G a)
    (ferry : ∀ {I J : Type} {U : Ultrafilter I} {V : Ultrafilter J}
      {P : Pool G U} (S : Receiver.{0} P V Z),
      (∀ v, (S.pull (R v)).Loud (M v) bits) →
      S.bridge.Ferry (Y ∘ S.l) (Y ∘ S.r) δ)
    (beam : Z → RayBeam (State G (a.seat 0)))
    (eq : ∀ z, (beam z).point = (Y z).ray)
    (unit : ∀ z, (beam z).variance = 1) :
    Hailer vol M bits δ k (a.seat 0) (fun z => (vol.score (beam z).dir).ge k)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
