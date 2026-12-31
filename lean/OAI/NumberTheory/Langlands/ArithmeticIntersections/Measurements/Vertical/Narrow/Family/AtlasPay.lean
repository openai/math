module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Narrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.Atlas

/-!
# One spectrum for all bits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family

open Oscillator Assembly Exposure

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {A : Family p N κ} (w : A.World) {X : Type} [Finite X] (x : Sigma Ls → X)

def basketFor (A : Family p N κ) (x : Sigma Ls → X) (z : ShopItem p N X) : A.Cargo :=
  fun n i => (z (A.scene n i)).pull (fun l => x ⟨n,l⟩)

attribute [local instance] Tickets.cast good_restrict

variable [Process] [Literal.Helpers] [VerticalSystem] [ResidentAPI]
variable [Nontrivial N] [Tickets A] [Club (A.castTo x)]

theorem voucher_atlas (M : Model A.atlas) [M.Good] :
    Voucher M w x (fun z => w.Funds (A.basketFor x z)) := by
  have v := (w.castTo x).voucher id (restrict M x)
  exact ⟨v.all, v.approx, v.bit, v.upgrade⟩


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family
