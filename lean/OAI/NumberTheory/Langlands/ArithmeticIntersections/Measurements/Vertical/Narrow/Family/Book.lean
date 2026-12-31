module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.AtlasPay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Venue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Closure

/-!
# Voucher spectra in every narrow world
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family

open Assembly Exposure

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]


theorem vouchers [Engine] [VerticalSystem] [VenueAPI] [ResidentAPI] [Nontrivial N]
    (A : Family p N κ) :
    ∃ _tickets : Tickets A, ∃ M : Model A.atlas, ∃ _good : M.Good,
      ∀ (w : A.World) {X : Type} [Finite X] (x : Sigma Ls → X),
        Voucher M w x (fun z => w.Funds (A.basketFor x z)) := by
  have h : Tickets A := ⟨sound _, fun _ => sound _⟩
  obtain ⟨M,hM⟩ := Theorem.model A.atlas
  refine ⟨h,M,hM,?_⟩
  intro w X _ x
  have := h.cast x
  have := club (A.castTo x)
  exact voucher_atlas w x M

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family
