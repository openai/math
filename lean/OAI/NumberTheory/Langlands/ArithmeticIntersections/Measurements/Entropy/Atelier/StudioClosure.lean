module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Call
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.PanesLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.Results.WP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Play
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Selection.Foundry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Develop

/-!
# Equivariant resolution theorem with K implementation

The common kernels can be realized in any venue over any WP theory.
In particular one can use the WP theory from `WP.complete` or `WP.full`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Filter Kaleid

set_option autoImplicit false

theorem resolution (N : ℕ) (hn : 2 ≤ N) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ᶠ H in atTop, 0 < H ∧ ∃ K : Device H, Image N C d K ∧
        ∀ {lens : Unit} [Observer lens] [VerticalSystem] [WP.Results]
          (V : Venue) (sp : File V → Prop), Selection sp → Realizable sp N d K := by
  obtain ⟨C,d,hc,g⟩ := resolve N hn
  refine ⟨C,d,hc,?_⟩
  filter_upwards [g] with H h
  obtain ⟨p,K,k⟩ := h
  refine ⟨p,K,k,?_⟩
  intro _ _ _ _ _ sp s
  have := s.strip
  intro _ _ _ _
  exact implement sp p k

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
