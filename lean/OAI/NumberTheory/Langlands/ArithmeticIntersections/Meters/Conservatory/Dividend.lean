module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.API

/-!
# Stretching finite-price comparisons to the sky
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison Filter
open scoped PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

namespace Conservatory

variable (c : Conservatory B) (p : Nat.Primes)

/-- Raw fee at each temperature and station sample. -/
abbrev Fee := ℝ → ∀ s, c.space p s → EReal

/-- The fee has a second-order expansion with limit d at infinity,
after rescaling by twice duration. -/
def Deposit (h : ℝ) (a : c.Fee p) (d : c.Sky p → ℝ) : Prop :=
  ∃ l : ℝ → c.Sky p → ℝ,
    (∀ J : ℝ, 0 < J → ∀ i : c.Sky p,
      Tendsto (fun s => ((J / scale s : ℝ) : EReal) * a J s (i.rep s))
        haze.f (𝓝 (l J i : EReal))) ∧
    (∀ i, Tendsto (fun J => l J i) atTop (𝓝 (1/(2*h) * d i))) ∧
    (∃ C : ℝ, ∀ᶠ J in atTop, ∀ i, |l J i| ≤ C)

abbrev Wires (x : Story) :=
  ℝ → ∀ s, Wire (c.S s).samples (x.Word s)

/-- Shape parametrized by temperature (keeping J as-is at nonpositive argument). -/
@[instance_reducible] def stretch (g : Show) (J : ℝ) : Show :=
  { g with J := if 0 < J then J else g.J, Jpos := by split <;> [assumption; exact g.Jpos] }

lemma stretch_J (g : Show) {J : ℝ} (h : 0 < J) : (stretch g J).J = J := ite_eq_left h

variable [VerticalSystem]

/-- Availability of brokers (market certifying each wire). C can depend on J. -/
def Financed (g : Show) {x : Story} (w : c.Wires x) : Prop :=
  ∀ J, 0 < J → ∃ C : ℝ, ∀ᶠ s in haze.f,
    ∃ M, M.Law ∧ (w J s).Valid M (stretch g J) s C

/-- Our target metric certificate. -/
def Surplus (g : Show) (d d' : ∀ p : g.E, c.Sky p → ℝ) (b : ℝ) : Prop :=
  ∀ p : g.E, ∀ᶠ i in (c.mean p).ae,
    g.R / (2 * g.z ^ 2) * d p i -
      1 / (2 * g.κ) * ∑ q : g.E, c.mean q (d' q)
      ≤ g.K * b

/-- Priced comparison, still conditional on PF. -/
def Dividend (g : Show) (x : Story) (d d' : ∀ p : g.E, c.Sky p → ℝ) : Prop :=
  ∃ w : c.Wires x, c.Financed g w ∧
    (∀ p : g.E, c.Deposit p g.z (fun J s => left c.ap (w J s) (stretch g J) p) (d p)) ∧
    (∀ p : g.E, c.Deposit p g.κ (fun J s => right c.ap (w J s) (stretch g J) p) (d' p))

end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
