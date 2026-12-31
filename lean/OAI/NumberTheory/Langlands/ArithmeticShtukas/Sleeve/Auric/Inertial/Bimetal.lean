module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Enamel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Lead
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Winch.Cravat
import OAI.NumberTheory.Langlands.Price.Display

/-! The two modes from one dispatch: never need meshes when requesting a step. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep

namespace Auric.Inertial

variable [U.CI] [Probe.PricingAPI]
variable {x y : Auric K S A U} (X : x.Inertial) (Y : y.Inertial)

def Kindle (d : ℕ) (R : Rigging) (w : Width) (t s : ℚ)
    (g η ε : ℝ) (k : ℕ) : Prop :=
  ∃ (p : Dispatch (X.davit w) (Y.davit w) t)
    (c : Cable d (x.dial w) (y.dial w))
    (r : p.Ride) (F : (Y.davit w).Act ⥤ (Y.davit w).Act) (π : _),
    Whirl F π c.r ∧ p.Enamel s ∧
    (r.winch.dress F).Power R c η ε ∧
    ((∀ u, |X.fee w u| ≤ ((x.dial w).price I).mass u) →
      ∃ a, (r.winch.dress F).Fires c a η g k)

variable {X Y}

lemma leads {d R w t} {g : ℝ}
    (rates : y.Rates Y.fee) (quiet : y.Fleeting Y.fee) (cost : 16 ≤ g)
    (get : ∀ s ≤ t - 1, ∀ η ε, 0 < η → 0 < ε → ∀ k, 0 < k →
      X.Kindle Y d R w t s g η ε k) : X.Leads Y d R w t := by
  constructor
  · intro bound
    refine ⟨_, cost, ?_⟩
    intro _ _ h i _ j
    obtain ⟨_,_,_,_,_,_,_, power, hot⟩ := get _ le_rfl _ _ h i _ j
    obtain ⟨a, ha⟩ := hot bound
    exact ⟨_,_,_, power, ha⟩
  · intro Z θ boost μ thin s gap _ _ h i k j
    obtain ⟨p,_,r,_,_, spin, e, power, _⟩ := get s gap _ _ h i k j
    obtain ⟨P, serv, mark, test⟩ := r.panels e thin boost k
    have born := mark.whirl spin
    have bound : MassBounded ((Y.davit w).P I) (Y.davit w).y := by
      obtain ⟨M, b⟩ := rates.bounded
      exact ⟨M, fun v => by rw [← ((Y.davit w).view I).mass]; exact b _ _⟩
    exact ⟨_,_, P, power, serv.dress spin.swings, ⟨bound, born.quiet thin quiet rates⟩, born,
      fun u m => (test u m).dress spin.swings⟩
