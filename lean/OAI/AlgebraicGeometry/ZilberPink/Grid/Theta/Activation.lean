module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Parameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseMeter
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformSeeds
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Reflection
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformSeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformVisibilityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseMeterProofs

/-!
Choose the activation in each engine via CuspComparison beacons; absolute uniform bounds.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Theta
open OAI.NumberTheory.Transcendence.PeriodBounds

open CuspComparison StateSpace Filter
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseCostControl.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Beacons.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

abbrev glass (e : Engine) := GateCosts.glass e.fuel
private theorem gtoll : ∃ toll : ℝ → ℝ, (∀ r, 0 ≤ toll r) ∧
    ∀ e : Engine, (glass e).Laws e.k toll :=
  let ⟨t,h,j⟩ := GateCosts.PhaseCostControl.ready
  ⟨t,h,fun e => j e.fuel⟩

def toll : ℝ → ℝ := gtoll.choose
theorem toll_nonneg (d : ℝ) : 0 ≤ toll d := gtoll.choose_spec.1 _
theorem law (e : Engine) : (glass e).Laws e.k toll := gtoll.choose_spec.2 e

private theorem seeded : ∃ C, ∀ e : Engine,
    ∃ v, Seed (glass e) .unit e.k plusQ v C := by
  obtain ⟨cost,_,h⟩ := Beacons.obtains .unit plusQ
  refine ⟨cost toll, fun e => ?_⟩
  obtain ⟨v,hv⟩ := h e.arena e.k e.fuel.k_one
  exact ⟨v,(hv _ _ (law e)).toSeed⟩

/-- Our activation (positive one; negative one by conjugation). -/
def activation (e : Engine) : ComplexState e.arena .unit Unit :=
  complexMaxwell _ (seeded.choose_spec e).choose

theorem activation_maxwell (e : Engine) : (activation e).Maxwell :=
  complexMaxwell_isMaxwell _

private theorem rad : LocalPriceLaws := OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Glow.holds

theorem activation_close :
    ∃ b : Bond, ∀ e : Engine, (activation e).Close b e.k ∧ (activation e).Tails b .high 0 := by
  obtain ⟨b,h⟩ := rad.bounds .unit
  exact ⟨b,fun e => h.pair e.fuel.k_one (seeded.choose_spec e).choose_spec.heats⟩

theorem beam (S : Set (Matrix Duo Duo ℝ)) (hS : IsCompact S) (hd : ∀ g ∈ S, |g.det| = 1) :
    ∃ (D : ℝ) (b : ℝ → ℝ),
    ∀ e : Engine,
      (activation e).length ≤ Real.log e.k + D ∧
      (∀ g ∈ S, dist ((activation e).act g).val (AmbientSpace.step e.arena .unit Duo 0) ≤
        √(Real.log e.k) + D) ∧

      ∀ d : ℝ, ∀ᶠ n in atTop,
        ∀ g ∈ S, (glass e).Quiet 1 (((activation e).act g).rho n)
          (ask (frame plusQ g)) d (b d) := by
  obtain ⟨D,b,h⟩ := rad.uniformC .unit toll seeded.choose S hS hd
  refine ⟨D,b,fun e => ?_⟩
  simpa only [Therm.width_unit,one_mul] using!
    h (law e) (seeded.choose_spec e).choose_spec

theorem intensity :
    ∃ (D : ℝ) (b : ℝ → ℝ),
    ∀ e : Engine,
      (activation e).length ≤ Real.log e.k + D ∧
      dist (activation e).val (AmbientSpace.step e.arena .unit Duo 0) ≤ √(Real.log e.k) + D ∧
      ∀ d : ℝ, ∀ᶠ n in atTop,
        (glass e).Quiet 1 ((activation e).rho n) (ask plusQ) d (b d) ∧
        (glass e).Quiet 1 ((activation e).conj.rho n) (ask minusQ) d (b d) := by
  obtain ⟨D,b,h⟩ := beam {1,conjMatrix Unit} (by simp) (by simp [abs_det_conjMatrix])
  refine ⟨D,b,fun e => ⟨(h e).1, ?_, fun d => ((h e).2.2 d).mono ?_⟩⟩
  · simpa only [act_one] using (h e).2.1 1 (by simp)
  · intro n hn
    constructor
    · simpa only [act_one,rad.frame_one] using hn 1 (by simp)
    · simpa only [mirror] using! hn (conjMatrix Unit) (by simp)

end OAI.AlgebraicGeometry.ZilberPink.Grid.Theta
