module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Disk
import OAI.NumberTheory.Transcendence.IteratedPeriods.CanonicalExtension.GaugeDescent

/-!
# Meromorphic descent of periodic functions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic

open scoped Matrix.Norms.Elementwise in
private lemma ev {n : Type} [Fintype n] {H : ℂ → Matrix n n ℂ} {x : ℂ} (a : AnalyticAt ℂ H x) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ H z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mp a

open scoped Matrix.Norms.Operator

lemma periodic_turn {E : Type} {f : ℂ → E} (p : Function.Periodic f 1) (z : ℂ) :
    f (iq (q z)) = f z := by
  obtain ⟨k,e⟩ := qParam_left_inv_mod_period one_ne_zero z
  rw [q_param, iq, e, Complex.ofReal_one, p.int_mul k z]

lemma cut_per {E : Type} [Zero E] {f : ℂ → E} (p : ∀ᶠ z in high, f (z + 1) = f z) :
    ∃ g, Function.Periodic g 1 ∧ g =ᶠ[high] f := by
  obtain ⟨b,-,hb⟩ := high_basis.eventually_iff.mp p
  refine ⟨fun z : ℂ => if b < z.im then f z else 0, ?_, ?_⟩
  · intro z
    by_cases hz : b < z.im
    · simpa [hz] using hb hz
    · simp [hz]
  · exact high_basis.eventually_iff.mpr ⟨b,trivial,fun _ hz => ite_eq_left hz⟩

variable {n : Type} [Fintype n]

lemma mer (f : ℂ → Matrix n n ℂ)
    (d : ∀ᶠ z in high, DifferentiableAt ℂ f z)
    (p : ∀ᶠ z in high, f (z + 1) = f z)
    (h : Soft turn cost f) :
    ∃ N : ℕ, Ext (fun z => q z ^ N • f z) := by
  obtain ⟨g,p,e⟩ := cut_per p
  obtain ⟨N,b⟩ := (Soft.iff ((high_cost.mono_left turn_le_high).eventually
    (eventually_ge_atTop 2))).mp (h.congr (e.symm.filter_mono turn_le_high))
  have t : Tendsto (fun z => iq (q z)) high turn := tendsto_map.comp tendsto_q
  let G := fun z => q z ^ N • g z
  have bd : Tendsto (fun z => q z • G z) high (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun z => ‖q z‖) high (𝓝 0) by simpa using qzero.norm)
    filter_upwards [t.eventually b] with z hz
    rw [periodic_turn p, cost, q_iq (q_ne z), inv_pow] at hz
    unfold G
    rw [norm_smul,norm_smul,norm_pow]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans
      (mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (q_ne z)))).le
  have gp : Function.Periodic G 1 := fun z => by unfold G; rw [show q (z + 1) = q z from q_step z, p z]
  have gd : ∀ᶠ z in high, DifferentiableAt ℂ G z := by
    filter_upwards [d,high_nhds e] with z dz ez
    unfold G
    rw [q_param]
    exact ((differentiable_qParam z).pow _).smul (dz.congr_of_eventuallyEq ez)
  obtain ⟨H,a,w⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.Canonical.descend G gp gd bd
  exact ⟨N,_,H,Complex.analyticAt_iff_eventually_differentiableAt.mpr (ev a),rfl, e.mono fun z ez =>
    (congrArg (q z ^ N • ·) ez.symm).trans (w z).symm⟩
