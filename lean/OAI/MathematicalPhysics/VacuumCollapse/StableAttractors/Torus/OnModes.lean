module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FourthRadDiscrete
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Fields on a finite set of modes

Finite Fourier projections, even on arbitrary input. If all modes and
coefficients moderate, get regularity. Shared between Galerkin and
window feedback solvers.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

variable {d : ℕ}

structure OnModes (p : Set (Z d)) (f : X d → ℂ) : Prop where
  smooth : Test f
  supp : Function.support (fc f) ⊆ p

namespace OnModes
open scoped Dominance

variable {p : Set (Z d)}

lemma proj (hp : p.Finite) (f : X d → ℂ) :
    OnModes p (project p f) := by
  let a := p.indicator (fun _ => 1) * linearFc d f
  have ha : Function.support a ⊆ p :=
    (Function.support_mul_subset_left _ _).trans Set.support_indicator_subset
  have fast := Fast.of_finite (hp.subset ha)
  change OnModes p (linearSyn d a)
  rw [linearSyn_apply fast.summable]
  exact ⟨fast.test, fast.fc_syn.symm ▸ ha⟩

lemma ext_zero {f : X d → ℂ} (hf : OnModes p f) (h : ∀ k ∈ p, fc f k = 0) : f = 0 := by
  have : fc f = 0 := funext fun k => not_ne_iff.mp fun hn => hn (h k (hf.supp hn))
  rw [← hf.smooth.syn_fc, this, syn_zero]

lemma reg {K : Scale} {p : ℋ (Set (Z d))} {f : ℋ (X d → ℂ)}
    (hf : Ev (OnModes p f)) (hc : ∀ k : ℋ (Z d), K.Modt (fc f k))
    (hb : ∀ k : ℋ (Z d), Ev (k ∈ p) → K.Modt (lat k)) :
    K.RegT f := by
  have w (r : ℝ) (k : ℋ (Z d)) : K.Modt (wt k ^ r * ‖fc f k‖) := by
    by_cases h : Ev (fc f k ≠ 0)
    · obtain ⟨a, ha⟩ := hb k (by evt [hf, h] with hf h; exact hf.supp h)
      have hw := Scale.lat_wt_bd (le_max_right a 0) (ha.mono (le_max_left ..))
      dominance only [hw, hc k, Ev.all (one_le_wt k)]
    dominance only [h]
  apply (Scale.RegT.of_coeff w).1.congr
  evt [hf] with h; exact h.smooth.syn_fc

end OnModes

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
