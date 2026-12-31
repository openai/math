module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineElliptic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

-- internal

/-!
# Oscillatory tests: elementary non-resonance

An amplitude is quiet at all WKB phases on the spot. More subtly, at a
WKB phase which is elliptic for a transport field, Quiet can be passed
from forcing to solution for an entire coupled system.
See Elliptic for the general bootstrapping principle used here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.WKB

set_option autoImplicit false

public section
noncomputable section

open scoped VDom
open Ep (K)
open Complex (I)

variable [Epoch]
variable {x : ℋ (X 4)} {m : ℋ (X 4 → Mat 4)} {φ : ℋ (X 4 → ℝ)}

/-- Slow fields are not detected at these WKB frequencies. -/
theorem quiet_amp (hφ : WKB x m φ) {f : ℋ (X 4 → ℂ)}
    (hf : Amp x f) : Quiet x φ f := /-impl-/ by
  obtain ⟨u, p, k⟩ := hφ.freq
  obtain ⟨i, hi⟩ : ∃ i, Ev (‖grad φ x i‖ = ‖grad φ x‖) :=
    Ev.exists_finite.mp (.all (IsGreatest.pi_norm (grad φ x)).1)
  have el : Elliptic x u (fun y => grad φ y i) := ⟨p.band.eval i, by vdom [k, hi]⟩
  have one : Quiet x φ (fun _ => 1) := by
    refine mic_boot (fun _ : Unit => fun _ => 1) (fun _ => (amp_const 1).tame) p.lt el ?_ ()
    intro b hb j
    simpa only [dpAmp, pd_const, zero_add, mul_one, mul_assoc,
      inv_mul_cancel_left₀ Complex.I_ne_zero] using ((hb j).twist p.tone i).const_mul I⁻¹
  simpa only [one_mul] using one.mul_amp hf

variable {ι : Type}

/-- For a coupled system, if the transport part pairs elliptically
with the frequency, Quiet passes from forcing to solution. -/
theorem quiet_transport (hφ : WKB x m φ) [Fintype ι]
    (f : ℋ (ι → X 4 → ℂ)) (hf : ∀ i, Tame x (f i))
    (v : ℋ (X 4 → X 4)) (hv : (spot x).Band 0 (1.051 * Ep.a) 0 v)
    (angle : K.g.Dom (grad φ x) (v x ⬝ᵥ grad φ x))
    (c : ℋ (ι → ι → X 4 → ℂ)) (hc : ∀ i j, (spot x).Band 0 rate rate (c i j))
    (h : ∀ i, Quiet x φ (fun y =>
      (∑ j, (v y j : ℂ) * pd j (f i) y) - ∑ j, c i j y * f j y)) :
    ∀ i, Quiet x φ (f i) := /-impl-/ by
  obtain ⟨u, p, k⟩ := hφ.freq
  have el : Elliptic x u (fun y => v y ⬝ᵥ grad φ y) := by
    refine ⟨View.Band.sum _ (fun j _ => ?_), by vdom [k, angle]⟩
    simpa only [zero_add] using (p.band.eval j).mul_left (hv.eval j)
  refine mic_boot (fun i => f i) hf p.lt el ?_
  intro b hb i
  -- Both ordinary and phase-twisted transport derivatives are cheap, hence so is
  -- their difference, i.e. multiplication by I times the elliptic coefficient.
  have ht : Mic x φ (b + rate) (fun y => ∑ j, (v y j : ℂ) * pd j (f i) y) := by
    have sum : Mic x φ (b + rate) (fun y => ∑ j, c i j y * f j y) :=
      Mic.sum _ fun j _ => (hb j).mul (hc i j)
    simpa only [sub_add_cancel] using (h i).mic.add sum
  have tw : Mic x φ (b + rate) (fun y => ∑ j, (v y j : ℂ) * dpAmp φ (f i) j y) :=
    Mic.sum _ fun j _ => by
      simpa only [add_zero] using
        ((hb i).twist p.tone j).mul ((hv.widen slow_lt.le).eval j).complex
  refine ((tw.sub ht).const_mul I⁻¹).congr ?_
  intro _ y
  simp only [dpAmp, mul_add, Finset.sum_add_distrib, add_sub_cancel_left,
    Finset.mul_sum, dotProduct, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, mul_left_comm I⁻¹, mul_assoc I,
    inv_mul_cancel_left₀ Complex.I_ne_zero, mul_assoc]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.WKB
