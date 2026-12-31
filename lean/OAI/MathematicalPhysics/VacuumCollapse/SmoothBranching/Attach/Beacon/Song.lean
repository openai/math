module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.BeaconAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics

/-!
# Extruding access with a guide

Near the tangent geometry (Id3). Use shots to provide a pilot
with definite clearance at the detuning scale, linking on the
split side to pilots admitting walks to the anchor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter World Geometry Bichar
open scoped Topology Matrix Matrix.Norms.Elementwise

/-- Asymptotic launch condition at zero. The mark leaves `e.1`
at a bounded rate and has an associated trial null ray whose
one-step position error has strictly favorable slope. -/
structure VoiceNear (P : ℝ) (g : ℝ → Met) (y : ℝ → V 3) (e : Phase) : Prop where
  slope : ∃ v : V 3, Tendsto (fun t => t⁻¹ • (y t - e.1)) (𝓝[>] 0) (𝓝 v)
  trial : ∃ z : ℝ → Phase, ∃ w : V 3, 0 < e.2 ⬝ᵥ w ∧
    Tendsto z (𝓝[>] 0) (𝓝 e) ∧
    ((fun t => (z t).1) =ᶠ[𝓝[>] 0] y) ∧
    Tendsto (fun t => t⁻¹ • (y t - (pRay (g t) 0 (z t) P).1)) (𝓝[>] 0) (𝓝 w)

lemma VoiceNear.congr {P : ℝ} {g g' : ℝ → Met} {y y' : ℝ → V 3} {e : Phase}
    (h : VoiceNear P g y e)
    (hg : g =ᶠ[𝓝[>] 0] g') (hy : y =ᶠ[𝓝[>] 0] y') :
    VoiceNear P g' y' e := by
  obtain ⟨⟨v, hv⟩, z, w, pos, hz, he, hw⟩ := h
  refine ⟨⟨v, hv.congr' ?_⟩, z, w, pos, hz, he.trans hy, hw.congr' ?_⟩
  · filter_upwards [hy] with t h₁
    rw [h₁]
  · filter_upwards [hg, hy] with t h₁ h₂
    rw [h₁, h₂]

class SongAPI : Prop where
  sing
    {P : ℝ} {g : ℝ → Met} {D : Pin.Device} {e : Phase} {d : ℝ} {f : ℝ → Phase}
    (hP : 0 < P)
    (hD : D.Centered (g 0) P (Pin.cage annulus) e)
    (hd : HasDerivAt (fun t => D.read (g t) P) d 0)
    (hpos : 0 < d)
    (hs : DifferentiableAt ℝ (fun t => D.state (g t) P) 0)
    (hg : ∀ᶠ t in 𝓝 0, TendsCOn 2 (𝓝 t) g (g t) (Pin.cage annulus) ∧
      Geometry.Setup (g t) rim stop ∧ shift P (g t) = g t)
    (hb : ∀ᶠ t in 𝓝[>] 0, D.Bridge (g t) P annulus (f t))
    (hf : Tendsto f (𝓝[>] 0) (𝓝 e)) :
    let y t := (D.state (g t) P).1
    VoiceNear P g y e ∧
    ∀ᶠ t in 𝓝[>] 0, ContinuousAt y t ∧ Pilot P (g t) (y t) ∧
      ∀ᶠ ε in 𝓝[>] 0, Pilot P (g t) (buoy (f t) ε) ∧
        ∃ w : ℝ → V 3, ContinuousOn w (Icc 0 1) ∧ w 0 = y t ∧
          (∀ r ∈ Icc (0 : ℝ) 1, Pilot P (g t) (w r)) ∧
          Hand P (g t) (w 1) (buoy (f t) ε)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon
