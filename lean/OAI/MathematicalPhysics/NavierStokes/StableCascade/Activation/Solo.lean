module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Factory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Landing
import OAI.Analysis.Calculus.JetBounds.Taylor


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade LayerGeneration Main R Set PressureFeedback Cage
open ChamberPackets Chamber
open scoped ContDiff FastVector FastVorticity

/-! ## Stand-alone launch and echo -/

namespace Solo

open Chamber.Load (path path_zero)
open Landing VortexLayer LocalControl.Preparation

def slope (b : LayerGeneration.TierBudgets) (d : LayerGeneration.Input) : Load :=
  .mk (fun _ => b.V ^ (-2 : ℝ) * d.ζ) 0 (d.w + d.e)

lemma path_eq (b : LayerGeneration.TierBudgets)
    (P : LayerGeneration.Plan) (s : LayerGeneration.Scan) (x : ℝ) :
    path (action b P s.base) (slope b s.tan) 0 x = action b P (s.pt x) := by
  apply Load.ext <;> simp [path, action, slope, Scan.pt,
    Input.ambient, Input.ν, smul_add]
  · funext t
    simp
    ring
  · abel

variable [Scale] [p : Params] [LayerGeneration.Cache] [LayerGeneration.Premiere] [Cloud] [Downbeat]
    [Separated p] {i : ℕ} [Funded i]

section

variable {Λ : Carriers} {template : LayerGeneration.Design} {f g : Target} {m n : R3 → R3}
    (c : Capital i) (d : Day i)
    (h : ∀ s : ℝ, |s| ≤ 1 →
      LayerGeneration.TargetOK (budget i) (score i) Λ 500 (f + s • g) ∧
      Sound (budget i) (score i) template (f + s • g) (m + s • n))

include c d h

omit [Funded i] in
lemma scan_ok : (scan (score i) (Cloud.sky i) f g m n).OK
    (budget i) (score i) Λ 500 template := by
  intro u hu
  obtain ⟨ht, hs⟩ := h u hu
  have wh : ClosedTwo (score i).L (offset i) (score i).I := by
    rw [c.length, c.span]
    exact d.air
  have fee (t) (ht : t ∈ (score i).I) :
      ∀ k, JetBoundOn k 2 (budget i).geom⁻¹ (offset i t) univ ((budget i).P * incident i t) := by
    rw [c.span] at ht
    rw [c.geom, c.envelope]
    exact fun k => (d.fine ht k).weaken (by bank [c.incident_min ht])
  simp only [scan, Scan.pt, smul_zero, add_zero]
  refine ⟨ht, ?_, hs.per.per, hs.price, hs.mem, wh.reg.of_le (by per_order),
    .zero, wh.div, fun _ _ => coordDivergence_op.zero, fee, ?_, ?_⟩
  · dsimp only
    rw [abs_zero, c.viscosity]
    bank []
  · exact fun t ht _ _ => JetBoundAt.zero.weaken ((fee t ht 0).nonneg univ_nonempty)
  · exact fun _ _ _ _ => JetBoundAt.zero.weaken (Real.exp_pos _).le

lemma echo_ok {W ε} (r : Rail i W ε) :
    LayerGeneration.Echo (budget i) (score i) Λ 500
      (scan (score i) (Cloud.sky i) f g m n) (echo f g) ε := by
  refine ⟨?_, r.floor_echo c, r.ceil_echo c, ?_, ?_⟩
  · intro u hu
    simp only [echo, Scan.pt, smul_zero, add_zero]
    refine ⟨(h u hu).1, .zero, fun _ _ => coordDivergence_op.zero, ?_⟩
    intro t ht
    rw [c.envelope, ← c.incident_deep ht]
    exact fun _ _ _ => JetBoundAt.zero.weaken (by bank [c.deep_min ht])
  · intro u _ z
    simp only [scan, echo, Scan.pt, sub_self]
    exact fun _ _ => JetBoundAt.zero.weaken (pow_nonneg r.positive.le _)
  · intro u _ t ht
    rw [← c.incident_deep ht]
    simp only [scan, echo, Scan.pt, smul_zero, add_zero, Pi.zero_apply, sub_zero]
    exact ((ordinary ((d.fine (c.deep_sub ht) _).shrink short_le)).order (by decide)).weaken
      (by bank [r.min, c.deep_min ht])

lemma on_chord (cam : Camera (bills i)) (hr : cam.radius = dRad i) :
    OnChord (budget i) (score i) cam (scan (score i) (Cloud.sky i) f g m n) := by
  intro x hx
  simp only [scan, Scan.pt,
    Input.ambient, smul_zero, add_zero, add_sub_cancel]
  refine ⟨(h x hx).2.per, ?_, fun y hy hfar => ?_⟩
  · rw [c.span, c.length]
    exact d.sky.reg.mono c.page_sub
  · have out : (budget i).seat ≤ ‖y‖ :=
      le_trans (by rw [hr, c.seat]; bank []) hfar
    rw [(h x hx).2.quiet y hy out, norm_zero]
    exact (Real.exp_pos _).le

end

/-! ## Landing a general scan -/

variable {Λ : Carriers} {template : LayerGeneration.Design}
  {cam : Camera (bills i)}

section
variable {u : LayerGeneration.Input} (hu : u.OK (budget i) (score i) Λ 500 template)
  (c : Capital i)
include hu c

omit [Cloud] in
lemma ν_bounds : 0 < u.ν (budget i) ∧ u.ν (budget i) ≤ vpow (-1) i := by
  have hz := hu.ζ
  rw [c.viscosity] at hz
  rw [Input.ν, c.viscosity]
  have hh : |u.ζ| ≤ 1 / 2 := hz.trans (by bank [])
  constructor
  · exact mul_pos (by bank []) (by linarith only [abs_le.mp hh])
  · bank [hz]

lemma light (d : Day i) :
    LightAir i (action (budget i) (score i) u) (page i) := by
  refine ⟨fun _ _ => (ν_bounds hu c).2, ?_, ?_⟩
  · intro t _
    change |(1 : ℝ) - 1| ≤ _
    rw [sub_self, abs_zero]
    bank []
  · intro t ht
    have ts : t ∈ (score i).I := c.span.symm ▸ ht
    have jet := (hu.w_jet t ts 1).add ((hu.e_jet t ts).order (by decide))
    rw [c.envelope, c.geom] at jet
    change JetBoundOn _ _ _ ((score i).H t + u.w t + u.e t - _) _ _
    rw [show (score i).H t + u.w t + u.e t - Cloud.sky i t =
        u.w t + u.e t - offset i t by simp only [offset, Pi.sub_apply]; abel]
    have hs : 1 ≤ big 510 i := by bank []
    have inc := (c.incident_bounds ht).2
    exact ((((jet.sub (d.fine ht 1)).lower 1).scale hs).shrink (by bank [])).weaken
      (by bank [inc, c.incident_min ht])

end

section
variable {s : LayerGeneration.Scan} (hs : s.OK (budget i) (score i) Λ 500 template)
  (hon : OnChord (budget i) (score i) cam s) (c : Capital i)
include hs hon c

omit [Cloud] in
-- Laws along the chord from scan admissibility and smoothness.
lemma fits :
    Fits (budget i) (score i) s
      (action (budget i) (score i) s.base) (slope (budget i) s.tan) 0 (radius i) := by
  have reg x (hx : |x| ≤ 1) :
      (path (action (budget i) (score i) s.base) (slope (budget i) s.tan) 0 x).Reg
      (score i).L (score i).I := by
    rw [path_eq]
    exact ⟨.const _, .const 1, (hon x hx).2.1⟩
  -- Difference at 0 and 1 isolates the tangent.
  have a := reg 0 (by norm_num)
  have b := reg 1 (by norm_num)
  rw [path_zero] at a
  have m := (hon 0 (by norm_num)).1
  simp only [Scan.pt, zero_smul, add_zero] at m
  refine ⟨m, ?_, a, ?_, .zero, ?_, ?_⟩
  · simpa [Scan.pt] using ((hon 1 (by norm_num)).1.sub m)
  · simpa [path, add_comm] using
      (a.smul (-1) c.length_pos).add b c.length_pos
  · intro x hx
    rw [path_eq]
    have ok := hs x (hx.trans radius_le_one)
    exact visc_ofReal (ν_bounds ok c).1
  · intro x _ t _
    rw [path_eq]
    exact ⟨rfl, rfl, rfl⟩

variable [Almanac] [Stamped i]

lemma ready (d : Day i) (hr : cam.radius = dRad i) :
    Ready i s (action (budget i) (score i) s.base) (slope (budget i) s.tan) 0 := by
  refine ⟨fits hs hon c, ?_, ?_⟩
  · intro x hx
    rw [path_eq]
    exact light (hs x (hx.trans radius_le_one)) c d
  · intro x hx y hy hie
    rw [c.round (left_mem_Icc.mpr c.le_stop), halo, max_le_iff, min_le_iff] at hie
    have far : 1.60 * cam.radius ≤ ‖y‖ := by
      rw [hr, ← le_div_iff₀ (show 0 < dRad i by bank [])]
      rcases hie.2 with h | h <;> linarith only [h]
    have h := (hon x (hx.trans radius_le_one)).2.2 y (c.region_eq ▸ hy) far
    rw [c.viscosity, big, scalePower, ← Real.rpow_mul (Scale.pos i).le] at h
    exact h

-- Apply landing, and preserve the zero averages of curls.
lemma slip [KernelTheory] [SpeedTheory] [SpeedJetTheory] [PreserveCore]
    (d : Day i) (guard : Seawall i) (hr : cam.radius = dRad i) {C}
    (good : Viscous.Good C (budget i) (score i) 500 s) :
    LocalControl.Preparation.Slip (budget i) (score i) cam s C := by
  have rd := ready hs hon c d hr
  have tr := rd.transfer c good
  have lin := tr.quadratic.toLinearized
  have ht := c.length_time
  have hf := right_mem_Icc.mpr ht
  obtain ⟨dw, du, -⟩ := rd.initial_div c good
  have avg {m : R3 → R3} (hm : SpatiallyPeriodic ∞ (score i).L m) :
    perAvg (score i).L (curl m) = 0 := by
    rw [perAvg, IsDiffOp.integral_perBox curl_op c.length_pos
      (hm.smooth.of_le (by decide)) hm.per, smul_zero]
  refine ⟨rd.scan_tail c good guard hr, ?_, ?_, lin.toSol.canonical ht tr.initial hf, ?_⟩
  · rw [(lin.closed ht dw).avg _ hf, tr.initial]
    exact avg rd.fits.mem
  · rw [(lin.closed₁ ht dw du).avg _ hf, tr.initial₁]
    exact avg rd.fits.tangent
  · intro hm hz hw
    have zero : slope (budget i) s.tan = 0 := by
      apply Load.ext <;> simp [slope, hz, hw]
      rfl
    rw [zero] at lin
    exact linearized_unique ht lin (lin.toSol.zero_linearized ht) (tr.initial₁.trans hm) hf

end

/-- The preparation hall is open. -/
public theorem hall [Almanac] [Stamped i] [KernelTheory] [SpeedTheory]
    [SpeedJetTheory] [PreserveCore] (c : Capital i) (d : Day i) (guard : Seawall i)
    (cam : Camera (bills i)) (hr : cam.radius = dRad i) :
    Hall (budget i) (score i) cam (Cloud.sky i) := by
  have r : Rail i (vpow (p.S 969) i) (saving 968 i) :=
    ⟨by bank [], by bank [], by bank []⟩
  refine ⟨⟨_, r.limit, ?_⟩, fun ok hon => slip ok hon c d guard hr⟩
  intro _ _ _ _ _ _ h
  exact ⟨scan_ok c d h, on_chord c d h cam hr, echo_ok c d h r⟩

end Solo

end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes
