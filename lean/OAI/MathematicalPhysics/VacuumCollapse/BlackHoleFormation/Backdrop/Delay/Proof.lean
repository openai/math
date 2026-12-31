module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriCylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay.Causal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay.Launch
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay.Shell
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Combining launch, shell connection and the causal bounds
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Backdrop.Delay
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open Kerr Optics Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Real (exp log)

namespace Launch
variable [Lor.PathTheory] [Cyl.API]
variable {d : Backdrop} {C δ H L : ℝ} (hd : Launch d C δ)
variable (hs : Shuttle d δ H) (hH : 0 < H) (hL : 21*C + H < L)
include hd hs hH hL

lemma sharp {P Q} (hp : P ∈ screen) (hq : Q ∈ screen)
    (hx : δ ≤ x P) (hr : 0 < d.h.gap P)
    (hk : d.K (P 0) - log (d.h.gap P) + L ≤ d.K (Q 0)) :
    d.cyl.Chron P Q := by
  have dec := hd.increment (sub_le_self (Q 0) hH.le)
  obtain ⟨R, hR, hc, ht, rx, rg⟩ := hd.from_horizon (T := Q 0 - H) hp hr hx
    (by rarith [dec.2, hL, hk])
  exact hd.stage.pushUp.right hc (hs _ hR _ hq rx rg (by rarith [ht]))

lemma access {P} (hp : P ∈ screen) (hx : 0 < x P) (hr : 0 < d.h.gap P) :
    ∃ T, ∀ Q ∈ screen, T ≤ Q 0 → d.cyl.Chron P Q := by
  obtain ⟨R, hR, hc, rx, rg⟩ := hd.from_infinity hp hr hx
  refine ⟨8 * (d.K (R 0) - log (d.h.gap R) + L), fun Q hq ht =>
    hd.stage.pushUp.right hc (hd.sharp hs hH hL hR hq rx rg ?_)⟩
  rarith [ht, (hd.increment hq.1).1, zero_K d]

end Launch

lemma exists_ready [HorizonAPI] [ScriAPI] : ∃ C, Ready C := by
  obtain ⟨C, hC, h⟩ := eventually_horizon
  refine ⟨C, hC, ?_, fun hi => ScriAPI.near hi⟩
  have t := tendsto_ε.const_mul C
  rw [mul_zero] at t
  filter_upwards [h, ScriAPI.regular,
      eventually_valid 40 (by rarith : (0:ℝ) < 1/1000),
      t.eventually (ge_mem_nhds (by rarith : (0:ℝ) < 1/100))]
    with d hr hs hv he
  exact ⟨hv, hC, he, hr, hs.1⟩

public theorem provider [Lor.PathTheory] [Cyl.API] [HorizonAPI] [ScriAPI] :
    DelayAPI where
  delay := by
    obtain ⟨C, r⟩ := exists_ready
    obtain ⟨δ, hδ, hla⟩ := r.launch
    obtain ⟨H, hH, hsh⟩ := r.shuttle hδ
    obtain ⟨B, _, hrt⟩ := r.rate
    refine Filter.Eventually.exists (f := atTop) ?_
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop B,
      eventually_ge_atTop (exp (4*C) * price B), eventually_gt_atTop (21*C + H),
      eventually_ge_atTop (6+C), late_est] with L hp hv he hl ha late
    filter_upwards [hla, hsh, hrt] with d hd sh rt
    have strong : Strong d C B L := ⟨rt, hv, he⟩
    exact {
      one_le := hp
      K_zero := zero_K d
      increment := hd.increment
      late := late hd.toSetup
      inside := strong.inside
      strict := strong.strict
      outside := strong.outside
      sharp := fun p q hx => hd.sharp sh hH hl p q (hd.depth_le.trans hx)
      access := hd.access sh hH hl
      D_zero := zero_D d
      bij_D := hd.bij
      causalOn_generator := hd.causalOn
      causal_generator := strong.causal_generator
      angular := strong.angular
      latitude := hd.latitude ha }

end Backdrop.Delay
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Backdrop.Delay.provider
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
