module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceScript
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Score
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.ChamberKinematics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESphereSmooth

/-!
# Composition

From the readout to the partner and cost laws. Also, more
detailed echo geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

section
namespace Law
open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

/-!
## Ricci on the limit horizon

Approach from the open pre side in actual windows; the cosmological
coefficient dies in the zoom.
-/

section
open SmoothBranching.World

variable {c : Core} {ρ : ℝ}

lemma tends_seam (ht : 0 < c.T) : Tendsto (seam c) atTop atBot :=
  tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ht)

lemma tends_unit (ht : 0 < c.T) (hr : 0 < ρ) : Tendsto (unit ρ c) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tends_seam ht).const_mul_atBot hr)

lemma win (n : ℕ) (p : V 4)
    (hv : Coord.ricci c.ge (p + tx (seam c n) 0) = c.lam • c.ge (p + tx (seam c n) 0)) :
    Coord.ricci (gWin ρ c n) p = c.lam • unit ρ c n ^ 2 • gWin ρ c n p := by
  have e : gWin ρ c n = (unit ρ c n ^ 2)⁻¹ • (fun q => c.ge (q + tx (seam c n) 0)) := by
    funext q
    rw [Pi.smul_apply, add_comm q]
    rfl
  have hu := (pow_pos (unit_pos ρ c n) 2).ne'
  rw [e, Coord.ricci_smul (inv_ne_zero hu), Coord.ricci_comp_add_right, hv, Pi.smul_apply,
    smul_inv_smul₀ hu]

namespace EView

variable {g : V 4 → Mat 4 4} {r : ℝ × V 3 → ℝ}
    (h : EView ρ c g r)
include h

-- Same continuity calculation as Launch.Repair.

lemma convergence (p : V 4) (hp : sp p ∈ annulus) :
    TendsCAt 0 atTop (fun n => Coord.ricci (gWin ρ c n)) (Coord.ricci g) p := by
  have hh := (h.metric p hp).riemannUp (k := 0) (by decide) (h.sliced p hp).toLorentz.det_ne
  exact .pi fun j => .pi fun u => .sum (s := Finset.univ) fun a _ =>
    (((hh.apply a).apply j).apply a).apply u

lemma ricci (ht : 0 < c.T) (hr : 0 < ρ) (hv : PreVacuum c)
    (q : ℝ × V 3) (hq : rad q.2 = 1) :
    Coord.ricci g (place q (r q)) = 0 := by
  have hb := h.room q hq
  have hp : sp (place q (r q)) ∈ annulus := by
    change rad _ ∈ Icc _ _
    rw [rad_place q (rim_pos.trans hb.1)]
    exact Ioo_subset_Icc_self hb
  have hx : q.2 ≠ 0 := rad_pos_iff.mp (hq.symm ▸ zero_lt_one)
  let R n := rWin c n q - unit ρ c n
  have hu := tends_unit ht hr
  have hR : Tendsto R atTop (𝓝 (r q)) := by
    simpa only [sub_zero] using ((h.radius q hq).tendsto_apply tendsto_const_nhds).sub hu
  have hd : Tendsto (fun n => place q (R n)) atTop (𝓝 (place q (r q))) :=
    (place_cd (k := 0) hx _).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hR)
  have e := (((hu.pow 2).smul ((h.metric _ hp).tendsto_apply hd)).const_smul c.lam)
  rw [zero_pow (by decide : 2 ≠ 0), zero_smul, smul_zero] at e
  refine tendsto_nhds_unique_of_eventuallyEq ((h.convergence _ hp).tendsto_apply hd) e ?_
  filter_upwards [hR.eventually (isOpen_Ioo.mem_nhds hb),
    (tends_seam ht).eventually (eventually_lt_atBot (-q.1))] with n hn htn
  apply win
  rw [← place_shift]
  have hz := rim_pos.trans hn.1
  apply hv
  · exact (add_lt_add_right htn q.1).trans_eq (add_neg_cancel _)
  · rw [rad_place _ hz]; exact hn
  · rw [RadGraph.gap, rad_place _ hz, base_place _ hz, add_comm q, Prod.mk_add_mk, zero_add]
    exact sub_neg.mpr (sub_lt_self _ (unit_pos ..))
    change rad (q.2 + 0) = 1
    rwa [add_zero]

end EView
end

/-!
## A horizon at the limit

Equip the limit ticker with its canonical ruling and record the
transformation under an echo.
-/

namespace Ticker

open SmoothBranching.SphereField

def graph (a : Ticker) : Horizon where
  r := a.r
  flow := φ a.field
  label := label a.field
  star := angle 0

variable {a : Ticker} {x : V 3}

lemma flow (t : ℝ) (hx : rad x = 1) : a.graph.flow (t,x) = a.go 0 t x := by
  rw [go, angle_eq hx]
  rfl

namespace Regular

variable [SpeedAPI] (h : a.Regular)
include h

lemma basic (hr : ∀ t x, rad x = 1 → a.r (t,x) ∈ Ioo World.rim World.stop) :
    a.graph.Basic 3 univ where
  reg := h.reg.of_le (by decide)
  lower _ hx := (hr _ _ hx).1
  upper _ hx := (hr _ _ hx).2
  rad_star := rad_angle 0
  cd_flow := h.good.cd_φ
  cd_label := h.good.cd_label
  rad_flow := h.good.rad_φ
  rad_label := h.good.rad_label
  label_flow := h.good.label_φ
  flow_label := h.good.φ_label
  zero _ := φ_zero ..

lemma shift {w : ℝ} (hw : a.Window w a) (t : ℝ) (hx : rad x = 1) :
    a.graph.flow (t+w,x) = a.graph.flow (t,a.graph.flow (w,x)) := by
  have hy : rad (a.graph.flow (w,x)) = 1 := h.good.rad_φ (mem_univ _) hx
  rw [flow t hy, hw.go, add_zero, add_comm t, go, angle_eq hy]
  exact (h.good.flow_φ (mem_univ _) (mem_univ _) hx).symm

lemma null (hz : ∀ q, rad q.2 = 1 → a.defect q = 0) :
    a.graph.Null a.g univ where
  outflow := (outflow_iff (h.reg.of_le (by decide)) (fun _ _ _ => h.sliced _)).mpr
    (fun q _ hx => (hz q hx).le)
  causal := by
    intro t x ht hx
    let q := (t,φ a.field (t,x))
    have hy : rad q.2 = 1 := h.good.rad_φ ht hx
    have hr := h.reg.pos ht hy
    suffices e : deriv (fun u => a.graph.cyl (u,x)) t = velocity a.g (a.jet q) by
      rw [e]
      exact (optimal_jet hy hr (h.sliced _)).causal
    rw [← lift_angular hy hr ((h.reg.cd ht hy).differentiableAt (by decide))
      (h.sliced _) (hz q hy)]
    exact (((h.reg.cd_pt ht hy).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (show HasDerivAt (fun u => (u,φ a.field (u,x))) (1,a.field q) t from
        (hasDerivAt_id t).prodMk (h.good.hasDerivAt_φ ht hx))).deriv

end Regular
end Ticker

/-!
## Echo of a performance

We re-normalize the metric to absorb the constant length shift in
the deep windows.
-/

namespace Score
open SmoothBranching.Extensions

variable {s : Score} {c : Core}

lemma Match.view (h : s.Match c) :
    ∃ v > (0:ℝ), EView s.ρ c (v • s.limit.g) s.limit.r := by
  obtain ⟨b,hb⟩ := h.deep
  have hv := pow_pos (Real.exp_pos b) 2
  refine ⟨_, hv, ?_, fun p _ => (hb.sliced p).smul hv,
    fun q hq => (hb.radius q hq).of_le (by decide), fun q => h.room q.1 q.2⟩
  have e : gWin s.ρ c = fun n p => Real.exp b ^ 2 • (s.window c b n).g p := by
    funext n p
    simp only [gWin, window, Coord.window, mul_pow, smul_smul, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
  rw [e]
  exact fun p _ => contDiffAt_const.tendsCAt.smul ((hb.metric p).of_le (by decide))

lemma scaled {g : V 4 → Mat 4 4} {H : Horizon} {v : ℝ}
    (h : H.Null g univ) (hv : 0 < v) : H.Null (v • g) univ where
  outflow := by
    intro p hp hz u
    rw [Pi.smul_apply, Cone.ofSlice_smul hv, Cone.scale_causal _ hv]
    exact fun hu => h.outflow hp hz hu
  causal ht hx := by
    rw [Pi.smul_apply, Cone.ofSlice_smul hv, Cone.scale_causal _ hv]
    exact h.causal ht hx

namespace Plays

variable [SpeedAPI] (h : s.Plays c)
include h

lemma defect (q : ℝ × V 3) (hq : rad q.2 = 1) : s.limit.defect q = 0 := by
  obtain ⟨t,x⟩ := q
  obtain ⟨b,hb⟩ := h.deep
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hb.toRegularLimit.defect _ hq).tendsto_apply tendsto_const_nhds) tendsto_const_nhds ?_
  filter_upwards [(tends_seam h.market.pos).eventually (eventually_le_atBot (-t))] with n hn
  rw [(translation _ _ _ _).defect]
  exact h.market.speed_zero ((add_le_add_left hn t).trans_eq (neg_add_cancel _)) hq

lemma echo (hpre : PreVacuum c) : ∃ g H, Echo s.ρ c g H := by
  obtain ⟨v,hv,hg⟩ := h.view
  have hr := h.regular
  refine ⟨_, s.limit.graph, {
    toEView := hg
    pos := h.rho
    time := h.market.pos
    horizon := hr.basic h.room
    null := scaled (hr.null h.defect) hv
    smooth := contDiff_const.smul (hr.cd.of_le (by decide))
    slice := fun p => (hr.sliced p).smul hv
    ricci := ?_
    scale := ?_
    height := ?_
    shift := ?_
    lip := ?_ }⟩
  · intro p hp
    have e : rad (sp p) = s.limit.r (RadGraph.base p) := sub_eq_zero.mp hp
    rw [← place_base p, e]
    exact hg.ricci h.market.pos h.rho hpre _ (rad_angle _)
  · intro p
    rw [h.time, Pi.smul_apply, Pi.smul_apply, h.metric, smul_comm]
  · intro t x _
    rw [h.time]
    simpa only [Prod.mk_add_mk, add_zero] using! h.radius (t,x)
  · rw [h.time]
    exact fun t _ hx => hr.shift h.period t hx
  · intro x y hx hy
    rw [Ticker.flow _ hx, Ticker.flow _ hy]
    exact h.bunching hx hy

end Plays
end Score

/-!
## Interpreting price as log frequency gain

Transport the conormal, using the exact height equation.
-/

section

open Chamber
open scoped Matrix

variable {ρ : ℝ} {c : Core} [SpeedAPI]

private lemma residual_zero (m : Market ρ c) (p : V 4) (ht : p 0 ≤ 0) (i : Fin 4) :
    pd i (speed c.ge ∘ c.h.toRadGraph.jet ∘ RadGraph.base) p = 0 := by
  let f := speed c.ge ∘ c.h.toRadGraph.jet ∘ RadGraph.base
  have hz : ∀ q, q 0 ≤ 0 → f q = 0 := fun q h => m.speed_zero h (rad_angle _)
  by_cases hd : DifferentiableAt ℝ f p
  · let v : V 4 := Pi.single i 1
    have hv : 0 ≤ v 0 := by by_cases h : 0 = i <;> simp [v, h]
    have dg : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
    have df : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    exact (uniqueDiffOn_Iic 0 0 self_mem_Iic).eq_deriv _
      (df.comp_hasDerivAt 0 dg).hasDerivWithinAt
      ((hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun t h => hz _ (add_nonpos ht (mul_nonpos_of_nonpos_of_nonneg h hv))) self_mem_Iic)
  · show fderiv ℝ f p _ = 0
    rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

lemma Market.soundings (m : Market ρ c) : Soundings c := by
  intro z hz x h
  let a (s : ℝ) := Real.exp (-price c 0 s z)
  let n := conormal c.h.toRadGraph
  refine ⟨fun s => a s • n (x s), fun t ht => ?_⟩
  let q := (t, c.h.flow (t, z))
  have hu : rad q.2 = 1 := m.horizon.rad_flow ht hz
  let v := velocity c.ge (c.h.toRadGraph.jet q)
  have dx : HasDerivAt x v t := by
    have d := ((cd_track m hz ht).differentiableAt one_ne_zero).hasDerivAt
    rwa [(speed_track m hz ht).2, Stage.vel, jet_track m hz ht] at d
  have dn : DifferentiableAt ℝ n (x t) :=
    (conormal_cd ((m.horizon.reg.cd_gap ht (sp_ne (track_mem m hz ht))).of_le (by decide)))
      |>.differentiableAt one_ne_zero
  obtain ⟨hn, hc, hv, he⟩ := hamilton_identity hu (m.horizon.reg.pos ht hu)
    ((m.horizon.reg.cd ht hu).of_le (by decide))
    ((m.reg _ ht).1.of_le (by decide)) (m.reg _ ht).2 (m.speed_zero ht hu)
  let C := (h (x t) *ᵥ n (x t)) 0
  let r := rate c t q.2
  change bil (h (x t)) (n (x t)) (n (x t)) = 0 at hn
  change 0 < C at hc
  change h (x t) *ᵥ n (x t) = C • v at hv
  simp_rw [residual_zero m (c.h.pt q) ht, add_zero] at he
  change ∀ i, fderiv ℝ n (x t) v i =
    -bil (pd i h (x t)) (n (x t)) (n (x t)) / (2 * C) + r * n (x t) i at he
  have da : HasDerivAt a (a t * -r) t := (m.price_deriv_zero ht hz).neg.exp
  have dk := da.smul (dn.hasFDerivAt.comp_hasDerivAt t dx)
  have hp : 0 < a t := Real.exp_pos _
  dsimp only
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, mul_pos hp hc, ?_, ?_, fun w => ?_⟩
  · rw [bil_smul_smul, hn, mul_zero]
  · change HasDerivAt x ((a t * C)⁻¹ • _ ) t
    rw [hv, smul_smul (a t), inv_smul_smul₀ (mul_pos hp hc).ne']
    exact dx
  · convert! dk using 1
    funext i
    rw [bil_smul_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, he, Function.comp_apply]
    change -(_ * _) / (2 * (a t * C)) = _
    field_simp
    ring
  · rw [smul_dotProduct, conormal_dot]; rfl

end

/-!
## Composing a payoff: proof

We can work in the nonvacuous case: the existence of even one
performance validates the limiting pattern.
-/

public theorem composer [SpeedAPI] : Composer where
  view h := by
    obtain ⟨_,_,hg⟩ := h.view
    exact ⟨_,_,hg⟩
  compose s hwin := by
    obtain ⟨Ω,hl,hg⟩ := hwin
    by_cases h : ∃ c, s.Plays c
    · obtain ⟨_,h₀⟩ := h
      obtain ⟨μ,τ,P,hτ,hw,hb,hcost⟩ := hl s.model h₀.pattern s.k h₀.k _ h₀.beta
      refine ⟨⟨s.beat, s.zone Ω, fun S => ⟨s.ρ,s.duration,s.decay,μ,τ,P,S⟩⟩, ?_⟩
      intro c h hv hd
      refine ⟨?_, fun _ => h₀.prize hw hb⟩
      refine ⟨Score.zone_open hg, h.nonpos, h.dense hg, fun _ => rfl, ?_⟩
      intro S hs
      exact {
        ρ_pos := h.rho
        T := h.time
        decay := h.decay
        fast := hd.fast
        τ_pos := hτ
        market := h.market
        soundings := h.market.soundings
        premium := h.premium
        cost := fun hA hm => hcost _ _ hA.isOpen
          (h.fits hg hA (fun x hx => hs ⟨hA.rad x hx, hm hx⟩))
        beacon := hd.beacon
        range := hd.range
        steep := hd.steep
        echo := h.echo hv
        partners := fun hz hm => h.partners hg hz (hs ⟨hz,hm⟩) }
    · exact ⟨Classical.ofNonempty, fun c hc => False.elim (h ⟨c,hc⟩)⟩

end Law
end

public section
namespace Assembly.Core

attribute [scoped instance] BlackHoleFormation.Law.composer

end Assembly.Core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
