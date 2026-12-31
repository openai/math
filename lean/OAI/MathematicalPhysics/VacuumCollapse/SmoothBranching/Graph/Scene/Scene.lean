module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.StationNS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient.Ambient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEShift

/-!
# Geometry at the tangent station

This is the limiting geometry for the graph construction (Ai) in
the expanding chamber in the pin case. We ask for a periodic null
graph with the dynamics, contact rates, saddle-node sign, and
finite-past property as in Ac1.1. We do not need the forward bridge
as a separate hypothesis for this construction.

* We use a bit of room behind the rim: finite past in the annulus
  starting at some positive `inner < rim`. In matching coordinates,
  take the rim past the inner edge within the overlap.
* `g` is the normalized metric. Like the auxiliary fields it is
  extended everywhere (e.g. periodic in space too); geometric
  conditions refer to this annulus.
* The angular generator velocity is `b` (extended to ambient space
  as `B`). Contact rate along a generator is the scalar `a`; the
  periodic orbit integrals at the two poles are 0 at the source,
  −χ P at the sink. Indeed in radial height, to first order, this
  is the multiplier rate by linearizing the support function.
* `k` is a regularity order desired from the construction. Here we
  allocate `k+4` for bunching: i.e. absolute sink tangent rates
  less than χ/(k+4), in the formulation with powers of the derivative
  in `StationNS`. And we assume regularity `k+10`.
* We take saddle-node data in the form of the ribbon of `Aj.Defs`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set World SphereField
open scoped Matrix.Norms.Elementwise ContDiff

structure Scene where
  P : ℝ
  g : V 4 → Mat 4 4
  Γ : RadGraph
  src : V 3
  sink : V 3
  χ : ℝ

namespace Scene

variable (s : Scene)

def band (inner : ℝ) : Set (V 4) :=
  {p | rad (sp p) ∈ Icc inner stop}

def b (q : ℝ × V 3) : V 3 :=
  angular s.g (s.Γ.jet q)

def B : ℝ × V 3 → V 3 :=
  HJ.Ambient.B s.b

def a (q : ℝ × V 3) : ℝ :=
  alpha s.g (s.Γ.jet q)

def pin (t : ℝ) : V 3 := φ s.B (t, s.src)

def sinkPath (t : ℝ) : V 3 := φ s.B (t, s.sink)

def pinPt (t : ℝ) : V 4 := s.Γ.pt (t, s.pin t)

def sinkPt (t : ℝ) : V 4 := s.Γ.pt (t, s.sinkPath t)

def model (radius : ℝ) : NSModel :=
  ⟨s.Γ, s.B, s.src, s.sink, radius⟩

/-- Station hypotheses without the global finite-past condition. -/
structure Local (k : ℕ) : Prop where
  k_pos : 1 ≤ k
  P_pos : 0 < s.P
  g_period : Function.Periodic s.g (tx s.P 0)
  g_cd : ContDiff ℝ (k + 10 : ℕ) s.g
  sliced : ∀ p, Sliced (s.g p)
  Γ_period : Function.Periodic s.Γ.r (s.P, 0)
  Γ_cd : ContDiff ℝ (k + 10 : ℕ) s.Γ.r
  bounds : ∀ q, rad q.2 = 1 → s.Γ.r q ∈ Ioo rim stop
  null : ∀ q, rad q.2 = 1 → speed s.g (s.Γ.jet q) = 0
  /-- Assumes only the dynamics part; we derive the structural
  hypotheses (`NS.Periodic`) separately. -/
  dyn : NS.Periodic s.B s.P → NS.Dynamics s.B s.P s.src s.sink (k + 4) s.χ
  int_src : (∫ t in (0 : ℝ)..s.P, s.a (t, s.pin t)) = 0
  int_sink : (∫ t in (0 : ℝ)..s.P, s.a (t, s.sinkPath t)) = -s.χ * s.P
  ribbon : Aj.HasRibbon (k + 5) s.P (speed s.g) s.Γ.r s.pin

/-- Tangent station hypotheses for constructing a graph of order `k`. -/
structure Valid (k : ℕ) (inner : ℝ) : Prop extends Local s k where
  inner_mem : inner ∈ Ioo 0 rim
  finitePast : ∀ p ∈ band inner, s.Γ.gap p < 0 → ∃ T,
    ∀ q, (Lor.ofSlice s.g).Causal (band inner) q p → T ≤ q 0

lemma pin_zero : s.pin 0 = s.src := SphereField.φ_zero _ _

lemma sinkPath_zero : s.sinkPath 0 = s.sink := SphereField.φ_zero _ _

variable {q : ℝ × V 3}

lemma B_eq (hq : rad q.2 = 1) : s.B q = s.b q :=
  HJ.Ambient.B_eq hq

variable {s} {k : ℕ} {inner : ℝ}

namespace Valid

variable (h : s.Valid k inner)

include h

lemma chamber_sub : chamber univ ⊆ band inner :=
  fun _ hp => ⟨h.inner_mem.2.le.trans hp.2.1, hp.2.2⟩

lemma finitePast_rim : s.Γ.FinitePast s.g univ := by
  intro p hp hg
  obtain ⟨T, hT⟩ := h.finitePast p (h.chamber_sub hp) hg
  exact ⟨T, fun q hc => hT q (hc.mono h.chamber_sub)⟩

end Valid

namespace Local

variable (h : s.Local k)

private lemma step (k : ℕ) : ((k + 9 : ℕ) : ℕ∞ω) + 1 ≤ (k + 10 : ℕ) := by
  exact_mod_cast (Nat.le_refl (k + 10))

private lemma step₀ (k : ℕ) : ((k + 9 : ℕ) : ℕ∞ω) ≤ (k + 10 : ℕ) := by
  exact_mod_cast (Nat.le_succ _)

private lemma ceiling (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private lemma one (k : ℕ) : (1 : ℕ∞ω) ≤ (k + 9 : ℕ) := by
  exact_mod_cast Nat.succ_pos _

private lemma ne (hq : rad q.2 = 1) : q.2 ≠ 0 :=
  rad_pos_iff.mp (hq.symm ▸ zero_lt_one)

include h

lemma pos (q) (hq : rad q.2 = 1) : 0 < s.Γ.r q :=
  rim_pos.trans (h.bounds q hq).1

lemma reg : s.Γ.Reg 1 univ :=
  ⟨fun {t x} _ => h.pos (t, x),
    fun _ _ => (h.Γ_cd.of_le ((one k).trans (step₀ k))).contDiffAt⟩

lemma b_period : Function.Periodic s.b (s.P, 0) := by
  intro q
  rw [b, jet_shift h.Γ_period, angular_shift h.g_period]
  rfl

lemma a_period : Function.Periodic s.a (s.P, 0) := by
  intro q
  rw [a, jet_shift h.Γ_period, alpha_shift h.g_period]
  rfl

lemma B_period (t x) : s.B (t + s.P, x) = s.B (t, x) := by
  refine HJ.Ambient.B_period (fun t x _ => ?_) _ _
  simpa only [Prod.mk_add_mk, add_zero] using h.b_period (t, x)

variable [SpeedAPI]

lemma b_cd (q) (hq : rad q.2 = 1) : ContDiffAt ℝ (k + 9 : ℕ) s.b q :=
  (angular_cd (ceiling _) (ne hq) (h.pos q hq)
    (h.g_cd.of_le (step₀ k)).contDiffAt (h.sliced _) _).comp q
    (jet_cd h.Γ_cd.contDiffAt (step k))

lemma a_cd (q) (hq : rad q.2 = 1) : ContDiffAt ℝ (k + 9 : ℕ) s.a q :=
  (alpha_cd (ceiling _) (step k) (ne hq) (h.pos q hq)
    h.g_cd.contDiffAt (h.sliced _) _).comp q
    (jet_cd h.Γ_cd.contDiffAt (step k))

lemma B_cd : ContDiff ℝ (k + 9 : ℕ) s.B :=
  HJ.Ambient.contDiff_B (ceiling _) (fun t x => h.b_cd (t, x))

lemma outflow : s.Γ.Outflow s.g univ :=
  (outflow_iff (g := s.g) h.reg (fun _ _ _ => h.sliced _)).mpr fun q _ hx => (h.null q hx).le

lemma field : Good s.B (k + 9 : ℕ) univ where
  cd _ _ := h.B_cd.contDiffAt
  tangent {t x} _ hx := by
    rw [s.B_eq (q := (t, x)) hx]
    have e : angle x ⬝ᵥ s.b (t, x) = 0 := angular_tangent s.g (s.Γ.jet (t, x))
    rwa [angle_eq hx] at e
  one_le := one k
  le_infty := ceiling _
  interval := isPreconnected_univ
  zero_mem := mem_univ _

lemma dynamics : NS.Dynamics s.B s.P s.src s.sink (k + 4) s.χ :=
  h.dyn ⟨h.field.one, h.B_period, h.P_pos⟩

lemma rates : NS.Rates s.B s.P s.src s.sink s.χ s.a where
  period t x := by simpa only [Prod.mk_add_mk, add_zero] using h.a_period (t, x)
  cd t {x} hx := (h.a_cd (t, x) hx).of_le bot_le
  int_src := h.int_src
  int_sink := h.int_sink

lemma linearization : Aj.Linearization s.P (speed s.g) s.Γ.r s.B s.a := by
  have hk₂ : (2 : ℕ∞ω) ≤ (k + 10 : ℕ) := by exact_mod_cast (show 2 ≤ k + 10 by omega)
  have hk₃ : (3 : ℕ∞ω) ≤ (k + 10 : ℕ) := by exact_mod_cast (show 3 ≤ k + 10 by omega)
  have cd (q) (hq : rad q.2 = 1) : ContDiffAt ℝ 2 (speed s.g) (s.Γ.jet q) :=
    (speed_cd (ceiling _) (ne hq) (h.pos q hq) h.g_cd.contDiffAt (h.sliced _) _).of_le hk₂
  refine ⟨?_, h.Γ_period, cd, h.Γ_cd.of_le hk₃, h.null, ?_⟩
  · intro q y
    have e := speed_shift h.g_period (q, y)
    change speed s.g (q + (s.P, 0), y + 0) = _ at e
    rwa [add_zero] at e
  · intro q hq r j
    rw [s.B_eq hq]
    exact fderiv_speed (h.pos q hq) (h.sliced _)
      ((cd q hq).differentiableAt (by norm_num)) r j

lemma rad_pin (t) : rad (s.pin t) = 1 := h.field.rad_φ (mem_univ _) h.dynamics.rad_src

lemma rad_sinkPath (t) : rad (s.sinkPath t) = 1 := h.field.rad_φ (mem_univ _) h.dynamics.rad_sink

private lemma orbit_period {x} (hx : rad x = 1) (hp : φ s.B (s.P, x) = x) :
    Function.Periodic (fun t => φ s.B (t, x)) s.P := by
  intro t
  change φ s.B (t + s.P, x) = φ s.B (t, x)
  rw [← h.field.flow_φ (s := s.P) (mem_univ _) (mem_univ _) hx, hp]
  simpa only [zero_add, φ] using odeC_flow_periodic h.B_period 0 x t

lemma pin_period : Function.Periodic s.pin s.P :=
  h.orbit_period h.dynamics.rad_src h.dynamics.src_fixed

lemma sink_period : Function.Periodic s.sinkPath s.P :=
  h.orbit_period h.dynamics.rad_sink h.dynamics.sink_fixed

omit [SpeedAPI] in
lemma pt_shift {t x} (hx : rad x = 1) :
    s.Γ.pt (t + s.P, x) = s.Γ.pt (t, x) + tx s.P 0 := by
  have e : (t + s.P, x) = (t, x) + (s.P, 0) := by rw [Prod.mk_add_mk, add_zero]
  rw [← place_pt s.Γ (q := (t + s.P, x)) hx,
    ← place_pt s.Γ (q := (t, x)) hx, e, h.Γ_period, place_shift]

lemma pinPt_shift (t) : s.pinPt (t + s.P) = s.pinPt t + tx s.P 0 := by
  rw [pinPt, pinPt, h.pin_period, h.pt_shift (h.rad_pin _)]

lemma sinkPt_shift (t) : s.sinkPt (t + s.P) = s.sinkPt t + tx s.P 0 := by
  rw [sinkPt, sinkPt, h.sink_period, h.pt_shift (h.rad_sinkPath _)]

lemma pin_ne (t) : s.pin t ≠ s.sinkPath t := by
  have hs : label s.B (t, s.pin t) = s.src :=
    h.field.label_φ (mem_univ _) h.dynamics.rad_src
  have hk : label s.B (t, s.sinkPath t) = s.sink :=
    h.field.label_φ (mem_univ _) h.dynamics.rad_sink
  exact fun e => h.dynamics.ne (hs.symm.trans (e.symm ▸ hk))

lemma pinPt_ne (t) : s.pinPt t ≠ s.sinkPt t := by
  intro e
  unfold pinPt sinkPt at e
  have es := congrArg RadGraph.base e
  rw [h.reg.base_pt (mem_univ _) (h.rad_pin t),
    h.reg.base_pt (mem_univ _) (h.rad_sinkPath t)] at es
  exact h.pin_ne t (congrArg Prod.snd es)

lemma hasDerivAt_pin (t) : HasDerivAt s.pin (s.B (t, s.pin t)) t :=
  h.field.hasDerivAt_φ (mem_univ _) h.dynamics.rad_src

lemma hasDerivAt_sink (t) : HasDerivAt s.sinkPath (s.B (t, s.sinkPath t)) t :=
  h.field.hasDerivAt_φ (mem_univ _) h.dynamics.rad_sink

lemma gap_pinPt (t) : s.Γ.gap (s.pinPt t) = 0 :=
  h.reg.gap_pt (mem_univ _) (h.rad_pin t)

lemma gap_sinkPt (t) : s.Γ.gap (s.sinkPt t) = 0 :=
  h.reg.gap_pt (mem_univ _) (h.rad_sinkPath t)

end Local

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph
