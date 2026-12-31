module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonSheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Bridge from lifted sheets to radial graphs and tangent stations

The invariant-sheet and pin hypotheses in calibration are phrased
using the ray flow, whereas some constructions (especially Ai,
Aj and Ak) use graph heights, the support function and
Hamilton–Jacobi. This file provides the common setup for a bridge
and states the consequences, in `BridgeAPI`.

* `extGraph`: extend the radius to all of angular ambient space.
* For a valid, positively facing sheet: the support speed is zero,
  graph generator flow agrees with sheet flow, and the integral of
  the contact rate in graph normalization matches the multiplier up
  to a facing-factor ratio.
* At a tangent pin: delivery of the tangent station hypotheses
  `Scene.Local`, including the saddle-node ribbon; also clamping,
  a consequence of the Aj gauge on the strict-pre side.
* In the strict rates case: one-sided spacelike barriers approaching
  the sheet, and clamping again.

Clamping: if one point is a strict amount pre,
all its past stays uniformly strictly pre. Signs/direction
reversed for the other chamber (`σ = -1`). This is used *before*
establishing finite lifetime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions

open _root_.Filter Set Bichar Graph World
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable (h : Sheet)

/-- Ambient extension, changed only off unit angles. -/
def extGraph : RadGraph := ⟨HJ.Ambient.ext h.radGraph.r⟩

variable (g : Met)

/-- Angular generator field of the graph, extended off unit angles. -/
def B : ℝ × V 3 → V 3 :=
  HJ.Ambient.B (fun q => angular g (h.extGraph.jet q))

/-- Instantaneous exponent in radial normalization. -/
def exponent (q : ℝ × V 3) : ℝ := alpha g (h.extGraph.jet q)

/-- The station used for the tangent graph construction. -/
def scene (P : ℝ) (src sink : ℝ → V 3) : Scene where
  P := P
  g := g
  Γ := h.extGraph
  src := src 0
  sink := sink 0
  χ := -Real.log (h.m g 0 (sink 0) P) / P

structure Front : Prop extends Valid h g where
  face (s x) : 0 < h.facing s x

/-- Clamping into the past in direction `σ`.
`x, y` are in chronological order if `σ = 1`, reversed if `σ = -1`
(non-strict causal relation). -/
def Clamp (σ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y,
    (σ = 1 → (Lor.ofSlice g).Causal univ x y) →
    (σ = -1 → (Lor.ofSlice g).Causal univ y x) →
    σ * h.gap y ≤ -ε → σ * h.gap x ≤ -δ

/-- One-sided barrier conclusions under strict rates. -/
structure Beads (P σ : ℝ) : Prop where
  clamp : h.Clamp g σ
  slope : ∃ L : ℝ × V 3 → ℝ, ContDiff ℝ 1 L ∧ Function.Periodic L (P, 0) ∧
    (∀ q, 0 < L q) ∧
    ∃ c < 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q : ℝ × V 3, rad q.2 = 1 →
      Aj.res (speed g) (fun x => h.extGraph.r x - σ * s * L x) q ≤ c * s
  smooth (ε : ℝ) (he : 0 < ε) : ∃ H : RadGraph,
    ContDiff ℝ ∞ H.r ∧ Function.Periodic H.r (P, 0) ∧ H.Reg ∞ univ ∧
    (∀ s x, rad x = 1 → σ * (h.r s x - H.r (s, x)) ∈ Ioo 0 ε) ∧
    (∀ p, H.gap p = 0 → Regular g p ∧ (Cone.ofSlice (g p)).temporal (grad H.gap p))

/-- Dynamics and rates needed with a tangent root, through power `j` at sink.
No determinant or spectral-radius convention needed. -/
structure PinFlow (P : ℝ) (src sink : ℝ → V 3) (j : ℕ) : Prop extends NS h g 1 src sink where
  src_period : Function.Periodic src P
  sink_period : Function.Periodic sink P
  decay : ∀ i ≤ j, DecayAt 1 (h.m g * h.a g ^ i) sink

variable {h g}
variable {P : ℝ} {q : ℝ × V 3} {k : ℕ∞ω}

lemma ext_radius (hq : rad q.2 = 1) : h.extGraph.r q = h.r q.1 q.2 :=
  HJ.Ambient.ext_eq hq

lemma ext_pt (hq : rad q.2 = 1) : h.extGraph.pt q = h.pt q.1 q.2 := by
  rw [pt_eq _ _ hq, RadGraph.pt, ext_radius hq]; rfl

lemma ext_gap (h : Sheet) : h.extGraph.gap = h.gap := by
  funext p
  rw [RadGraph.gap, ext_radius (q := RadGraph.base p) (rad_angle _)]
  rfl

lemma Reg.cd_ext (hr : h.Reg k) (hk : k ≤ ∞) : ContDiff ℝ k h.extGraph.r :=
  HJ.Ambient.contDiff_ext hk (fun t _ hx => (hr t hx).fst)

lemma Periodic.ext_period (hp : h.Periodic g P) : Function.Periodic h.extGraph.r (P, 0) := by
  rintro ⟨t, x⟩
  rw [Prod.mk_add_mk, add_zero]
  exact HJ.Ambient.ext_period (fun s y _ => congrArg (fun e : Sheet => e.r s y) hp.sheet) t x

open Graph.HJ.Ambient in
lemma tends_ext {ι : Type*} {l : Filter ι} {hi : ι → Sheet}
    (hk : k ≤ ∞)
    (tends : TendsCOn k l (fun i => (hi i).radGraph.r) h.radGraph.r
      {q | rad q.2 = 1}) :
    TendsCOn k l (fun i => (hi i).extGraph.r) h.extGraph.r univ := by
  intro q _
  by_cases hz : q.2 = 0
  · have ev : ∀ᶠ x in 𝓝 q, chi x.2 = 0 := continuousAt_snd.eventually (hz ▸ chi_zero_nhds)
    apply (tendsCAt_fixed (c := (0 : ℝ))).congr
    · exact (tendsto_snd.eventually ev).mono fun _ hx => (ext_zero hx).symm
    · exact ev.mono fun _ hx => (ext_zero hx).symm
  have cd : ContDiffAt ℝ k (fun x : ℝ × V 3 => (x.1, dir x.2)) q :=
    contDiffAt_fst.prodMk ((contDiffAt_dir hz).comp q contDiffAt_snd)
  have cc : ContDiffAt ℝ k (fun x : ℝ × V 3 => chi x.2) q :=
    ((contDiff_chi.of_le hk).comp contDiff_snd).contDiffAt
  exact cc.tendsCAt.smul (cd.tendsCAt.andThen (tends _ (rad_dir hz)))

namespace Valid

variable (v : Valid h g)
include v

lemma ext_reg : h.extGraph.Reg 2 univ where
  pos _ hx := by rw [ext_radius hx]; exact v.pos ..
  cd _ _ := (v.reg.cd_ext (by decide)).contDiffAt

lemma ext_regular (hq : rad q.2 = 1) : Regular g (h.extGraph.pt q) := by
  obtain ⟨f, d, i⟩ := v.lives q.1 q.2 q.1
  rw [ext_pt hq, pt, ← i]
  exact (d _ left_mem_uIcc).1.1

lemma ext_regular_near : h.extGraph.RegularNear g univ := by
  intro p _ hp
  have reg := v.ext_regular (q := RadGraph.base p) (rad_angle _)
  have e : h.extGraph.pt (RadGraph.base p) = p := RadGraph.proj_eq hp
  rw [e] at reg
  exact ⟨reg.cd.of_le (by decide), reg.sliced_near⟩

end Valid

class BridgeAPI : Prop where
  null {h : Sheet} {g} : Front h g →
    ∀ q : ℝ × V 3, rad q.2 = 1 → speed g (h.extGraph.jet q) = 0

  outflow {h : Sheet} {g} : Front h g →
    h.extGraph.Outflow g univ

  field {h : Sheet} {g} : Front h g →
    SphereField.Good (h.B g) 1 univ

  step_flow {h : Sheet} {g} : Front h g →
    ∀ s x t, h.step g s x t = (odeC (h.B g)).flow s (angle x) t

  step_jac {h : Sheet} {g} : Front h g →
    ∀ s x t, rad x = 1 → h.jac g s x t = Graph.NS.jacStep (h.B g) s t x

  rate {h : Sheet} {g} : Front h g →
    ∀ s x t, Real.exp (∫ u in s..t, h.exponent g (u, h.step g s x u)) *
      h.facing t (h.step g s x t) = h.m g s x t * h.facing s x

  beads {h : Sheet} {g P σ} : Front h g → h.Periodic g P →
    σ = 1 ∨ σ = -1 → Decay σ (h.m g) → Beads h g P σ

  clamp_pin {h : Sheet} {g P K src sink} : Front h g → h.Periodic g P →
    h.Reg 6 → (∀ s x, ContDiffAt ℝ 6 g (h.pt s x)) →
    h.PinFlow g P src sink 1 →
    Pin.Tangency g P K (h.phase 0 (src 0)) →
    h.Clamp g 1

  scene_local {h : Sheet} {g P K src sink} {k : ℕ} :
    Front h g → h.Periodic g P →
    1 ≤ k → h.Reg (k + 10 : ℕ) → ContDiff ℝ (k + 10 : ℕ) g → (∀ p, Sliced (g p)) →
    (∀ s x, h.r s x ∈ Ioo rim stop) →
    h.PinFlow g P src sink (k + 4) →
    Pin.Tangency g P K (h.phase 0 (src 0)) →
    (h.scene g P src sink).Local k ∧
    (h.scene g P src sink).pin = src ∧
    (h.scene g P src sink).sinkPath = sink

namespace Front
export BridgeAPI (null outflow field step_flow step_jac rate beads clamp_pin scene_local)
end Front

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
