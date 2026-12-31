module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasSite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest.Base

/-!
# Fitting the calibration

When preparing a path, we work with ordinary data and tolerances calling
for finite numbers of derivatives depending on the segment. We have a
continuous layout extending through the seams, whereas various knobs
and widths can be set once per segment. A fitting site may itself combine
two laser constructions (one per sibling color), for the connectors.
Hence we want to allow e.g. widths inherited from the preceding segment.
The calibration is done before setting frequency or age cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open Cyl Stab.Port
open scoped ContDiff

structure Calib where
  nodes : Cards Node
  wage : Cards ℝ
  D : ℕ → unitInterval → ℝ
  w : ℕ → ℝ
  knob : ℕ → ℝ
  tol : ℕ → ℝ

namespace Calib

/-- Background fields fit the raw data at one station. -/
structure Sim (k : ℕ) (a : Road) (m : Manifest) (n : ℕ) (t : unitInterval)
    (g : Fabric) (T : V 4 → V 4) (tol : ℝ) : Prop where
  echo_g : Echo (a.pitch n) g
  echo_T : Echo (a.pitch n) T
  cd_g : IsCd ↑(k+n : ℕ) g
  cd_T : IsCd ↑(k+n : ℕ) T
  approx_g : cdGauge (k+n) (g - a.raw n t) tol
  approx_T : cdGauge (k+n) (T - m.d n t) tol

/-- Also laser port data fit the layout (not considering widths). -/
structure Plain (k : ℕ) (a : Road) (m : Manifest) (n : ℕ) (t : unitInterval)
    (nodes : UnitID → Node) (wage : UnitID → ℝ) (tol : ℝ) (s : Site) : Prop where
  sim : Sim k a m n t s.g s.T tol
  ticks : s.ticks = a.pitch n
  height (b : Bool) : s.height b ≤ n+1
  echo : s.EchoFields
  node (i : UnitID) : s.has i → dist (s.node i) (nodes i) ≤ tol
  amplitude (i : UnitID) : s.has i → |s.amplitude i - wage i| ≤ tol

/-- Fits the calibration at this station. -/
structure Fits (c : Calib) (k : ℕ) (a : Road) (m : Manifest) (n : ℕ)
    (t : unitInterval) (s : Site) : Prop
    extends Plain k a m n t (c.nodes n t) (c.wage n t) (c.tol n) s where
  params (b : Bool) :
    ∃ v, (v = n ∨ v = n-1) ∧ ∀ i : UnitID, s.has i → i.sib = b →
      s.w i = c.w v ∧ s.width i = c.knob v

variable {k n : ℕ} {a : Road} {m : Manifest} {t : unitInterval}
    {g : Fabric} {T : V 4 → V 4}
    {nodes : UnitID → Node} {wage : UnitID → ℝ}
    {tol tol' : ℝ} {s : Site}

lemma Sim.mono (h : Sim k a m n t g T tol) (le : tol ≤ tol') :
    Sim k a m n t g T tol' :=
  { h with
    approx_g := ⟨h.approx_g.1, h.approx_g.2.trans le,
      fun hx => (h.approx_g.3 hx).trans le⟩
    approx_T := ⟨h.approx_T.1, h.approx_T.2.trans le,
      fun hx => (h.approx_T.3 hx).trans le⟩ }

lemma Plain.mono (h : Plain k a m n t nodes wage tol s) (le : tol ≤ tol') :
    Plain k a m n t nodes wage tol' s :=
  { h with
    sim := h.sim.mono le
    node := fun i hi => (h.node i hi).trans le
    amplitude := fun i hi => (h.amplitude i hi).trans le }

lemma Plain.active (h : Plain k a m n t nodes wage tol s) {i : UnitID} (hi : s.has i) :
    i.Active n :=
  Nat.lt_succ_iff.mp (lt_of_lt_of_le hi (h.height _))

lemma Plain.regular (h : Plain k a m n t nodes wage tol s)
    (hg : IsCd ∞ s.g) (hT : IsCd ∞ s.T) : s.Regular :=
  ⟨h.echo, h.ticks.symm ▸ a.schedule.two n,
   h.ticks.symm ▸ h.sim.echo_g, h.ticks.symm ▸ h.sim.echo_T, hg, hT⟩

end Calib

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
