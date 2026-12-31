module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra

/-!
# Jacobi columns: canonical lift

Compare ADS xlocal. This part of the Jacobi construction lifts the
metric columns (approximate Jacobi fields along the pump metric,
in overlapping long windows). Use the actual background phases —
no formal series needed in this step. Compare to the lifted free modes.

* `free`: canonical free modes in phase variables
* `column`: approximate Jacobi field along the pump
* `Lens`: estimates and geometric properties, including coherence
  of columns at different windows (the secular correction)

These are still "ungauged" in the sense that the action gauge
conditions are *not* yet imposed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped FastInstances.Euclidean
sb_fix_matrix

open CEFE Action
open Years Ultra Wave.WStable WGeo
open scoped Real ComplexConjugate

/-! ## Free columns -/

section
variable [SecMetric]

def free (i : Tone) (c : ℂ) : ESU → Phase :=
  Skin.disk.lin bg (castHue c i.light)

open Cartan in
/-- These are free waves, with the specified metric perturbation. -/
class FreeLift : Prop where
  smooth (i c) (p) (hp : p ∈ ESU.half) : ∀ᶠ q in 𝓝 p, CmAt ESU ∞ (free i c) q
  linear (i) (p) (hp : p ∈ ESU.half) : IsLinearMap ℝ (fun c => free i c p)
  variation (i c) : ∃ path, ∀ p ∈ ESU.half, Variation 0 path (free i c) p 0
  metric (i c) (p) (hp : p ∈ ESU.half) :
    solderVar 1 (legPart (free i c p).a) = framed (castHue c i.light) p
  shift (i c) (p) (hp : p ∈ ESU.half) (t : ℝ) :
    free i c (p.1 + t, p.2) = free i (modulation i (-t) * c) p
  flip (i : Tone) (c) (p) (hp : p ∈ ESU.half) :
    free i.flip c p = free i (conj c) p
  parity (i : Tone) (c) (p) (hp : p ∈ ESU.half) :
    pullPhase .inversion (free i c) p = i.parity • free i c p
  weyl (i : Tone) (c) (x : V 4) (hx : 0 ≤ defZ x) :
    let e := Skin.disk.jac x
    HasDerivAt (fun t : ℝ => Coord.weyl (bg + t • castHue c i.light) x)
      (defZ x • lowerR e (pull₂ e (free i c (ESU.stereo.symm x)).F)) 0

end

/-! ## Pump columns -/

variable [Request] [Design]

def center [Moment] (s : ℝ) : Prop := |s| ≤ M ^ (-1.002 : ℝ)

def window [Moment] (s : ℝ) : Set ESU := {p | p ∈ ESU.half ∧ |p.1 - s| ≤ d ^ (-2.5 : ℝ)}

variable [Scene] [Yard] [Lumen]

def column [UIdx] (s : ℝ) (i : Cal) (c : ℂ) : ESU → Phase :=
  Skin.disk.lin Yard.g (loupe.jade s i c)

variable [SecMetric] [Stage] [Dial] [Rack]

section
variable [UIdx]

/-- Estimates for one window and one column. -/
structure Focus (s : ℝ) (i : Cal) : Prop where
  smooth (c) (p) (hp : p ∈ window s) : ∀ᶠ q in 𝓝 p, CmAt ESU ∞ (column s i c) q
  linear (p) (hp : p ∈ window s) : IsLinearMap ℝ (fun c => column s i c p)
  variation (c) : ∃ path, ∀ p ∈ window s, ∃ r, Variation pump path (column s i c) p r ∧
    ‖r‖ ≤ M ^ (1.37 : ℝ) * ‖c‖
  metric (c) (p) (hp : p ∈ window s) :
    solderVar (pump p).solder (legPart (column s i c p).a) = framed (loupe.jade s i c) p
  flip (c) (p) (hp : p ∈ window s) :
    column s i.flip c p = column s i (conj c) p

  bound (c) (p) (hp : p ∈ window s) (w : List (Fin 4)) (hw : w.length ≤ 80) :
    ‖Ederivs w (column s i c) p‖ ≤ M ^ (-0.02 : ℝ) * ‖c‖
  diff (c) (p) (hp : p ∈ window s) (w : List (Fin 4)) (hw : w.length ≤ 80) :
    ‖Ederivs w (column s i c - free i.tone c) p‖ ≤ M ^ (0.455 : ℝ) * ‖c‖
  step (c) (p) (hp : p ∈ window s) (w : List (Fin 4)) (hw : w.length ≤ 80) :
    ‖Ederivs w (fun q => column s i c (q.1 + 2 * π, q.2) - column s i c q) p‖ ≤
      M ^ (0.88 : ℝ) * ‖c‖
  coherence (c) (p) (hp : p ∈ window s) (w : List (Fin 4)) (hw : w.length ≤ 80)
      (s') (hs' : center s') (hp' : p ∈ window s') :
    ‖Ederivs w (column s i c - column s' i c -
        (s' - s) • ∑ j : Cal, free j.tone (spool.rhs s (Tune.one i) j * c)) p‖ ≤
      M ^ (1.36 : ℝ) * ‖c‖

end

class Lens : Prop where
  free_bound : Ev (∀ (i : Cal) c, ∀ p ∈ ESU.half, ∀ w : List (Fin 4), w.length ≤ 80 →
    ‖Ederivs w (free i.tone c) p‖ ≤ M ^ (-0.02 : ℝ) * ‖c‖)
  focus : Ev (∀ s, center s → ∀ i : Cal, i.vol ≤ mid / 2 → Focus s i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo
