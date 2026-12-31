module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualLace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Illumination
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Ex

open Stabilization

/-!
# Quartic readings in the expanding chamber

Everything here takes place on an actual site, before any perturbations or
high-frequency limits. The tests use all stencils accessible by
'light from shrinking illumination': namely that the event is in the
emitter tube, and directions are sight directions, in the reverse
(shrinking) description of the chamber.

Each incoming leg enters the expanding chamber, giving a finite reading
of the phase variation `y`. We fix an entry gate in the collar (making
the readings definite, even when testing variations not assumed supported).
The dual reading `z` is from stress sent to the infinite future.
`Y`, `Z` are the vectors of signed combinations on a quartet while testing
fixed lists of fields.

`Lit` says these pairs determine bilinear forms. No other properties like
normalization, weights, or angular aperture sizes are needed.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab

open Set Filter MeasureTheory
open SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open Stabilization (Stencil)
open Stabilization.Branching.Cal (Farm Shell SiteCore)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

/-- Inner gate entry time on an incoming leg. -/
def entry (g : Met) (a : Sky) (r : ℝ) : ℝ :=
  Classical.epsilon fun t =>
    Through g {x | 0.126 ≤ radF (sp x)} a.t a.phase t ∧
      radF (sp (a.atTime g t).1) = r

def gate (u : U) (a : Sky) : ℝ :=
  entry (Ha.met u) a 0.12675

/-- Phase reading. -/
def y (u v : U) (a : Sky) : ℝ :=
  phase (Ha.met u) u.uncurry v.uncurry (Icc (gate u a) a.t) a

/-- Dual stress reading. -/
def z (u w : U) (a : Sky) : ℝ :=
  raytest (-1) (Ha.met u) u.uncurry w.uncurry (Ici a.t) a

/-- Spatially small emitter and reverse sight geometry. -/
structure Reaches (φ : Farm) (b : Shell) (a : Sky) : Prop where
  small : rad (sp a.1) < φ.rho
  sight : Cal.Sight φ b.rev (Cyl.revT a.1) (-a.2)

structure Eligible (φ : Farm) (b : Shell) (u : U) (s : Stencil) (h : Chord) : Prop where
  valid : h.Valid s (Ha.met u)
  reaches (i) : Reaches φ b (h.sky i)

variable {d : ℕ} (φ : Farm) (b : Shell) (u : U) (v w : Fin d → U)

def Y (h : Chord) : V d := fun j => h.sum (y u (v j))
def Z (h : Chord) : V d := fun j => h.sum (z u (w j))

def pairs (s : Stencil) : Set (V d × V d) :=
  {p | ∃ h, Eligible φ b u s h ∧ p = (Y u v h, Z u w h)}

def Lit : Prop :=
  ∀ s : Stencil, Tests (pairs φ b u v w s)

/-! ## Readings near eligible tests -/

/-- The reduced cell realizes chamber geometry throughout the core
(more than needed for the readings). -/
structure Matched [SiteCore] : Prop where
  header : ∃ r : ℝ, Cal.Header φ r b
  met : EqOn (Ha.met u) (Cyl.geP b.g) (sp ⁻¹' Ha.ke 0.196)

/-- Geometry through the collar and all the way into the chamber. -/
structure Transit (g : Met) (a : Sky) : Prop where
  high : 0.14 < radF (sp a.1)
  ne : a.2 ≠ 0
  entry_mem {r : ℝ} (hr : r ∈ Icc 0.126 0.14) :
    entry g a r ∈ Ico (entry g a 0.126) a.t
  hits {r : ℝ} (hr : r ∈ Icc 0.126 0.14) :
    radF (sp (a.atTime g (entry g a r)).1) = r
  through {t} (ht : entry g a 0.126 ≤ t) :
    Through g {x | 0.126 ≤ radF (sp x)} a.t a.phase t
  le {t r} (ht : entry g a 0.126 ≤ t) (hr : r ∈ Icc 0.126 0.14) :
    radF (sp (a.atTime g t).1) ≤ r ↔ t ≤ entry g a r
  lt {t r} (ht : entry g a 0.126 ≤ t) (hr : r ∈ Icc 0.126 0.14) :
    radF (sp (a.atTime g t).1) < r ↔ t < entry g a r

def cutZ (u w' : U) (T : ℝ) (a : Sky) : ℝ :=
  raytest (-1) (Ha.met u) u.uncurry w'.uncurry (Icc a.t T) a

class API [SiteCore] : Prop where
  around {φ b u a} : Matched φ b u → Reaches φ b a →
    ∀ᶠ a' in 𝓝 a, Reaches φ b a'
  transit {φ b u a} : Matched φ b u → Reaches φ b a → Transit (Ha.met u) a
  entry_continuous {φ b u a} : Matched φ b u → Reaches φ b a →
    ∀ r ∈ Icc (0.126 : ℝ) 0.14, ContinuousAt (fun e => entry (Ha.met u) e r) a
  y_continuous {φ b u a} {v : U} : Matched φ b u → Reaches φ b a →
    Continuous v.uncurry → ContinuousAt (y u v) a
  z_continuous {φ b u a} {w : U} : Matched φ b u → Reaches φ b a →
    Continuous w.uncurry → Function.Periodic w b.P → ContinuousAt (z u w) a
  z_tail {φ b u a} {w : U} : Matched φ b u → Reaches φ b a →
    Continuous w.uncurry → Function.Periodic w b.P →
    ∃ C : ℝ, ∀ᶠ e : Sky in 𝓝 a, ∀ T, e.t ≤ T →
      |cutZ u w T e - z u w e| ≤ C * Real.exp (-T)
  /-- Transporting joint illumination.

  This turns the illumination result around, with hypotheses
  decoupled from the particular modes used in either orientation.
  Gauge threads `lace` can reorder and mix the rows arbitrarily.
  Besides lacing, we assume the shrink-clock dual modes vanish ahead
  of the sheet: this justifies the free exit cutoffs of the shrinking
  illumination. -/
  transfer {d : ℕ} {φ : Farm} {b : Shell} {u v : U} {yW zW yE zE : Fin d → U}
    (east : Matched φ b v)
    (west : EqOn (Ha.met u) b.rev.i (sp ⁻¹' Ha.ki))
    (lace : Stabilization.Reflection.Laced b.P u v yW zW yE zE)
    (dark : ∀ i x, sp x ∈ Ha.ki → 0 < b.rev.sheet.gap x → (zW i).uncurry x = 0)
    (lit : Pigment.Lit φ b.rev u yW zW) : Lit φ b v yE zE

namespace Matched

export API (around transit entry_continuous y_continuous z_continuous z_tail)

end Matched

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Ex
