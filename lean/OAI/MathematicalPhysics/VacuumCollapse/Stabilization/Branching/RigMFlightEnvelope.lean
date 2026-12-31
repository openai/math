module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVRenderCut
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.CoreFlight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo.API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

/-!
# Flight envelope on a site

Here we extract the flight estimates for pulse placement from
the site invariant. Cf. Mj2, Ml2, Xc3–4, Xh1. Flights go to both ends with
small exponential losses. Cone and emitter tests are made on the
comparison (fake) geometry.

See `Header.envelope` and `Header.probe_flights`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

section
namespace Rig.Flight
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Flight

open Set Filter Cal Branching.Cyl SmoothBranching.Cyl SmoothBranching.Geometry SmoothBranching.Bichar
open scoped Topology

/-- Normalized starts. Through the neck use the favorable sector. -/
structure TubeStart (φ : Farm) (h : Half) (x : V 4) (p : V 3) : Prop where
  tube : x ∈ Sector.tube φ.rho
  unit : rad p * rad x = 1
  sector : h = .future → 0 ≤ φ.ok (sp (toI x)) (-dir p)

/-- Recording cone, growth and uniqueness bounds.
The budget `B` works also with smaller latitude cuts
in the temporal band. -/
structure Envelope (φ : Farm) (r : ℝ) (f : Fabric) (B : ℝ) : Prop where
  cone {c b : ℝ} {h : Half} {x : V 4} {p : V 3} :
    c ∈ Icc (cutAll 0.182) (cutAll r) → B ≤ b →
    TubeStart φ h x p →
    Flight.Cone c b (rate φ.θ.S) (met f) h x p
  unique {c b : ℝ} {h : Half} {x y : V 4} {p u : V 3} :
    c ∈ Icc (cutAll 0.182) (cutAll r) → B ≤ b →
    TubeStart φ h x p → TubeStart φ h y u →
    Flight.Unique c b (met f) h x p y u

/-- A launch on the actual metric has forward exit and two inertial
tails (it enters and tracks the sheet to the past in each chamber).
Momentum need not be normalized. -/
structure Sails (s : Shell) (r : ℝ) (x : V 4) (p : V 3) : Prop where
  exit : Sector.Exit s.g r (x 0) (sp x, p)
  tail : ∃ t : ℝ, Sector.slice t ≤ x 0 ∧
    Through (met s.g) (Sector.stage r) (x 0) (sp x, p) (Sector.slice t) ∧
    let e := Sector.enter s.g t (x 0) (sp x, p)
    rad e.1 < 0.114 ∧ s.sheet.Approaches s.i t e
  other : ∀ᶠ t in atBot, Geo.through s.g (x,p) (Geo.slice true t) ∧
    let e := Geo.entry s.g (x,p) true t
    rad e.1 < 0.114 ∧ s.rev.sheet.Approaches s.rev.i t e

/-- Bounds available also on actual rays, including launches away from
the central tube. -/
structure Flights (φ : Farm) (s : Shell) (x : V 4) (p : V 3) (B : ℝ) : Prop where
  good {c b : ℝ} : c ∈ Icc (cutAll 0.182) (cutAll 0.203) → lat x ≤ c → B ≤ b →
    ∀ h : Half, Good c b (rate φ.θ.S) (met s.g) h x p

/-! ## The estimates -/

open SmoothBranching.Ultra

class EnvelopeAPI [SiteCore] : Prop where
  central {φ : Farm} {h : Half} {x : V 4} {p : V 3} :
    φ.Valid → x ∈ cavity φ.rho → rad p * rad x = 1 →
    (h = .future → |dir p 2| ≤ 0.9) →
    TubeStart φ h x p

  /-- Uniform cone geometry under strong moves. -/
  strong_envelope {φ : Farm} {r : ℝ} {s : Shell}
      {ι : Type} {l : Filter ι} {t : ι → Shell} :
    Header φ r s → StrongShell φ l t s →
    ∃ B ≥ 1, ∀ᶠ i in l, Envelope φ r (t i).f B

  /-- No returns in the central tube except within a short time.
  Here one can work with only farm parameters. -/
  uniform_short (φ : Farm) {ε : ℝ} :
    0 < ε →
      ∃ δ > 0, ∀ {r : ℝ} {t : Shell}, Header φ r t → Rig.Short ε δ (met t.f)

  /-- Actual flights, uniformly under perturbation of shell and launch. -/
  strong_flights {φ : Farm} {r : ℝ} {s : Shell}
      {ι : Type} {l : Filter ι} {t : ι → Shell}
      {x : V 4} {p : V 3} :
    Header φ r s → StrongShell φ l t s →
    Sails s r x p →
    ∃ B ≥ 1, ∃ u ∈ 𝓝 (x, dir p), ∀ᶠ i in l,
      ∀ x' p', (x', dir p') ∈ u → rad p' * rad x' = 1 →
        Flights φ (t i) x' p' B

  sails_sight {φ : Farm} {r : ℝ} {s : Shell} {z : V 4} {p : V 3} :
    Header φ r s → Sight φ s z p → Sails s r (ofI z) p
  sails_crossing {φ : Farm} {r : ℝ} {s : Shell} {z : V 4} {p : V 3} {t : ℝ} :
    Header φ r s → Sight φ s z p →
    Through s.i (Geometry.shell 0 Sector.R) (z 0) (sp z, p) t →
    let e := ray s.i (z 0) (sp z, p) t
    rad e.1 < 0.114 → Sails s r (ofI (tx t e.1)) e.2
  sails_dir {s : Shell} {r : ℝ} {x : V 4} {p : V 3} :
    Sails s r x (dir p) ↔ Sails s r x p

  /-- Adapter for gentle tail bounds. -/
  strong_high {φ : Farm} {r : ℝ} {s : Shell} {t : Hy Shell} :
    Header φ r s → StrongShell φ uf (@t) s →
    Sheet.High t.sheet t.i s.sheet s.i s.κ {z | rad (sp z) < 0.14}
  strong_high_f {φ : Farm} {r : ℝ} {s : Shell} {t : Hy Shell} :
    Header φ r s → StrongShell φ uf (@t) s →
    Sheet.High t.sheet t.fi s.sheet s.fi s.κ {z | rad (sp z) < 0.14}

export EnvelopeAPI (uniform_short sails_dir)

namespace TubeStart

export EnvelopeAPI (central)
end TubeStart

end Rig.Flight
end

namespace Cal.Header
open SmoothBranching

open Branching.Rig SmoothBranching.Rig Branching.Rig.Flight SmoothBranching.Rig.Flight Branching.Cyl SmoothBranching.Cyl
open scoped Topology

export Rig.Flight.EnvelopeAPI (strong_envelope strong_flights sails_sight sails_crossing
  strong_high strong_high_f)

variable [SiteCore] [EnvelopeAPI] {φ : Farm} {r : ℝ} {s : Shell}
    (h : Header φ r s)
include h

theorem envelope :
    ∃ B ≥ 1, Envelope φ r s.f B := by
  simpa using h.strong_envelope (l := pure ()) h.coated.strong_const

theorem probe_flights {x : V 4} {p : V 3} (hs : Sails s r x p) :
    ∃ B ≥ 1, ∃ u ∈ 𝓝 (x, dir p),
      ∀ x' p', (x', dir p') ∈ u → rad p' * rad x' = 1 → Flights φ s x' p' B := by
  simpa using h.strong_flights (l := pure ()) h.coated.strong_const hs

end Cal.Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
