module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Phys
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Paralinear residuals of a cusp [V] F3.5–6

Given a cusp and a linear wave operator with the appropriate jet at
the focus, consider the result of applying the corresponding paradifferential
operator to the cusp. Although the multiplying coefficients need only
moderate regularity, the result has high spatial regularity.

We allow the cusp in aligned or Eulerian coordinates. All Fourier reads
are on the cube; the multiplying coefficients are expected to be spatially
periodic, the cusp supported inside the cube.

Results: ParaAPI and Song.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Cyl ER Torus Filter Topology

/-- Data for a cusp wave. -/
structure Chorus (c : Config) extends Conductor c where
  /-- Profile schedule for emission (period/step `L` given separately). -/
  profiles : Schedule
  /-- Wave coefficients, in chosen coordinates (`lab` given separately). -/
  A : Wave.LinearEq IdS

namespace Chorus
variable {c : Config}

/-- The wave, aligned. -/
def song (b : Chorus c) (L : ℝ) (x : X 4) : Ten ℝ :=
  b.amp (x 0) • cusp (b.metric (x 0)) (b.s (x 0)) b.v L b.profiles (x 0) (X.tail x)

/-- Switch to Eulerian if using a lab-coordinate operator. -/
def field (b : Chorus c) (lab : Bool) (L : ℝ) : TenF :=
  if lab then b.song L ∘ b.psi else b.song L

/-- Coefficients in aligned coordinates; these should match the aligned model
through order D at the reference focus. -/
def coeff (b : Chorus c) (lab : Bool) : Wave.LinearEq IdS :=
  if lab then Wave.LinearEq.align b.A b.phi else b.A

/-- Para residual on the cusp, in chosen coordinates. -/
def PS (b : Chorus c) (lab : Bool) (L : ℝ) (cover : ConeCover 3) (j : ℕ)
    (t : ℝ) : IdS → D 3 :=
  let u := b.field lab L
  fcrPi (Wave.slice (pds [0, 0] u) t) -
    (Wave.Mode.para cover j).acc (Wave.slice b.A t)
      (Wave.ofRealFields (Wave.slice u t) (Wave.slice (pd 0 u) t))

/-- Qualitative hypotheses for a family, at one parameter and time:

* near-critical setting;
* playing laws and agreement of spatial jets, locally in parameter and time;
* coefficients spatially periodic;
* high regularity for profiles (and rates), moderate regularity for everything else. -/
structure Score {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (lab : Bool) (L : ℝ) (b : P → Chorus c) (p : P) (t : ℝ) : Prop where
  close : |(b p).v.s - c.r| < 2
  clock : 0 < L
  exactness : ∀ᶠ q in 𝓝 (p, t),
    ((b q.1).toConductor.Plays q.2) ∧
    ((b q.1).toConductor.Matches ((b q.1).coeff lab) q.2) ∧
    Per (Wave.slice (b q.1).A q.2)
  cue : Cue (3 * c.r) (fun q => (b q).profiles) p
  rate : CAt (3 * c.r) (fun q => (b q).v) p
  slots : CAt (5 * c.D) (fun q => (b q.1).s q.2) (p, t)
  amp : CAt (5 * c.D) (fun q => (b q.1).amp q.2) (p, t)
  metric : CAt (5 * c.D) (fun q => (b q.1).toConductor.metric q.2) (p, t)
  coeff (x : X 3) :
    CAt (5 * c.D) (fun q => (b q.1).A q.2) (p, X.cons t x)

/-- Quantitative companion: a positive lower bound in gauge for `L`,
pose and center metric safe, profile support range `B` in a gauge annulus,
and unit-size bounds through the indicated regularity orders (size `S` for
profiles, `a` for scalar amplitude), with parameter costs and mask. -/
structure Bounds {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
    (G : Gauge) (lab : Bool) (L : ℋ ℝ) (b : ℋ (P → Chorus c)) (p : ℋ P) (t : ℋ ℝ)
    (B : ℋ (Set (X 3))) (cost : ℋ (ι → ℝ)) (M : Mask ι) (a S : ℋ ℝ) : Prop where
  score : Ev (Score lab L b p t)
  clock : G.Dom L⁻¹ 1
  pose : G.Safe {z | Pose.Valid z} ((b p).toConductor.pose t)
  temporal : G.Safe {g | Temporal (unpack g)} ((b p).toConductor.metric t)
  rate : G.Sym (3 * c.r) (fun q => (b q).v) p cost 1 M
  tight : Ev (Tight B)
  support : Ev (∀ᶠ q in 𝓝 p, ∀ i, tsupport ((b q).profiles i) ⊆ B)
  size : ∀ x : ℋ (X 3), Ev (x ∈ B) → G.Dom x 1
  off : ∀ x : ℋ (X 3), Ev (x ∈ B) → G.Dom ‖x‖⁻¹ 1
  profile : ∀ (i : ℋ ℤ) (x : ℋ (X 3)),
    G.Sym (3 * c.r) (fun q => (b q.1).profiles i q.2)
      (p, x) (Sum.elim cost (fun _ => 1)) S M.left
  slots : G.Sym (5 * c.D) (fun q => (b q.1).s q.2)
    (p, t) (Sum.elim cost (fun _ => 1)) 1 M.left
  amp : G.Sym (5 * c.D) (fun q => (b q.1).amp q.2)
    (p, t) (Sum.elim cost (fun _ => 1)) a M.left
  metric : G.Sym (5 * c.D) (fun q => (b q.1).toConductor.metric q.2)
    (p, t) (Sum.elim cost (fun _ => 1)) 1 M.left
  coeff (x : ℋ (X 3)) :
    G.Sym (5 * c.D) (fun q => (b q.1).A q.2)
      (p, X.cons t x) (Sum.elim cost (fun _ => 1)) 1 M.left

end Chorus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
