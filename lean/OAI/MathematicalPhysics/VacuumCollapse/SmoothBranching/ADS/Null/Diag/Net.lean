module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APILow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIEra

/-!
# Nets of ray segments

Compare ADS Xray on ray estimates, for both single rays and pairs.

A `Strand` is a weighted path. In application:

* Actual ray and C¹ weight of compact support
* Limited to a time interval of size `R`
* Cost = T norm of the weight, at scale `R`.

A finite list of strands is used to test functions of position
and angle. Its credit is its ℓ¹ cost. The motivating example is
a density obtained from two waves by frame analysis.

Here we define these, a dispersion condition, and the interactions
from ray kernels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action Front MeasureTheory

def patch (e : Event) : LocalScale := ⟨e.center, e.tile.R⟩

structure Strand where
  path : ℝ → Directions
  weight : ℝ → ℂ

abbrev Net := List Strand

def Strand.integral (w : Strand) (A : ESU → S2 → ℂ) : ℂ :=
  hintegral volume fun t => w.weight t * A (t, (w.path t).1) (w.path t).2

def Net.integral (n : Net) (A : ESU → S2 → ℂ) : ℂ :=
  (n.map fun w => w.integral A).sum

def Strand.cost (w : Strand) (e : Event) : ℝ :=
  T e.tile.R w.weight

def Net.credit (n : Net) (e : Event) : ℝ :=
  (n.map fun w => w.cost e).sum

structure Strand.Good (w : Strand) (e : Event) (flow : VFlow) : Prop where
  c1 : ContDiff ℝ 1 w.weight
  supp : Function.support w.weight ⊆ (patch e).time
  ray (t) (ht : t ∈ (patch e).time) :
    let p := w.path e.center.1
    let q := flow .pos e.center.1 t (p.1, p.2.val)
    w.path t = (q.1, sph.toSph q.2)

def Net.Good (n : Net) (e : Event) (flow : VFlow) : Prop :=
  ∀ w ∈ n, Strand.Good w e flow

/-! ## Entry from a wave pair -/

section Entry

variable [Period] [StagePt]

def labelPath (r : Rake) (l : r.Label) (t : ℝ) : Directions :=
  (r.pos t l.2.1 l.1, direction l.2.1 (r.freq t l.2.1 l.1))

def labelWeight (s : LocalScale) (r : Rake) (l : r.Label) (p q : ℝ)
    (ψ θ : Wave) (t : ℝ) : ℂ :=
  let σ := l.2.1
  let b := bandWeight p q σ t (r.pos t σ l.1) (r.freq t σ l.1)
  (s.cutoff t ^ 2 * b) •
    (r.coeff ψ t l * r.coeff θ t (l.1, -σ, l.2.2))

def entry [RakePt] (e : Event) (p q : ℝ) (ψ θ : Wave) : Net :=
  let r := (patch e).frame p
  (Finset.univ : Finset r.Label).toList.map fun l =>
    ⟨labelPath r l, labelWeight (patch e) r l p q ψ θ⟩

attribute [irreducible] entry

end Entry

variable [Request] [Design]

/-! ## Dispersion -/

def Strand.Hit [Moment] (w : Strand) (e : Event) (q : ℝ → S3) : Prop :=
  ∃ t ∈ (patch e).time,
    dist (w.path t).1 e.center.2 ≤ 0.001 * e.tile.R ∧
    dist (w.path t).1 (q t) ≤ e.tile.R * N ^ (-cross₂)

def Net.hits [Moment] (n : Net) (e : Event) (q : ℝ → S3) : Net := by
  classical
  exact n.filter (fun w => Strand.Hit w e q)

def Spread [Scene] (e : Hy Event) (n : Hy Net) (p : Hy ℝ) : Prop :=
  ∀ q : Hy (ℝ → S3), Ev ((patch e).Speed q cross₂) →
    (n.hits e q).credit e ≲[faint] p * N ^ (-cross₂ / 10^8)

/-! ## Interactions -/

variable [Moment] [Horizon] [KitPt] [StagePt] [RawKit] [TieSym]

def ask (e : Event) (n : Net) (v : RawField) : ℂ :=
  n.integral fun y a => e.current .actual y a v

def emit (e : Event) (n : Net) : RawField := fun j =>
  n.integral fun y a => e.response .actual y a j

def crossA (e : Event) (n : Net) (v : RawField) : ℂ :=
  n.integral fun y a => e.probe .actual y a v

def crossB (e : Event) (n : Net) (f : Event) (m : Net) : ℂ :=
  ask e n (emit f m)

def crossC (e : Event) (n : Net) (f : Event) (m : Net) : ℂ :=
  cbra (emit f m) (opK (emit e n))

attribute [irreducible] Net.integral

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
