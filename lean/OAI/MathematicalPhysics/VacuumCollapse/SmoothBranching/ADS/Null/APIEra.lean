module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieDyad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APICrossing

/-!
# Diagonal density and a ray model

Compare ADS Xray and Y Early.

* `densityPair` uses a frame analysis and weights the squared amplitudes by
  half the spatial frequency, with band cutoffs. We write it with the
  slots polarized, complex bilinearly; both half-wave components are
  included.
* The density is tested against functions of position and (unsigned)
  ray angle, at a given time.
* An `Era` is a model with a finite list of rays carrying time-dependent
  weights (`Flash`).
* `EraLaw` is a condition for density replacement: for appropriate tests,
  allow replacing the density by this model, up to a small error.

In defining a cheap model we include the same factor 1/2 in the
convention for weights; also think of them as including the inverse
of the small scale `m` relative to actual masses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra RM Years Action Front MeasureTheory

abbrev Directions := S3 × S2

structure Flash where
  path : ℝ → Directions
  energy : ℝ → ℝ

abbrev Era := List Flash

def Flash.cost (f : Flash) : ℝ :=
  lpNorm f.energy 2 volume + lpNorm (deriv f.energy) 2 volume

def Flash.Ray (f : Flash) (flow : VFlow) : Prop :=
  ∀ t u,
    let p := f.path t
    let q := flow .pos t u (p.1, p.2.val)
    f.path u = (q.1, sph.toSph q.2)

def Era.cost (e : Era) : ℝ := (e.map Flash.cost).sum

def Era.measure (e : Era) (t : ℝ) (A : Directions → ℂ) : ℂ :=
  (e.map fun f => f.energy t • A (f.path t)).sum

def Era.integral (e : Era) (K : ESU → S2 → ℂ) : ℂ :=
  (e.map fun f => ∫ t, f.energy t • K (t, (f.path t).1) (f.path t).2).sum

/-! ## Density with dyadic weights -/

/-- Angular label, the unit spatial covector, with the sign removed. -/
def direction (s : Sense) (ξ : V 3) : S2 :=
  sph.toSph (s.val • ξ)

section Density

variable [StagePt]

def bandWeight (p q : ℝ) (s : Sense) (t : ℝ) (x : S3) (ξ : V 3) : ℝ :=
  let g := solderMetric (bothSolder pump (t, x))
  let n := rad (rootCov g s ξ)
  rad ξ / 2 * bumpBand (n / p) * bumpBand (n / q)

/-- Density measurement for a pair of bands. -/
def densityPair [Period] (r : Rake) (p q : ℝ) (ψ θ : Wave)
    (t : ℝ) (A : Directions → ℂ) : ℂ :=
  ∑ l : r.Label,
    let s := l.2.1
    let x := r.pos t s l.1
    let ξ := r.freq t s l.1
    bandWeight p q s t x ξ •
      (r.coeff ψ t l * r.coeff θ t (l.1, -s, l.2.2) * A (x, direction s ξ))

end Density

structure Test (s : LocalScale) (A : Directions → ℂ) : Prop where
  bound (v) : ‖A v‖ ≤ 1
  lip (v w) : ‖A v - A w‖ ≤ dist v.1 w.1 / s.R + dist v.2 w.2
  supp (v) : A v ≠ 0 → dist v.1 s.c.2 ≤ 0.001 * s.R

variable [Request] [Design]

section Model

variable [Moment]

def hardDyads (G : ℝ) : Finset ℝ :=
  dyads.filter fun p => G * N ^ (-0.04 : ℝ) ≤ p ∧ p ≤ G

def hardPairs (G : ℝ) : Finset (ℝ × ℝ) :=
  ((hardDyads G) ×ˢ hardDyads G).filter fun z => z.1 ≤ 8 * z.2 ∧ z.2 ≤ 8 * z.1

def density [RakePt] [StagePt] (s : LocalScale) (G : ℝ) (ψ θ : Wave)
    (t : ℝ) (A : Directions → ℂ) : ℂ :=
  ∑ pq ∈ hardPairs G, densityPair (s.frame pq.1) pq.1 pq.2 ψ θ t A

structure Flash.Good (f : Flash) (flow : VFlow) : Prop where
  ray : f.Ray flow
  smooth : ContDiff ℝ 1 f.energy
  supp (t : ℝ) : f.energy t ≠ 0 → |t| ≤ Yperiod / 4

def Era.model (e : Era) (i : Pane) (t : ℝ) (A : Directions → ℂ) : ℂ :=
  (m * WideFn i t ^ 2) • e.measure (fold t) A

end Model

variable [Scene]

structure Cheap (era : Hy Era) (flow : Hy VFlow) : Prop where
  good : Ev (∀ f ∈ era, Flash.Good f flow)
  cost : Era.cost era ≲[faint] N ^ (100 * b)

variable [Pace] [Span] [Stage] [RakeData]

/-- The density model approximates a wave on visiting shells. -/
def EraLaw (i : HPane) (ψ : Hy Wave) (era : Hy Era) : Prop :=
  ∀ (s : Hy LocalScale), Visit i s →
    ∀ (G : Hy ℝ), Ev (0 < G) → (G ≐[faint] P (mark i)) →
      ∀ (t : Hy ℝ), Ev (t ∈ s.time) →
        ∀ (A : Hy (Directions → ℂ)), Ev (Test s A) →
          ‖density s G ψ ψ t A - Era.model era i t A‖ ≲[faint]
            m * N ^ (-1 / (c 5.5 : ℝ))

attribute [irreducible] density

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
