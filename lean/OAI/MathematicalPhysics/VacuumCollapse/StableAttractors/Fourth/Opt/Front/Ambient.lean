module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.FrameAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild.Mild
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Sweep.Sweep

/-!
# Ambient estimates for optical charting (interface)

The straight optical constructions take place in outer coordinates.
They are regular cylinder coordinates (for some macro arcs, including
in X), or comoving coordinates (for tails), always using a smooth
version of the host and of the alignment chart.

* Ray field estimates in these coordinates, for the front construction.
* Estimates for optical boxes with such outer coordinates. Starting
  with a straight chart (null sheets with generators in coordinate
  directions) with bounds on its dimensionless Jacobian, establish the
  required background estimates on cylinder, metric and auxiliary
  quantities through the chart. Includes the low prices required for
  unbroken long corridors.

In formulas, slot 0 in optical coordinates x is label, slot 1 is t
(cylinder time minus `lag`, except possibly in sweeps);
slot 0 in outer coordinates q and in cylinder coordinates is
cylinder time. Embedding:

```
    optical x -- Shape.q --> outer q -- place --> cylinder.
```

Transverse units:

* `ti` in outer coordinates;
* `T` in optical coordinates. Measure transverse offset in optical
  coordinates from a center, multiply by `χ` for "physical" Y
  (units as in outer coordinates).
* In long charts `χ = 1`; in quick ones `T = 1` while `χ`
  corresponds to `ti` frozen at time `lag`.

All three are 1 in regular cylinders. Likewise depths `d` (exponential
in time on tails), `N*d` (normalization of metric). Only in mild
sectors do we use `N` other than 1: there `N` is rim width and
`ti` includes `√N`.

Results in `AmbientAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K H rates rimWidth)
open scoped Accelerate
open Set Wedge Axial ER Kit

/-! ## Chart types and common prices -/

/-- Intended uses:
* macro crossing (including dummy)
* sweep (compact: in X, or finite distance to bend in interior)
* narrow tail (sweep)
* short through-crossing in mild region
* long wide corridor in mild region. -/
inductive Task
  | crossing | sweep | narrow | short | wide
  deriving DecidableEq

namespace Task

/-- Short charts (all orders even in sharp estimates). -/
def quick : Task → Bool
  | .crossing | .short => true
  | _ => false

def tail : Task → Bool
  | .narrow | .short | .wide => true
  | _ => false

def mild : Task → Bool
  | .short | .wide => true
  | _ => false

variable [Epoch] [Cur]

/-- Coarse cost for application. -/
def cost : Task → ℝ
  | .crossing => H.val ^ (10000 : ℝ)
  | .short => Mild.price
  | .wide => Mild.cost
  | _ => Bad.Loft.price

/-- Initial coarse loss. -/
def heavy (j : Task) : ℝ :=
  H.val ^ (if j.mild then Epoch.big 47_140_000 else 100)

end Task

variable [Epoch]

/-- Initial soft loss. -/
def light [Cur] (R : Region) : ℝ :=
  H.val ^ (if R = .interior then Epoch.tiny 70_500_000 else Epoch.tiny 22_000_000)

/-- Price requirements on a ledger. -/
structure Paid (R : Region) (j : Task) (B : Ledger) : Prop extends Lift.Fees B R where
  full : B.full = j.quick
  sharp : Ev (B.loss .sharp 0 = light R)
  coarse : Ev (B.loss .coarse 0 = j.heavy)

/-! ## Outer coordinates -/

namespace Task

variable [Cur] (j : Task) (a : ℝ)

/-- From outer coordinates into the cylinder. In the tail use `a`
as anchor for comoving scaling. -/
def place : X 4 → X 4 :=
  if j.tail then Ep.chartNiceOn Ep.tuned ∘ com Cyl.focus rates a else id

def d : ℝ → ℝ := if j.tail then depth rates a else 1

def N : ℝ := if j.mild then rimWidth else 1

def ti (t : ℝ) : X 2 :=
  if j.tail then
    fun i => Real.sqrt j.N * j.d a t ^ (0.5 - αs rates i)
  else 1

/-- Widths for the dimensionless metric. -/
def V (t : ℝ) : X 4 := X.cons 1 (X.cons j.N (j.ti a t))

def metric (R : Region) : X 4 → Mat 4 := pullMetric (j.place a) (tensor R.host)

/-- Ray field for evolving phase (spatial position and momentum),
using cylinder time as parameter. -/
def field (R : Region) (z : ℝ × Ray.Phase 3) : Ray.Phase 3 :=
  Ray.rhs (j.metric a R) 0 z.1 z.2

end Task

/-- Room in regular patches and at front depths, for taking stencils. -/
def Halo (R : Region) (j : Task) (a : ℋ ℝ) (q : ℋ (X 4)) : Prop :=
  ∀ y : ℋ (X 4), K.Negl (y - j.place a q) →
    Ev (y ∈ interior (Cyl.tube 1)) ∧
    (R = .interior →
      let z : ℋ (X 4) := Ep.chartInv y
      Ev (z ∈ interior ((Ep.drum 95).wedge ∩ (Ep.drum 95).punct)) ∧
      (Profile.bulk z ∨
        (Profile.front z ∧
          K.g.Dom ((Ep.drum 58).ρ z) (j.d a (q 0)) ∧
          K.g.Dom (j.d a (q 0)) ((Ep.drum 58).ρ z))))

/-- Depth decays; any growing width `N` is subpower relative to 1/depth. -/
def Deep (N d : ℋ ℝ) : Prop :=
  ∀ n : ℕ, Cv (d * N^n) 0

/-- Acceptable ambient location. -/
structure Permit (R : Region) (j : Task) (a : ℋ ℝ) (q : ℋ (X 4)) : Prop where
  depth : K.g.Dom (j.d a (q 0))⁻¹ j.heavy
  deep : j.tail → R = .interior ∧
    Deep j.N (j.d a (q 0)) ∧ ordinary.Dom (X.tail q) j.N
  stencil : ∃ r : ℋ ℝ, K.Mag 0 r ∧ Ev (0 < r) ∧
    ∀ u : ℋ (X 4), Ev (dist u q ≤ r) → Halo R j a u

/-! ## Estimates for ray flows -/

def weak : ℝ := 0.1 * αs rates 0

/-- High derivative cap in outer coordinates. For the long version the
sharp tier will need only fixed finite order, and uses ordinary widths. -/
def Task.cap [Cur] (j : Task) (a t : ℝ) : X 4 :=
  if j.quick then X.cons 1 (X.cons 1 (j.ti a t)⁻¹) else 1

def Task.phaseCap [Cur] (j : Task) (a t : ℝ) :
    Unit ⊕ (Fin 3 ⊕ Fin 3) → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (X.tail (j.cap a t)) (fun _ => 1))

section
variable (R : Region) (j : Task) (a : ℋ ℝ)

/-- Comoving ray bounds as well as regular ones. -/
structure Flowing (B : Ledger) (z : ℋ (ℝ × Ray.Phase 3)) : Prop where
  low : ordinary.Sym 64 (j.field a R) z 1 (j.d a z.1 ^ weak)
  angular :
    ordinary.Sym 64 (fun u => X.tail (j.field a R u).1)
      z 1 (j.d a z.1 ^ (0.8 : ℝ))
  field :
    B.Ink 60 100 (j.field a R) z (j.phaseCap a z.1) (j.d a z.1 ^ weak)
  wide :
    B.Ink 60 100 (fun u => X.tail (j.field a R u).1)
      z (j.phaseCap a z.1) (j.d a z.1 ^ (0.8 : ℝ))

end

/-! ## Shape of an optical chart -/

/-- A parametrization in outer coordinates. Includes both a service
domain and a (smaller) target for the optical charts. -/
structure Shape where
  /-- Map from optical coordinates to outer coordinates. -/
  q : X 4 → X 4
  dom : Set (X 4)
  target : Set (X 4)
  start : ℝ
  /-- Center transverse coordinate (for a ribbon: aim to match
  the through-ribbon ray with negligible errors at this `mid`). -/
  mid : X 2
  /-- Reference time for physical scale. -/
  mark : ℝ
  /-- Time shift. -/
  lag : ℝ
  deriving Inhabited

namespace Task

/-- Gauge for low host estimates: uniform on rays staying on
compact arcs (or in scaled tails). In a general macro crossing we
only need the subpower version. -/
def gauge (j : Task) := if j = .crossing then K.g else ordinary

variable [Cur] (j : Task) (a : ℝ) (s : Shape)

def y : X 4 → X 4 := j.place a ∘ s.q

def gain (x : X 4) : ℝ := j.d a (s.lag + x 1)

def depth (x : X 4) : ℝ := j.N * j.gain a s x

/-- Y weighting (to original angular units). -/
def χ : X 2 := if j.quick then j.ti a s.lag else 1

/-- Y box scales. -/
def T : ℝ → X 2 := if j.quick then 1 else fun t => j.ti a (s.lag + t)

def scales (x : X 4) : X 4 := X.cons 1 (X.cons 1 (j.T a s (x 1)))

def uc (x : X 4) : X 4 := (j.scales a s x)⁻¹

/-- Dimensionless Jacobian to outer coordinates. -/
def basis (x : X 4) : Mat 4 :=
  fun i k => jac s.q x i k * j.scales a s x k / j.V a (s.q x 0) i

/-- Either unframed box for a panel. -/
def box (R : Region) (g : TenF) : Box where
  dom := s.dom
  y := j.y a s
  inv := Function.invFunOn (j.y a s) s.dom
  g := g
  a := R.aux
  σ := factor R s.mark ∘ j.y a s
  depth := j.depth a s
  fr := 0

end Task

/-- Straight chart format before adjusting the actual box. Uses
`R.host` in place of `R.actual` for a dummy. -/
def panel (R : Region) (j : Task) [Cur] (a : ℝ) (B : Ledger)
    (s : Shape) (dummy : Bool) (ℓ Ω w : ℝ) : Warp.Panel where
  host := j.box a s R R.host
  act := j.box a s R (if dummy then R.host else R.actual)
  T := j.T a s
  χ := j.χ a s
  d := j.gain a s
  ℓ := ℓ
  Ω := Ω
  w := w
  mid := s.mid
  strong := ∅
  farCut := 0
  R := B.loss .sharp 980
  target := s.target
  start := s.start

/-- A null chart with straight generators. -/
structure Straight [Cur] (R : Region) (j : Task) (a : ℝ) (s : Shape) : Prop where
  open_dom : IsOpen s.dom
  smooth : COn ⊤ s.q s.dom
  injective : InjOn s.q s.dom
  clock (x) : x ∈ s.dom → j ≠ .sweep → s.q x 0 = s.lag + x 1
  future (x) : x ∈ s.dom → 0 < jac s.q x 0 1
  flat (x) : x ∈ s.dom →
    let g := pullMetric s.q (j.metric a R) x
    g 0 1 < 0 ∧ ∀ i : Fin 3, g 1 i.succ = 0

section
variable (j : Task) (a : ℋ ℝ) (s : ℋ Shape)

/-- Low and high bounds on the embedding, in dimensionless units
for the gradient (basis). The low bounds on columns 1,2,3 even
allow one label derivative (`Frame.oneU`). -/
structure Builds (B : Ledger) (x : ℋ (X 4)) : Prop where
  low :
    j.gauge.Sym 26 (j.basis a s) x (j.uc a s x) 1 tang
  more (i) (k : Fin 3) :
    j.gauge.Sym 26 (fun z => j.basis a s z i k.succ) x (j.uc a s x) 1 Frame.oneU
  tight : j.gauge.Dom (1 : ℋ ℝ) (j.basis a s x).det
  future : j.gauge.Dom (1 : ℋ ℝ) (jac s.q x 0 1)
  basis : B.Ink 35 500 (j.basis a s) x 1 1
  path (i) : B.Stroke 35 500 (fun z => s.q z i) x 1 (j.cap a (s.q x 0) i)⁻¹

  /-- Time growth allowed. -/
  growth : K.g.Dom (Real.exp |s.q x 0 - s.mark|) (j.heavy)
  quick : j = .short → ordinary.Dom (x 1) 1

end

/-- In a long wide corridor we allow a fixed low price determined
before choosing the depth. For this one case assume convergence
to the swap basis through the same derivatives as
in the low estimates. -/
def Settled (a : ℋ ℝ) (s : ℋ Shape) (x : ℋ (X 4)) : Prop :=
  let j := Task.wide
  let swap : Mat 4 := fun i k => if i = Equiv.swap 0 1 k then 1 else 0
  ∃ ε : ℋ ℝ, Cv ε 0 ∧
    ordinary.Sym 26 (fun z => j.basis a s z - swap) x (j.uc a s x) ε tang ∧
    ∀ i (k : Fin 3),
      ordinary.Sym 26 (fun z => (j.basis a s z - swap) i k.succ) x
        (j.uc a s x) ε Frame.oneU

/-- Extra estimate in a short mild chart: label column is small
in screen rows. -/
def Steep (a : ℋ ℝ) (s : ℋ Shape) (x : ℋ (X 4)) : Prop :=
  let j := Task.short
  ∀ i, ordinary.Sym 4 (fun z => j.basis a s z (screen i) 0) x 1
    (j.d a s.lag ^ (0.1 : ℝ)) tang

/-- Straight chart in an acceptable location. -/
structure Fits (R : Region) (j : Task) (a : ℋ ℝ) (s : ℋ Shape) (B : Ledger) : Prop where
  shape : Ev (Straight R j a s)
  place (x : ℋ (X 4)) : Ev (x ∈ s.dom) → Permit R j a (s.q x)
  builds (x : ℋ (X 4)) : Ev (x ∈ s.dom) → Builds j a s B x

/-! ## Estimates in a chart -/

section
variable (R : Region) (j : Task) (a : ℋ ℝ) (s : ℋ Shape)
    (B : Ledger) (p : ℋ Warp.Panel)

open Opt.Frame (m cut)

/-- Ambient bounds invoiced through a straight chart. -/
structure Charted : Prop where
  host : Ev (Frame.Bare p.host)
  act : Ev (Frame.Bare p.act)
  flat : Ev (∀ x ∈ p.dom, m p p.host 0 1 x < 0 ∧
    (∀ i : Fin 3, m p p.host 1 i.succ x = 0) ∧
    0 < cut p p.host x 0 0 ∧ 0 < (cut p p.host x).det ∧ 0 < p.host.J x 0 1)
  base (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    Sheaf.Base B p x ∧ Frame.Mild j.gauge p x
  path (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    B.Stroke 34 600 p.host.y x 1 1
  sigma (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    B.Ink 34 600 p.host.σ x 1 j.heavy ∧
    B.Ink 34 600 p.host.σ⁻¹ x 1 j.heavy
  lines : j.quick → R = .interior →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {z : ℋ ℝ} {h f : ℋ (X 4 → E)}, Profile z h f →
    ∀ x : ℋ (X 4), Ev (x ∈ p.dom) →
    K.g.Sym ⊤ (h ∘ p.host.y) x (fun _ => p.R) z

  fields : j = .short → ∀ k : List (Fin 4), k.length ≤ 2 →
    Mild.Mildly p.host (pds k p.host.g ∘ p.host.y) 1 ∧
    Mild.Mildly p.host (pds k p.host.a ∘ p.host.y) 1
  shift : j = .short →
    ∀ x : ℋ (X 4), Ev (x ∈ p.dom) → Steep a s x →
      ∀ i, i ≠ 1 → ordinary.Sym 4 (m p p.host 0 i) x 1
        (j.d a s.lag ^ (0.1 : ℝ)) tang

end

/-- Ambient field bounds, including on straight host charts. -/
structure Ambient (R : Region) (j : Task) (B : Ledger) : Prop where
  smooth : Ev (∀ a : ℝ, COn ⊤ (j.metric a R) Set.univ ∧
    (∀ q, Temporal (j.metric a R q)) ∧ ∀ q, j.place a q 0 = q 0)
  flows (a : ℋ ℝ) (z : ℋ (ℝ × Ray.Phase 3)) :
    Permit R j a (X.cons z.1 z.2.1) →
    ordinary.Dom z.2.2 1 → ordinary.Dom (1 : ℋ ℝ) ‖z.2.2‖ →
    (j.tail → Ev (z.2.2 0 < 0) ∧ ordinary.Dom (1 : ℋ ℝ) (z.2.2 0)) →
      Flowing R j a B z
  chart (a : ℋ ℝ) (s : ℋ Shape) (dummy : ℋ Bool) (ℓ Ω w : ℋ ℝ) :
    Fits R j a s B →
    Charted R j a s B (panel R j a B s dummy ℓ Ω w)

/-- Uniform low estimate after the graph adjustment, in the case
of long wide corridors. The hypothesis on `P` only concerns its
host box in addition to scales and the `Frame` input hypotheses. -/
def Budget (ps : List Rough.Probe) (B : Ledger) : Prop :=
  let R := Region.interior
  let j := Task.wide
  ∀ (a : ℋ ℝ) (s : ℋ Shape) (P : ℋ Frame.Pack),
    Fits R j a s B →
    Frame.Input K P 25 →
    Ev (P.host = { (j.box a s R R.host) with dom := s.target }) →
    Ev (P.T = j.T a s ∧ P.χ = j.χ a s) →
    ∀ x : ℋ (X 4), Ev (x ∈ P.dom) → Ev (x ∈ s.dom) → Settled a s x →
      Ev (Rough.LowAt ps (Frame.deck P).act (Frame.radius P) Mild.A x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front
