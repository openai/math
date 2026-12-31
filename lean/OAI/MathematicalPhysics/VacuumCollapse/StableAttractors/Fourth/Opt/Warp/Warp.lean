module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Frame

/-!
# Exact optical graph construction (interface)

The input is a host optical chart; we have two boxes (frames needn't be set)
whose embedding `y`, depth, auxiliary fields are exactly the same. The
normalized metric of the host chart has the form required of our straight
host boxes; but of course the actual one at this point need not be null in
the t direction. We require envelope estimates à la EOpt.3.

Adjust the label by solving a Hamilton--Jacobi equation, wiping out
the Schur complement exactly. The analysis region for this is larger
than the requested target. We obtain input for `Frame` on the target.

Besides the sharp-cost estimates here, in the long case we will also
need a rough invoice through *all* orders. For that one may assume
further symbol bounds of each order, with amplitudes and derivative
caps on a crude price scale.

See `WarpAPI` for the theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp

set_option autoImplicit false

@[expose] public section
noncomputable section

open Opt.Frame Rough ER Axial

/-- Raw data. Service domain `dom`; requested target subdomain and
starting time for the graph construction. -/
structure Panel extends Pack where
  target : Set (X 4)
  start : ℝ
  deriving Inhabited

instance : Coe Panel Pack := ⟨Panel.toPack⟩

/-- Envelope derivative cap. `p.R` is both a rate loss here and
an amplitude and core-width loss below. The output can use a larger loss
(a certain power suffices). `b` is transverse ribbon width (`Frame.b`). -/
def cap (p : Panel) (x : X 4) (i : Fin 4) : ℝ :=
  if i.val < 2 then p.R else p.R / b p x

/-- Coordinate shift from desired box (on `target`) to original box.
Also keeps an inverse (for the box inverse). -/
structure Move where
  shift : X 4 → X 4
  inv : X 4 → X 4
  deriving Inhabited

/-- Frame problem data: keep host; for actual, first compose the chart
with the shift. Restrict both to target. Supply `strong` freely
(for use after solving); `rate` is the new loss. -/
def Move.pack (mover : Move) (p : Panel) (strong : Set (X 4)) (rate : ℝ) : Pack :=
  { p.toPack with
    host := { p.host with dom := p.target }
    act :=
      { p.act with
        dom := p.target
        y := p.act.y ∘ mover.shift
        σ := p.act.σ ∘ mover.shift
        inv := mover.inv ∘ p.act.inv }
    strong := strong
    R := rate }

def Move.identity : Move := ⟨id, id⟩

/-- Two envelopes for quantity `f`, typically a perturbation:
a non-fast term (size `a`), plus a core term with phase (size `c`),
with an additional `R * d²` factor in both sizes. Nothing
canonical is needed (no vanishing mean or compatibility). -/
def Edge (K : Scale) (p : ℋ Panel) (k : ℕ∞) (f : ℋ (X 4 → ℝ))
    (a : ℋ (X 4 → ℝ)) (c : ℋ ℝ) : Prop :=
  ∃ (g : ℋ (X 4 → ℝ)) (h : ℋ (X 4 × ℝ → ℝ)),
    Ev (∀ x ∈ p.dom, f x = g x + h (x, p.Ω * x 0) ∧
        (∀ θ, h (x, θ + 2 * Real.pi) = h (x, θ)) ∧
        (p.R * p.ℓ < b p x → ∀ θ, h (x, θ) = 0)) ∧
    ∀ x : ℋ (X 4), Ev (x ∈ p.dom) →
      K.g.Sym k g x (cap p x) (p.R * p.d x ^ 2 * a x) ∧
      ∀ θ : ℋ ℝ, K.g.Sym k h (x, θ) (Sum.elim (cap p x) (fun _ => p.R)) (p.R * p.d x ^ 2 * c)

/-- Region to reserve for target point x. -/
def service (p : Panel) (x : X 4) :=
  {z : X 4 | z 1 ∈ Set.Icc p.start (x 1) ∧
    dist (z 0) (x 0) ≤ p.R⁻¹ ∧ dist (X.tail (X.tail z)) (X.tail (X.tail x)) ≤ p.R⁻¹}

/-- Exact assumptions including straight host geometry and room. -/
structure Valid (p : Panel) : Prop where
  host : Bare p.host
  act : Bare p.act
  same : p.host.dom = p.dom ∧ p.act.y = p.host.y ∧ p.act.a = p.host.a ∧
    p.act.σ = p.host.σ ∧ p.act.depth = p.host.depth
  depth (x y) : x 1 = y 1 → p.host.depth x = p.host.depth y
  flat : ∀ x ∈ p.dom, m p p.host 0 1 x < 0 ∧
    (∀ i : Fin 3, m p p.host 1 i.succ x = 0) ∧
    0 < cut p p.host x 0 0 ∧ 0 < (cut p p.host x).det ∧ 0 < p.host.J x 0 1
  scales : ∀ x ∈ p.dom, CAt ⊤ p.T (x 1) ∧ (∀ i, 0 < p.T (x 1) i) ∧ 0 < p.d x
  pos : 0 < p.ℓ ∧ p.ℓ ≤ 1 ∧ 1 ≤ p.R ∧ 0 < p.Ω ∧ ∀ i, 0 < p.χ i
  off (x) : x ∈ p.dom → p.w < |x 0| → p.act.g (p.host.y x) = p.host.g (p.host.y x)
  open_target : IsOpen p.target
  convex : Convex ℝ p.target
  start (x) : x ∈ p.target → p.start < x 1
  fits (x) : x ∈ p.target → service p x ⊆ p.dom

section
variable (K : Scale) (p : ℋ Panel) (k : ℕ∞)

def Slow (f : ℋ (X 4 → ℝ)) :=
  ∀ x : ℋ (X 4), Ev (x ∈ p.dom) → K.g.Sym k f x (fun _ => p.R) p.R

/-- Service estimates through order k. `d` is a gain, controlled
by its final value around each integration column. Assume
low and slow host estimates, and envelope the perturbations
as in 'Initial component bounds' (EOpt.3). This is for long as
well as short charts; `cap` uses `R/b` even for full derivatives
in transverse coordinates with variable box scales `T`. -/
structure Ready : Prop where
  valid : Ev (Valid p)
  r : ¬ K.g.Dom p.R 1
  duration (x : ℋ (X 4)) : Ev (x ∈ p.target) → K.g.Dom (x 1 - p.start) 1
  phase : K.g.Dom (p.Ω * p.ℓ ^ 2) p.R
  gain (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    K.g.Dom (p.d x) 1 ∧ ∀ i, K.g.Dom (p.d x) (p.χ i * p.T (x 1) i) ∧
      K.g.Dom (p.χ i) 1 ∧ K.g.Dom (p.T (x 1) i) 1
  prior (x u : ℋ (X 4)) : Ev (x ∈ p.target) → Ev (u ∈ service p x) →
    K.g.Dom (p.d u) (p.d x)
  mild (x : ℋ (X 4)) : Ev (x ∈ p.dom) → Frame.Mild K.g p x
  unit (i) (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    K.g.Sym k (Frame.unit p i) x (fun _ => p.R) (p.R * Frame.unit p i x)
  depth (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    K.g.Sym k p.host.depth x (fun _ => p.R) (p.R * p.host.depth x)
  g (i) : Slow K p k (CF.g i p.host)
  a (i) : Slow K p k (CF.aux i p.host)
  dg (i j) : Slow K p k (Frame.dg i j p.host)
  da (i j) : Slow K p k (Frame.daux i j p.host)
  J (i j) : Slow K p k (Frame.J p p.host i j)
  m_host (i j) : Slow K p k (m p p.host i j)
  gact (i) : Edge K p k (CF.g i p.act - CF.g i p.host)
    (fun _ => p.ℓ) (p.ℓ * Real.sqrt p.ℓ)
  dgact (i j) : Edge K p k (Frame.dg i j p.act - Frame.dg i j p.host)
    (fun x => p.ℓ / b p x) (Real.sqrt p.ℓ)⁻¹
  m00 : Edge K p k (m p p.act 0 0 - m p p.host 0 0)
    (fun _ => p.ℓ) (p.ℓ * Real.sqrt p.ℓ)
  m0 (i : Fin 3) : Edge K p k (m p p.act 0 i.succ - m p p.host 0 i.succ)
    (fun x => p.ℓ * b p x) (p.ℓ * Real.sqrt p.ℓ)
  m11 : Edge K p k (m p p.act 1 1 - m p p.host 1 1)
    (fun x => p.ℓ * b p x ^ 2) (p.ℓ ^ 3 * Real.sqrt p.ℓ)
  m1 (i) : Edge K p k (m p p.act 1 (screen i) - m p p.host 1 (screen i))
    (fun x => p.ℓ * b p x) (p.ℓ ^ 2 * Real.sqrt p.ℓ)
  scr (i j) : Edge K p k
    (m p p.act (screen i) (screen j) - m p p.host (screen i) (screen j))
    (fun x => p.ℓ * b p x) (p.ℓ * Real.sqrt p.ℓ)
  trace : Edge K p k (tr p p.act - tr p p.host)
    (fun x => p.ℓ * b p x) (p.ℓ ^ 2 * Real.sqrt p.ℓ)

/-- Additional rough assumptions for an all-orders invoice. -/
def Coarse (J : ℋ ℝ) : Prop :=
  Ev (1 < J) ∧ K.g.Dom p.ℓ⁻¹ J ∧ ∀ x : ℋ (X 4), Ev (x ∈ p.dom) →
    Frame.Big K p x J ∧
    ∀ i j, K.g.Sym ⊤ (m p p.act i j) x (fun _ => J) J

end

/-- Exact constraints on the shift, including that it maps back
into service domain and doesn't touch t or Y. -/
structure InPlace (p : Panel) (mover : Move) : Prop where
  identity : p.act = p.host → mover = .identity
  line (x) : x ∈ p.target → X.tail (mover.shift x) = X.tail x
  inside (x) : x ∈ p.target → mover.shift x ∈ p.dom
  off (x) : x ∈ p.target → p.w < |x 0| → mover.shift x = x

section
variable (K : Scale) (p : ℋ Panel) (k : ℕ∞) (rate : ℋ ℝ)
    (F : ℋ Move) (strong : ℋ (Set (X 4)))

/-- Outputs, including a crude closeness estimate for the label displacement,
the comparison for transverse force, and (in box units `T = 1`)
envelopes for that displacement. -/
structure Success : Prop where
  in_place : Ev (InPlace p F)
  input : Frame.Input K (F.pack p strong rate) k
  near (x : ℋ (X 4)) : Ev (x ∈ p.target) →
    K.g.Dom (F.shift x - x) (p.d x ^ 2 * Real.sqrt p.ℓ) ∧
    K.g.Dom (jac F.shift x - Mat.one 4) (p.d x ^ 2 * Real.sqrt p.ℓ)
  force (x : ℋ (X 4)) : Ev (x ∈ p.target) → ∀ i,
    let m' : ℋ (X 4 → ℝ) :=
      let P := F.pack p strong rate
      m P P.act 0 0
    K.g.Dom (pd (screen i) m' x)
      (1 + |pd (screen i) (m p p.act 0 0) (F.shift x)|)
  envelope (h : Ev (p.T = 1)) :
    Edge K (Panel.mk (F.pack p strong rate) p.target p.start) k
      (fun x => F.shift x 0 - x 0)
      (fun x => p.ℓ * b p x ^ 2) (p.ℓ ^ 3 * Real.sqrt p.ℓ)
end

/-- A single construction works for all panels. Need validity,
service estimates through eight extra orders, and waist small
vs the losses (input `R`, output `rate`). Besides `Success`
(including `Frame.Input` through order `k`), also gives
all-orders estimates at coarse cost given `Coarse`.

Universal exponent `N` covers both the soft loss change `R → rate`
and the rough invoice change `J → price`. -/
def Works (factory : Panel → Move) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧
  ∀ (K : Scale) (p : ℋ Panel) (k : ℕ∞), 25 ≤ k →
    Ready K p (k + 8) →
    ∀ rate : ℋ ℝ, Ev (1 ≤ rate) →
      K.g.Dom (p.R ^ N) rate → K.g.Dom (rate ^ (10^14) * p.ℓ) 1 →
    ∀ strong : ℋ (Set (X 4)),
      Success K p k rate (factory p) strong ∧
      ∀ J price : ℋ ℝ, Coarse K p J → Ev (1 ≤ price) → K.g.Dom (J ^ N) price →
      ∀ x : ℋ (X 4), Ev (x ∈ p.target) →
        Frame.Big K ((factory p).pack p strong rate) x price

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp
