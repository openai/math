module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptTable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Core

/-!
# Forming the frames on a ribbon crossing

Interface to EOpt.4: from optical charts (null fronts constructed
previously), without frames, construct canonical frames. For the exact
calculation we use the metric components in box units: cut basis
`T i ∂_i`. Symmetric orthonormalization in the host frame; then the
symmetric positive definite orthonormalization for the actual cuts
relative to that host frame.

We treat short and long crossings at the same time; outputs
Table (short), LowAt (long). Assumptions are designed to support
the proof of the table in EOpt.4, with edge and carrier pairs of
sizes by region/scale. Theorem façade FrameAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame

set_option autoImplicit false

@[expose] public section
noncomputable section

open Axial Rough ER

/-! ## Quantities of the input -/

/-- Raw data: frame, farCut entries ignored. -/
structure Pack extends Deck where
  /-- Transverse scales (one for short). -/
  T : ℝ → X 2
  /-- Transverse distance weighting. -/
  χ : X 2
  /-- Gain dial (`χ*T` or smaller), need not be continuous. -/
  d : X 4 → ℝ
  /-- Soft rate. -/
  R : ℝ
  deriving Inhabited

variable (p : Pack)

/-- Full scale vector for box coordinate derivatives. -/
def unit (i : Fin 4) (x : X 4) :=
  X.cons 1 (X.cons 1 (p.T (x 1))) i

/-- Symbol derivative cost for box derivatives (inverse lengths). -/
def uc (x : X 4) (i : Fin 4) := (unit p i x)⁻¹

/-- Metric with slots normalized. -/
def m (B : Box) (i j : Fin 4) (x : X 4) :=
  B.metric x i j * unit p i x * unit p j x

/-- Regular-cylinder Jacobian with input slot normalized. -/
def J (B : Box) (i j : Fin 4) (x : X 4) := B.J x i j * unit p j x

def cut (B : Box) (x : X 4) : Mat 2 := fun i j => m p B (screen i) (screen j) x

/-- Cut trace relative to the host. -/
def tr (B : Box) (x : X 4) := (cut p p.host x).trace (cut p B x)

/-- Host lapse t-log-derivative. -/
def κ (x : X 4) := pd 1 (m p p.host 0 1) x / m p p.host 0 1 x

/-- Cylinder-coordinate derivatives of metric and auxiliary fields. -/
def dg (μ : Fin 4) (i : IdS) (B : Box) (x : X 4) := pd μ B.g (B.y x) i

def daux (μ : Fin 4) (i : IdA) (B : Box) (x : X 4) := pd μ B.a (B.y x) i

/-- Transverse ribbon width capped at one. -/
def b (x : X 4) := min 1 (p.ℓ + ‖p.χ * (X.tail (X.tail x) - p.mid)‖)

/-- The radius data for low estimates (`Frame.radius`, not `Deck.radius`). -/
def radius : Radius := ⟨p.ℓ, p.mid, p.T⟩

/-- Metric constraint encoding that `U = const` is null. -/
def optical (x : X 4) :=
  m p p.act 1 1 x = (cut p p.act x).inv.bil
    (fun i => m p p.act 1 (screen i) x) (fun i => m p p.act 1 (screen i) x)

/-! ## Exact qualitative assumptions -/

/-- The part of Box.Valid not involving frame. -/
structure Bare (B : Box) : Prop where
  open_dom : IsOpen B.dom
  smooth_y : COn ⊤ B.y B.dom
  smooth_σ : COn ⊤ B.σ B.dom
  smooth_depth : COn ⊤ B.depth B.dom
  σ_pos : ∀ x ∈ B.dom, 0 < B.σ x
  depth_pos : ∀ x ∈ B.dom, 0 < B.depth x
  inv_y : Set.LeftInvOn B.inv B.y B.dom
  det_J : ∀ x ∈ B.dom, (B.J x).det ≠ 0

  open_patch : IsOpen B.patch
  smooth_inv : COn ⊤ B.inv B.patch
  smooth_g : COn ⊤ B.g B.patch
  smooth_a : COn ⊤ B.a B.patch
  det_g : ∀ p ∈ B.patch, (tensor B.g p).det ≠ 0
  temporal : ∀ p ∈ B.patch, (tensor B.g p).inv 0 0 < 0
  scale : ∀ i x, x ∈ B.dom →
    B.reg i B.σ x = B.σ x * B.a (B.y x) (.z i)

/-- Host already aligned: t-axis null generators, screen metric
positive definite. For actual assume `optical`; further nondegeneracies
will follow using the quantitative estimates. -/
structure Base : Prop where
  host : Bare p.host
  act : Bare p.act
  same : p.host.dom = p.dom
  flat : ∀ x ∈ p.dom, m p p.host 0 1 x < 0 ∧
    (∀ i : Fin 3, m p p.host 1 i.succ x = 0) ∧
    0 < cut p p.host x 0 0 ∧ 0 < (cut p p.host x).det ∧ 0 < p.host.J x 0 1
  opt : ∀ x ∈ p.dom, optical p x
  depth : ∀ x ∈ p.dom, p.act.depth x = p.host.depth x
  scales : ∀ x ∈ p.dom, CAt ⊤ p.T (x 1) ∧ (∀ i, 0 < p.T (x 1) i) ∧ 0 < p.d x
  pos : 0 < p.ℓ ∧ p.ℓ ≤ 1 ∧ 1 ≤ p.R ∧ 0 < p.Ω ∧ ∀ i, 0 < p.χ i

/-! ## Low host bounds -/

/-- Derivative mask: at most one label derivative. -/
def oneU : Mask (Fin 4) := (Mask.limit 1).via fun i => if i = 0 then some () else none

section
variable (G : Gauge) (P : ℋ Pack) (x : ℋ (X 4))

/-- Host field bounds; tangential derivatives through order 25, and
for selected slots allow one label derivative among those. All in box units.
Even full derivative control on depth, relative to itself
(e.g., it may depend only on time). -/
structure Mild : Prop where
  g (i) : G.Sym 25 (CF.g i P.host) x (uc P x) 1 oneU
  aux (i) : G.Sym 25 (CF.aux i P.host) x (uc P x) 1 oneU
  dg (μ i) : G.Sym 25 (dg μ i P.host) x (uc P x) 1 oneU
  daux (μ i) : G.Sym 25 (daux μ i P.host) x (uc P x) 1 oneU
  gdet : G.Dom (1 : ℋ ℝ) (tensor P.host.g (P.host.y x)).det
  inv00 : G.Dom (1 : ℋ ℝ) (CF.u 0 0 P.host x)
  depth : G.Sym 25 P.host.depth x (uc P x) (P.host.depth x)
  depth_bound : G.Dom (P.host.depth x) 1
  unit (i) : G.Sym 25 (unit P i) x (uc P x) (unit P i x)
  metric (i j) : G.Sym 25 (m P P.host i j) x (uc P x) 1 tang
  screen (i j) : G.Sym 25 (m P P.host (screen i) (screen j)) x (uc P x) 1 oneU
  kappa : G.Sym 24 (κ P) x (uc P x) 1 oneU
  jac (i j) : G.Sym 25 (J P P.host i j) x (uc P x) 1 tang
  jac_cut (i) (j : Fin 3) : G.Sym 25 (J P P.host i j.succ) x (uc P x) 1 oneU
  lapse : G.Dom (1 : ℋ ℝ) (m P P.host 0 1 x)
  cutdet : G.Dom (1 : ℋ ℝ) (cut P P.host x).det
  future : G.Dom (1 : ℋ ℝ) (P.host.J x 0 1)

end

/-! ## High bounds and ribbon differences -/

def highCap (x : X 4) (i : Fin 4) := p.R * uc p x i

def edgeCap (x : X 4) (i : Fin 4) :=
  if i.val < 2 then p.R else highCap p x i / b p x

section
variable (K : Scale) (P : ℋ Pack) (k : ℕ∞)

/-- Envelope difference, separated into a non-fast term and a periodic
term with core support. The periodic term vanishes on `b > Rℓ`.
Envelopes need only the regularity required for their symbols. -/
def Split (f : ℋ (X 4 → ℝ)) (a c : ℋ (X 4 → ℝ)) :=
  ∃ (g : ℋ (X 4 → ℝ)) (h : ℋ (X 4 × ℝ → ℝ)),
    Ev (∀ x ∈ P.dom, f x = g x + h (x, P.Ω * x 0) ∧
        (∀ θ, h (x, θ + 2 * Real.pi) = h (x, θ)) ∧
        (P.R * P.ℓ < b P x → ∀ θ, h (x, θ) = 0)) ∧
    ∀ x : ℋ (X 4), Ev (x ∈ P.dom) →
      K.g.Sym k g x (edgeCap P x) (a x) ∧
      ∀ θ : ℋ ℝ, K.g.Sym k h (x, θ) (Sum.elim (edgeCap P x) (fun _ => P.R)) (c x)

/-- Basic input field, with host `R` high control and actual perturbation
`R * d²` times two sizes (edge, carrier). -/
structure Record (f : ℋ CF) (a : ℋ (X 4 → ℝ)) (c : ℋ ℝ) : Prop where
  host : ∀ x : ℋ (X 4), Ev (x ∈ P.dom) → K.g.Sym k (f P.host) x (highCap P x) P.R
  pert : Split K P k (f P.act - f P.host)
    (fun x => P.R * P.d x ^ 2 * a x) (fun x => P.R * P.d x ^ 2 * c)

/-- Input with sizes corresponding to flag d (`edge = ℓ`, `carrier = ℓ^(3/2)`,
besides the gain and soft factors). -/
def Std (f : ℋ CF) := Record K P k f (fun _ => P.ℓ) (P.ℓ * Real.sqrt P.ℓ)

/-- Also `b` gain for edge. -/
def Strong (f : ℋ CF) := Record K P k f (fun x => P.ℓ * b P x) (P.ℓ * Real.sqrt P.ℓ)

/-- Like perturbation part of `Strong`, additionally with carrier
improved by a factor `ℓ`. -/
def Trace (f : ℋ CF) :=
  Split K P k (f P.act - f P.host)
    (fun x => P.R * P.d x ^ 2 * (P.ℓ * b P x))
    (fun x => P.R * P.d x ^ 2 * (P.ℓ ^ 2 * Real.sqrt P.ℓ))

/-- Through derivative budget `k`, inputs for the frame estimates
on both short and long charts. Includes `Mild` throughout.
`R` is large but tiny compared to `ℓ⁻¹`, for soft losses. -/
structure Input : Prop where
  base : Ev (Base P)
  mild : ∀ x : ℋ (X 4), Ev (x ∈ P.dom) → Mild K.g P x
  r : ¬ K.g.Dom P.R 1
  margin : K.g.Dom (P.R ^ (10^12) * P.ℓ) 1
  phase : K.g.Dom (P.Ω * P.ℓ ^ 2) P.R
  gain (x : ℋ (X 4)) : Ev (x ∈ P.dom) →
    K.g.Dom (P.d x) 1 ∧ ∀ i, K.g.Dom (P.d x) (P.χ i * P.T (x 1) i)
  g (i) : Std K P k (CF.g i)
  aux (i) : Std K P k (CF.aux i)
  dg (μ i) : Record K P k (dg μ i) (fun x => P.ℓ / b P x) (Real.sqrt P.ℓ)⁻¹
  daux (μ i) : Std K P k (daux μ i)
  jac (i j) : Std K P k (fun B => J P B i j)
  m00 : Std K P k (fun B => m P B 0 0)
  m01 : Strong K P k (fun B => m P B 0 1)
  m0 (i) : Strong K P k (fun B => m P B 0 (screen i))
  m1 (i) : Trace K P k (fun B => m P B 1 (screen i))
  screen (i j) : Strong K P k (fun B => m P B (screen i) (screen j))
  trace : Trace K P k (tr P)
  unit (i) (x : ℋ (X 4)) : Ev (x ∈ P.dom) →
    K.g.Sym k (unit P i) x (highCap P x) (P.R * unit P i x)

  depth (x : ℋ (X 4)) : Ev (x ∈ P.dom) →
    K.g.Sym k P.host.depth x (highCap P x) (P.R * P.host.depth x)

end

section
variable (K : Scale) (P : ℋ Pack) (loss cost : ℋ ℝ)

/-- Additional inputs for short decks (for Table). -/
structure Short : Prop where
  input : Input K P ⊤
  transverse : Ev (P.T = 1)
  scale : Ev (0 < P.w ∧ 1 ≤ loss ∧ 1 ≤ cost)
  convex : Ev (Convex ℝ P.dom)
  width : K.g.Dom P.w 1
  chi (i) : K.g.Dom (P.χ i) P.R
  loss_big : K.g.Dom (P.R ^ (10^9)) loss
  phase_inv : K.g.Dom (P.Ω * P.ℓ ^ 2)⁻¹ loss
  cost_big : K.g.Dom ((P.ℓ⁻¹)^4) cost
  cost_depth (x : ℋ (X 4)) : Ev (x ∈ P.dom) → K.g.Dom (P.host.depth x)⁻¹ cost
  sigma : Pair K P.toDeck loss cost P.host.σ P.act.σ
  sigma_inv : Pair K P.toDeck loss cost (P.host.σ)⁻¹ (P.act.σ)⁻¹
  strong_info : Ev (∀ x ∈ P.strong, x ∈ P.dom ∧ |x 0| ≤ P.w ∧
    P.radius x ≤ P.ℓ ^ (0.99 : ℝ))
  off : Ev (∀ x ∈ P.dom, P.w < |x 0| →
    P.act.y x = P.host.y x ∧
    P.act.g (P.act.y x) = P.host.g (P.host.y x) ∧
    P.act.a (P.act.y x) = P.host.a (P.host.y x))
  loss_small : K.g.Dom loss P.ℓ⁻¹
  force (i) (x : ℋ (X 4)) : Ev (x ∈ P.dom) →
    K.g.Dom (pd (screen i) (m P P.act 0 0) x) P.w⁻¹
  calm (i) (x : ℋ (X 4)) : Ev (x ∈ P.dom) → Ev (x ∉ P.strong) →
    K.g.Dom (pd (screen i) (m P P.act 0 0) x) 1

end

/-- Additional, coarse assumptions for long corridors. -/
structure Big (K : Scale) (P : ℋ Pack) (x : ℋ (X 4)) (R : ℋ ℝ) : Prop where
  big : ¬ K.g.Dom R 1
  g : K.g.Sym ⊤ (P.host.g ∘ P.host.y) x (fun _ => R) R ∧
    K.g.Sym ⊤ (P.act.g ∘ P.act.y) x (fun _ => R) R
  aux : K.g.Sym ⊤ (P.act.a ∘ P.act.y) x (fun _ => R) R
  j : K.g.Sym ⊤ P.host.J x (fun _ => R) R ∧
    K.g.Sym ⊤ P.act.J x (fun _ => R) R
  depth : K.g.Sym ⊤ P.host.depth x (fun _ => R) R
  σ : K.g.Sym ⊤ P.act.σ x (fun _ => R) R
  dinv : K.g.Dom (P.host.depth x)⁻¹ R
  σinv : K.g.Dom (P.act.σ x)⁻¹ R
  unit (i) : K.g.Sym ⊤ (unit P i) x (fun _ => R) R ∧
    K.g.Dom (unit P i x)⁻¹ R

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame
