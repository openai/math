module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialCoef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Through a shutter: table of coefficient bounds

Quantitative external interface for the *short* optical patches (EOpt).
`Deck` pairs the corresponding host and actual optical charts on a common
domain; `Opt.Table` collects the estimates we use on such pairs in the
transverse solver. The clauses here are simplified consequences of the
estimates we prove in the construction, particularly as regards small
depths; localization here uses **optical coordinate**
transverse radius.

For `Table` the formulas have `∂⊥ = ∂Y`: transverse optical
coordinates in box units. In particular, writing `beta`, `shift`,
etc. also in those units:

* `D = ∂t + beta · ∂⊥`;
* `lapse • L = ∂U + shift · ∂⊥ + v D`;
* frame metric `Box.η`. All as in EOpt.4.

Where reusing this vocabulary elsewhere: if transverse coordinates
instead have different units, `beta` and `shift` here give components
along `∂Y`, not `∂⊥`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false
noncomputable section

open Axial

@[expose] public section

namespace Box

variable (B : Box)

/-- Transverse velocity of the generators. -/
def beta (i : Fin 2) (x : X 4) : ℝ := B.D x (screen i)

/-- Lapse b₀. -/
def lapse (x : X 4) : ℝ := (B.L x 0)⁻¹

/-- Generator shift v. -/
def v (x : X 4) : ℝ := B.lapse x * B.L x 1

/-- Transverse shift c. -/
def shift (i : Fin 2) (x : X 4) : ℝ :=
  B.lapse x * B.L x (screen i) - B.v x * B.beta i x

/-- Contravariant cut metric. -/
def gamma (i j : Fin 2) (x : X 4) : ℝ :=
  ∑ a, B.E a x (screen i) * B.E a x (screen j)

end Box

/-- Pair of optical charts and scales for the through-ribbon construction.

The shutter center is **always zero**; metrics and charts agree off `|U| ≤ w`.
`ℓ` is a waist scale. `Ω` is the fast frequency in the envelope
representation. `mid` is the transverse midpoint of
the ribbon, possibly far outside a particular application domain.
`strong` singles out a region with potentially large transverse derivative
of v.
-/
structure Deck where
  host : Box
  act : Box
  ℓ : ℝ
  Ω : ℝ
  w : ℝ
  mid : X 2
  strong : Set (X 4)
  farCut : X 4 → ℝ
  deriving Inhabited

/-- Smoother part of a through-ribbon perturbation. -/
def Deck.far (d : Deck) (h a : X 4 → ℝ) (x : X 4) : ℝ :=
  d.farCut x * (a x - h x)

abbrev Deck.dom (d : Deck) := d.act.dom

/-- Transverse optical radius. -/
def Deck.radius (d : Deck) (x : X 4) : ℝ :=
  ‖X.tail (X.tail x) - d.mid‖

/-- Basic qualitative requirements for a Deck. -/
structure Deck.Valid (d : Deck) : Prop where
  host : d.host.Valid
  act : d.act.Valid
  same : d.host.dom = d.dom
  convex : Convex ℝ d.dom
  straight (x : X 4) (hx : x ∈ d.dom) : d.host.D x = Axes.vec 1
  off (x : X 4) (hx : x ∈ d.dom) (hu : d.w < |x 0|) :
    d.act.y x = d.host.y x ∧
    d.act.g (d.act.y x) = d.host.g (d.host.y x) ∧
    d.act.a (d.act.y x) = d.host.a (d.host.y x) ∧
    d.act.depth x = d.host.depth x ∧
    d.act.σ x = d.host.σ x ∧
    ∀ i, d.act.fr i x = d.host.fr i x

namespace Opt

/-! ### Envelopes -/

/-- The anisotropic rates for differentiating the envelopes. -/
def cap (loss ℓ : ℝ) (i : Fin 4) : ℝ :=
  if i.val < 2 then loss else loss / ℓ

def costPhase (loss ℓ : ℝ) : Fin 4 ⊕ Unit → ℝ :=
  Sum.elim (cap loss ℓ) (fun _ => loss)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Scale) (d : ℋ Deck) (loss : ℋ ℝ)

/-- All-order slow jets with isotropic cap. -/
def Slow (size : ℋ ℝ) (f : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ d.dom) →
    K.g.Sym ⊤ f x (fun _ => loss) size

/-- An envelope representative of an actual field, with U-oscillations
encoded by the extra circle variable. We do not specify its mean. -/
def Envelope (size : ℋ ℝ) (f : ℋ (X 4 → E)) : Prop :=
  ∃ F : ℋ (X 4 × ℝ → E),
    Ev (∀ x ∈ d.dom, (∀ θ, F (x, θ + 2 * Real.pi) = F (x, θ)) ∧
        F (x, d.Ω * x 0) = f x) ∧
    ∀ x : ℋ (X 4), Ev (x ∈ d.dom) → ∀ θ : ℋ ℝ,
      K.g.Sym ⊤ F (x, θ) (costPhase loss d.ℓ) size

/-- Combined bounds on host and actual fields, with agreement off shutter. -/
structure Pair (size : ℋ ℝ) (host act : ℋ (X 4 → E)) : Prop where
  slow : Slow K d loss size host
  env : Envelope K d loss size act
  off : Ev (∀ x ∈ d.dom, d.w < |x 0| → act x = host x)

/-- Tangential-to-front derivative mask (time and screen). -/
def tang : Mask (Fin 4) where
  words := {w | 0 ∉ w}
  nil' := List.not_mem_nil
  sub' h hw ha := hw (h.subset ha)
  perm' h hw ha := hw (h.mem_iff.mpr ha)

/-- Low tangential bounds on unit scales. -/
def Low (G : Gauge) (d' : ℋ Deck) (f : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ d'.dom) →
    G.Sym 10 f x 1 1 tang

/-! ### Coefficients

See `Axial.Coef` for the coefficient grammar (`Grade`, `Tagged`).
Applied to depths and settings, regular metric, frame,
commutators etc. by recipes common to host and actual. In `Rated`
the estimates concern only the dom;
flags `d`, `b`, `B`, `s`, `S` correspond respectively to the five classes
of EOpt.4 in their listed order (d, b, b-star, s, s-star).
-/

/-- Uniform worst-case sizes in `Rated`, before losses. -/
def tab (ℓ : ℝ) : Axial.Flag → ℝ
  | .d => ℓ
  | .b => Real.sqrt ℓ
  | .B => 1
  | .s => (Real.sqrt ℓ)⁻¹
  | .S => ℓ⁻¹

/-- Weight localizing singular coefficients. Think bounded
in L² per unit optical cut box, uniformly even as ℓ → 0⁺. -/
def weight (d' : Deck) (x : X 4) : ℝ :=
  1 + d'.ℓ / (d'.ℓ + d'.radius x)^2

/-- Class-`k` estimate in table form. `env` gives differentiated
envelope bounds; `localize` only sees the value, but with a spatial weight. -/
structure Rated (k : Axial.Flag) (host act : ℋ (X 4 → E)) : Prop where
  slow : Slow K d loss 1 host
  low : Low K.g d host
  env : Envelope K d loss (loss * tab d.ℓ k) (act - host)
  localize (x : ℋ (X 4)) (hx : Ev (x ∈ d.dom)) :
    K.g.Dom (act x - host x)
      (loss * weight d x * (if k = .S then 1 else d.ℓ ^ (0.2 : ℝ)))
  off : Ev (∀ x ∈ d.dom, d.w < |x 0| → act x = host x)

/-- Bounds on leading coefficients. Includes a smoother part
(of the *difference*) which we may put into some model evolutions. -/
structure Leading (host act : ℋ (X 4 → ℝ)) : Prop
    extends Rated K d loss .d host act where
  far (x : ℋ (X 4)) (hx : Ev (x ∈ d.dom)) :
    K.g.Sym ⊤ (d.far host act) x (cap loss (d.ℓ ^ (0.92 : ℝ))) (loss * d.ℓ)
  far_error (x : ℋ (X 4)) (hx : Ev (x ∈ d.dom))
      (hr : Ev (d.ℓ ^ (0.90 : ℝ) ≤ d.radius x)) :
    K.g.Dom (act x - host x - d.far host act x) (loss * d.ℓ ^ (1.02 : ℝ))

/-- For all leading coefficients but v, we have a good transverse
derivative too. -/
structure Regular (host act : ℋ (X 4 → ℝ)) : Prop
    extends Leading K d loss host act where
  global_error (x : ℋ (X 4)) (hx : Ev (x ∈ d.dom)) :
    K.g.Dom (act x - host x - d.far host act x) (loss * d.ℓ ^ (1.02 : ℝ))
  transverse (i : Fin 2) : Rated K d loss .b (pd (screen i) host) (pd (screen i) act)

/-- Screen ellipticity. -/
def Elliptic (G : Gauge) (b : ℋ Box) : Prop :=
  ∃ c : ℋ ℝ, G.Dom c 1 ∧ Ev (0 < c ∧ ∀ x ∈ b.dom, ∀ p : X 2,
    ‖p‖^2 ≤ c * ∑ i, ∑ j, b.gamma i j x * p i * p j)

/-! ### Table -/

variable (cost : ℋ ℝ)

/-- Estimates on a short through-ribbon patch.

`loss`: allowed small power multiplier, also high derivative
frequency cap on slow quantities.
`cost`: larger power, bounding prices like the inverse box depth.
-/
structure Table : Prop where
  valid : Ev d.Valid
  scales : Ev (0 < d.ℓ ∧ d.ℓ ≤ 1 ∧ 0 < d.w ∧ 1 ≤ loss ∧ 1 ≤ cost ∧ 0 < d.Ω)
  phase : K.g.Dom (d.Ω * d.ℓ^2) loss
  phase_inv : K.g.Dom (d.Ω * d.ℓ^2)⁻¹ loss

  beta (i : Fin 2) : Regular K d loss (d.host.beta i) (d.act.beta i)
  shift (i : Fin 2) : Regular K d loss (d.host.shift i) (d.act.shift i)
  lapse : Regular K d loss d.host.lapse d.act.lapse
  lapse_inv : Regular K d loss (fun x => d.host.L x 0) (fun x => d.act.L x 0)
  screen_vec (i : Fin 2) (j : Fin 4) :
    Regular K d loss (fun x => d.host.E i x j) (fun x => d.act.E i x j)
  gamma (i j : Fin 2) : Regular K d loss (d.host.gamma i j) (d.act.gamma i j)
  ell_host : Elliptic K.g d.host
  ell_act : Elliptic K.g d.act

  v : Leading K d loss d.host.v d.act.v

  strong_info : Ev (∀ x ∈ d.strong, x ∈ d.dom ∧ |x 0| ≤ d.w ∧
    d.radius x ≤ d.ℓ ^ (0.99 : ℝ))
  force (i : Fin 2) (x : ℋ (X 4)) (hx : Ev (x ∈ d.dom)) :
    K.g.Dom (pd (screen i) d.act.v x) d.w⁻¹
  calm (i : Fin 2) (x : ℋ (X 4)) (hx : Ev (x ∈ d.dom))
      (h : Ev (x ∉ d.strong)) :
    K.g.Dom (pd (screen i) d.act.v x) 1

  tagged (k : Axial.Flag) (f : CF) (hf : Tagged 8 k f) :
    Rated K d loss k (f d.host) (f d.act)

  grade (n : ℕ) (f : CF) (hf : Grade n f) :
    Pair K d loss (cost ^ n) (f d.host) (f d.act)
  frame (i : Fin 4) : Rated K d loss .d (d.host.fr i) (d.act.fr i)
  jac : Pair K d loss cost d.host.J d.act.J
  jac_inv : Pair K d loss cost (fun x => (d.host.J x).inv) (fun x => (d.act.J x).inv)

/-- Additional estimates in the short macroscopic case. -/
structure MacroBounds (offset : ℋ ℝ) : Prop where
  normal : Ev (∀ x ∈ d.dom,
    d.host.depth x = 1 ∧ d.act.depth x = 1 ∧
    d.host.y x 0 = x 1 + offset ∧ d.act.y x 0 = x 1 + offset)
  jac : Rated K d loss .d d.host.J d.act.J
  jac_inv : Rated K d loss .d (fun x => (d.host.J x).inv) (fun x => (d.act.J x).inv)

end Opt
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
