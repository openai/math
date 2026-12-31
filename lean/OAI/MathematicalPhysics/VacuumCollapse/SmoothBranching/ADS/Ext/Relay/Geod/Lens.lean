module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.API

/-!
# Geodesic shot data as input to lenses

Interface between `Guide` + `Fringe` and a `Lens.Shot`. It does not construct
a full shot, but gives helpers for its quality, rendering, sharp-motion and
locality tests. Also for the calibration using a shaft.

Assembly contract: `Geod.LensTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc DSL Lens Stave
open scoped Matrix

/-! ## Geometry -/

/-- How a shot is using a guide and fringe (raw). -/
structure Raw.Overlay (τ : ℝ) (o : Shot ℝ) (d : Guide ℝ) (f : Fringe ℝ) : Prop where
  g : o.g = d.g
  tile : o.tile = f.tile
  u : o.u = f.u
  hit : o.hit = Raw.hit τ f d

section
variable [Zoom]

/-- How a shot is using a guide and fringe. -/
structure Overlay (o : Shot K) (d : Guide K) (f : Fringe K) : Prop where
  g : o.g = d.g
  tile : o.tile = f.tile
  u : o.u = f.u
  hit : o.hit = f.hit d

/-- Preparedness at a point, at width h *before* shooting. -/
structure Token (h : ℝ) (o : Shot K) (d : Guide K) (f : Fringe K) (a : Coord K) :
    Prop extends Overlay o d f where
  pos : o.chart.pos =ᶠ[nhdsZ a] d.Z
  guide : ∃ w, d.Ready h w a
  fringe : f.Ready h d a.1

/-- Some consequences. -/
structure Facts (o : Shot K) (d : Guide K) (f : Fringe K) (a : Coord K) : Prop where
  core : o.core a = d.jac a
  opt : o.opt 0 a = pack (d.j a.1) 0
  zero : o.hit 0 a = o.chart.pos a
  ratio : (d.jac a).det ≠ 0 → o.ratio a = f.ratio d a
  head : o.head 0 a = d.heading a
  correction : o.correction a = f.correction d a
  mismatch : o.mismatch a = f.mismatch d a

/-- Through locality: these are also useful for deck comparisons,
taking m the identity motion and taking both shots the same. -/
structure Mirrors (m : Motion) (o o' : Shot K) (a b : Coord K) : Prop where
  tile : ∀ᶠ e in nhdsZ 0,
    o.tile (a.1+e) - o.tile a.1 = o'.tile (b.1+e) - o'.tile b.1
  u : ∀ᶠ e : K × Launch K in nhdsZ 0,
    o.u e.1 (a.1+e.2) - o.u 0 a.1 = o'.u e.1 (b.1+e.2) - o'.u 0 b.1
  mirrors {s} : s ∈ uIcc 0 a.2 → Shot.Mirrors m.A m.c o o' (a.1,s) (b.1,s)
  hit : m.A = 1 → m.c = 0 → ∀ᶠ e : K × Coord K in nhdsZ 0,
    o.hit e.1 (a+e.2) = o'.hit e.1 (b+e.2)

/-! ## Rendering -/

/-- Global fringe modeling. -/
structure Fringe.Renders (f : Fringe K) (f' : Hy (Fringe ℝ)) : Prop where
  tile  : ZoomCalc.Models f.tile f'.tile
  base  : ZoomCalc.Models f.base f'.base
  tilt  : ZoomCalc.Models f.tilt f'.tilt
  focus : ZoomCalc.Models f.focus f'.focus
  bias  : ZoomCalc.Models f.bias f'.bias

/-- Fields of `Shot.Renders` at lens calculation fee b. -/
structure Rendered (b : ℝ) (o : Shot K) (o' : Hy (Shot ℝ)) : Prop where
  tile : Models o.tile o'.tile
  u : ModelsOn (Function.uncurry o.u) (Function.uncurry o'.u) {x | High b x.1}
  hit : ModelsOn (Function.uncurry o.hit) (Function.uncurry o'.hit)
    {x | High b x.1 ∧ o.Filled x.2}

/-! ## Joint widths -/

section
variable {ρ : Type}

-- Write `ρ → K` explicitly, the spectator parameter space.

/-- Assumptions for the geometric computations in a shot. -/
structure Program (h : ℝ) (o : (ρ → K) → Shot K) (d : (ρ → K) → Guide K)
    (f : (ρ → K) → Fringe K) : Prop where
  nonneg : 0 ≤ h
  overlay (v) : Overlay (o v) (d v) (f v)
  token {v a} : (o v).Filled a → Token h (o v) (d v) (f v) a
  guide {v a} : (o v).Filled a → Guide.Joint h d v a
  fringe {v a} : (o v).Filled a → Fringe.Joint h f v a.1
  launch_lifts : LiftsOn (fun x : (ρ → K) × Launch K =>
      ((d x.1).q x.2, (d x.1).lead x.2, (d x.1).j x.2))
    {x | ∃ a, (o x.1).Filled a ∧ x.2 ∈ disc h a.1}
  lifts_g : Lifts (fun x : (ρ → K) × K4 => (d x.1).g x.2)
  tile : UniformZ h (fun x : (ρ → K) × Launch K => (f x.1).tile x.2)
  base : UniformZ h (fun x : (ρ → K) × Launch K => (f x.1).base x.2)
  tilt : UniformZ h (fun x : (ρ → K) × Launch K => (f x.1).tilt x.2)
  focus : UniformZ h (fun x : (ρ → K) × Launch K => (f x.1).focus x.2)
  bias : UniformZ h (fun x : (ρ → K) × Launch K => (f x.1).bias x.2)
  bias_price (v ℓ) : Price (-h) ((f v).bias ℓ)

/-- Fields of `Shot.Quality` at lens fee b. -/
structure Widths (b : ℝ) (o : (ρ → K) → Shot K) : Prop where
  tile : UniformZ b (fun x : (ρ → K) × Launch K => (o x.1).tile x.2)
  lifts_g : Lifts (fun x : (ρ → K) × K4 => (o x.1).g x.2)
  lifts_hit : LiftsOn (fun x : K × (ρ → K) × Coord K => (o x.2.1).hit x.1 x.2.2)
    {x | High b x.1 ∧ (o x.2.1).Filled x.2.2}
  lifts_u : LiftsOn (fun x : K × (ρ → K) × Launch K => (o x.2.1).u x.1 x.2.2)
    {x | High b x.1}

  hol_g {v a} : (o v).Filled a →
    Hol (fun x : K × (ρ → K) × Coord K => (o x.2.1).g ((o x.2.1).hit x.1 x.2.2))
      (disc b (0, v, a))
  hol_hit {v a} : (o v).Filled a →
    Hol (fun x : K × (ρ → K) × Coord K => (o x.2.1).hit x.1 x.2.2) (disc b (0, v, a))
  hol_u (v l) :
    Hol (fun x : K × (ρ → K) × Launch K => (o x.2.1).u x.1 x.2.2) (disc b (0, v, l))

  rates_tile {v a} : (o v).Filled a → ∀ {d}, Price 0 d →
    Price (-b) (difZ (fun x : (ρ → K) × Launch K => (o x.1).tile x.2) (v, a.1) d)
  rates_hit {v a} : (o v).Filled a → ∀ {μ d}, High b μ → Price 0 d →
    Price (-b)
      (difZ (fun x : K × (ρ → K) × Coord K => (o x.2.1).hit x.1 x.2.2) (μ, v, a) d)
  rates_u {v a} : (o v).Filled a → ∀ {μ d}, High b μ → Price 0 d →
    Price (-b)
      (difZ (fun x : K × (ρ → K) × Launch K => (o x.2.1).u x.1 x.2.2) (μ, v, a.1) d)

end

/-! ## Sharper arcs -/

/-- Fields of `Shot.Along`, using a linearly reparametrized ruling. -/
structure Protocol (r : Gear) (o : K → Shot K) (a : K → Coord K) : Prop where
  route : Route a (fun t j => (a t).2 * j) (fun t _ => (a t).2)
  hit (j) : j ∈ Icc (0 : K) 1 → ∀ {d μ}, High (r.pitch/3) d → High (r.pitch/3) μ →
    Arc (fun t =>
      let c := ((a t).1, (a t).2 * j)
      (o t).hit μ (c+d) - (o t).hit 0 c)
  g (j) : j ∈ Icc (0 : K) 1 → ∀ {d μ}, High (r.pitch/3) d → High (r.pitch/3) μ →
    Arc (fun t => (o t).g ((o t).hit μ (((a t).1, (a t).2 * j) + d)))
  tile {d} : High (r.pitch/3) d →
    Arc (fun t => (o t).tile ((a t).1+d) - (o t).tile (a t).1)
  u {d μ} : High (r.pitch/3) d → High (r.pitch/3) μ →
    Arc (fun t => (o t).u μ ((a t).1+d) - (o t).u 0 (a t).1)

/-! ## Calibration -/

namespace Shaft
variable (x : Shaft)

/-- Conditions on the two axes. We allow tv zero, e.g. when untiled. -/
structure Basis : Prop where
  j_zero_ne : x.d.j x.ℓ 0 ≠ 0
  ju : x.d.j x.ℓ ⬝ᵥ x.u = 0
  jv : x.d.j x.ℓ ⬝ᵥ x.v = 0
  tile_u : difZ x.f.tile x.ℓ x.u = 0
  lo : x.lo.det ≠ 0

/-- Geometry hypotheses for calibration. -/
structure Marked (h : ℝ) (o : Shot K) (s : K) : Prop where
  token : Token h o x.d x.f (x.ℓ,s)
  basis : x.Basis

/-- Lens screen in terms of the shaft. -/
def gamma (s : K) : Mat2 K := mix x.lo⁻¹ (x.G s)

structure Grams (o : Shot K) (s : K) : Prop where
  symm : (x.G s).IsSymm
  hol : HolAt x.G s
  gram : mix x.lo (o.screen 0 (x.ℓ,s)) = x.G s
  gamma : o.screen 0 (x.ℓ,s) = x.gamma s
  rate : difZ (o.screen 0) (x.ℓ,s) (0,1) = mix x.lo⁻¹ (difZ x.G s 1)
  plain : x.tv = 0 → x.V s = x.N s

/-- Final Gram matrix in the chosen calibration columns. -/
def F (H : Mat2 K) (s : K) : Mat2 K := mix H (x.G s)

variable (H : Mat2 K)

def charge (Q s : K) : K := Q * x.F H s 0 0 / (x.F H s).det / 2

def tilt (P s : K) : K := P * Chirp.shear (x.F H s)

def rate (P s : K) : K :=
  P * Chirp.numerator (x.F H s) (mix H (difZ x.G s 1)) / x.F H s 0 0 ^ 2

def gain (Q P s : K) : K := x.charge H Q s / x.rate H P s

/-- Calibration hypotheses. -/
structure Setup (Q P : K) (o : Shot K) (s : K) : Prop where
  q : o.q x.ℓ = Chirp.q (x.lo * H) Q
  p : o.p x.ℓ = Chirp.p (x.lo * H) Q P
  pos : 0 < Q
  det : 0 < (x.F H s).det
  diag : 0 < x.F H s 0 0

/-- Calibration formulas. -/
structure Formulas (Q P : K) (o : Shot K) (s : K) : Prop where
  charge : o.charge (x.ℓ,s) = x.charge H Q s
  tilt : o.tilt (x.ℓ,s) = x.tilt H P s
  rate : o.rate (x.ℓ,s) = x.rate H P s
  gain : o.gain (x.ℓ,s) = x.gain H Q P s

/-- Sufficient calibration margins for `Shot.Center` at lens fee b. -/
structure Label (Q P : K) (b : ℝ) (r : Gear) (o : Shot K) (s : K) :
    Prop extends x.Setup H Q P o s where
  core_low : Low b (x.jac s).det
  opt_low : Low b (x.d.j x.ℓ 0)
  ratio_lower : 10^6 * o.port ≤ x.b s
  ratio_upper : 10^6 * o.port * x.b s ≤ 1
  screen : Price (-min r.η b) (x.gamma s)
  screen_inv : Price (-min r.η b) (x.gamma s)⁻¹
  price_q : Price (-b) (o.q x.ℓ)
  price_p : Price (-b) (o.p x.ℓ)
  charge_low : Low b (x.charge H Q s)
  tilt : x.tilt H P s ∈ Icc (-1) 1
  rate_pos : 0 < x.rate H P s
  rate_low : Low b (x.rate H P s)
  gain : Price 0 (x.gain H Q P s)
  gain_low : Low r.cost (x.gain H Q P s)

/-- Useful covector in the separation test. -/
def gap : Vec2 K :=
  ![x.twist / x.tv, x.kappa / x.tv]

/-- Tile gradient as a covector at a central point. -/
def grad (s : K) : K4 :=
  ((x.jac s)⁻¹)ᵀ *ᵥ (fun i => difZ x.f.tile x.ℓ (Wing.unit i).1)

structure Volume (s : K) : Prop where
  lo : x.lo.det = (tails x.u x.v).det
  det :
    (x.g s).det * (x.jac s).det ^ 2 * x.lo.det ^ 2 =
      -((x.d.j x.ℓ 0)^2 * (x.C s).det)
  norm : (x.jac s).det ≠ 0 →
    bil (x.g s)⁻¹ (x.grad s) (x.grad s) =
      x.tv ^ 2 * x.C s 0 0 / (x.C s).det

end Shaft
end

/-! ## Interface contract -/

class LensTheory : Prop where
  facts :
    ∀ [Zoom] {h} {o d f} {a},
    Token h o d f a → Facts o d f a
  patch :
    ∀ [Zoom] {h} {o d f} {a},
    Token h o d f a → ∀ {b}, 10^12 * h ≤ b → Shot.Patch b o a
  plain :
    ∀ [Zoom] {o d f}, Overlay o d f →
    f.tile = 0 → f.tilt = 0 → f.focus = 0 → f.bias = 0 →
      ∀ b, Shot.Plain b o
  mirrors :
    ∀ [Zoom] {h} {o d f} {a} {o' d' f'} {a'} {m : Motion},
    Token h o d f a → Token h o' d' f' a' → a.2 = a'.2 →
    m.Match h d d' a (a'.1 - a.1) → f.Match f' a.1 (a'.1 - a.1) →
      Mirrors m o o' a a'

  models :
    ∀ [Zoom] {h} {o d f} {τ : Hy ℝ}
      {o' : Hy (Shot ℝ)} {d' : Hy (Guide ℝ)} {f' : Hy (Fringe ℝ)},
    Overlay o d f → Ev (Raw.Overlay τ o' d' f') → Fine h τ →
    (∀ a, o.Filled a → Token h o d f a) →
    (∀ a, o.Filled a → d.Models h d' a) →
    f.Renders f' →
      ∀ {b}, 0 ≤ h → 10^12 * h ≤ b → Rendered b o o'
  widths :
    ∀ [Zoom] {ρ : Type} [Finite ρ] {h} {o : (ρ → K) → Shot K} {d f},
    Program h o d f → ∀ {b}, 10^12 * h ≤ b → Widths b o

  protocol :
    ∀ [Zoom] {h w d a}, Guide.Along h w d a →
    ∀ {f}, Fringe.Along h f d a →
    ∀ {o : K → Shot K}, (∀ t ∈ delta, Overlay (o t) (d t) (f t)) →
      ∀ {r : Gear}, fee h ≤ r.pitch / 3 → Protocol r o a

  basis :
    ∀ [Zoom] {x : Shaft} {h w s},
    x.Ready h w s → x.Basis
  volume :
    ∀ [Zoom] {x : Shaft} {h w s},
    x.Ready h w s → x.Volume s
  separation :
    ∀ [Zoom] {x : Shaft} {h w s},
    x.Ready h w s → (x.jac s).det ≠ 0 → x.b s ≠ 0 →
      bil (x.g s) (x.M s) (x.M s) =
        x.b s ^ 2 * (x.gap ⬝ᵥ ((x.G s)⁻¹ *ᵥ x.gap))
  gram :
    ∀ [Zoom] {x : Shaft} {h o s},
    x.Marked h o s → x.Grams o s
  formulas :
    ∀ [Zoom] {x : Shaft} {h o s},
    x.Marked h o s → ∀ {H Q P}, x.Setup H Q P o s → x.Formulas H Q P o s
  center :
    ∀ [Zoom] {x : Shaft} {h o s},
    x.Marked h o s → ∀ {H Q P b r}, x.Label H Q P b r o s → Shot.Center b r o (x.ℓ,s)

namespace Token
export LensTheory (facts patch mirrors)
end Token
namespace Overlay
export LensTheory (plain models)
end Overlay
namespace Program
export LensTheory (widths)
end Program
namespace Guide.Along
export LensTheory (protocol)
end Guide.Along
namespace Shaft.Ready
export LensTheory (basis volume separation)
end Shaft.Ready
namespace Shaft.Marked
export LensTheory (gram formulas center)
end Shaft.Marked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod
