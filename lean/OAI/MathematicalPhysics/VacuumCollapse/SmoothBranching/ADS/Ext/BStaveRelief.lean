module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw

/-!
# API for using a stave on its patch leaves

Here is a collection of relief lemmas, as a contract `Stave.Theory`.
See `Stave.Core` and `Stave.Law` for data, laws, and references in ADS.

The API works in the zoom field. Most facts will be used in one snapshot;
others are for a family depending on a spectator. Summary:

* `Wing.leaf` gives offset as a function of patch launch on a leaf with
  specified tile clock shift. `pick` locates a patch point given the
  spacetime point and a branch of the core chart.
* `Wing.Rich` collects many facts in a snapshot: posed geometry, pickup,
  deck, Rosen coordinates. The smallest coordinate widths here are still
  larger than the widths we'll eventually need for e.g. the local boosted
  windows.
* `Stave.Rich` is the same for a stave, and includes a separation result
  using a mast: at given tile clock shift, the wing with positive port is
  unique.
* `Stave.Theory.rich` gives this data for every snapshot.
* Some joint regularity results: `Wing.Varies`. Includes the narrow
  offset bandwidth on posed data; applies even when geometry estimates
  using this data only on the portal are very costly compared with that
  bandwidth.

We've collected facts about poses, etc. together for easier use. Many don't
require the whole setup.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL ZoomCalc Stave

namespace Wing

section
variable {A : Type} [Field A] (f : Wing A)

/-- The offset on the leaf; a specific representative. -/
def leaf (e : Bool) (clk : A) (l : Launch A) : A :=
  f.theta l + sign e * clk

/-- Pick patch coordinates, using a branch. -/
def pick (e : Bool) (clk : A) (j : Branch) (x : Fin 4 → A) : A × Coord A :=
  let a := f.chart.back j x
  let z := f.read e clk a
  (z, f.leave z a)

/-- Launch part of Rosen coordinates on the leaf. -/
def rise (e : Bool) (clk : A) (l : Launch A) : Launch A :=
  fun i => if i = 0 then f.u (f.leaf e clk l) l else l i

end

variable [Zoom]

/-- Bright chart. -/
abbrev Lit (f : Wing K) (a : Coord K) :=
  Bright (f.chart.light a)

/-- Mates: bright points corresponding via a deck translation. -/
structure Mate (f : Wing K) (a c : Coord K) : Prop where
  left : f.Lit a
  right : f.Lit c
  same : f.chart.Same a c

/-- A placement in the wing. This uses exact equality to leaf, not
modulo 1; `pick` indeed realizes this. -/
structure Places (f : Wing K) (e : Bool) (clk : K) (x : K4) (z : K) (a : Coord K) : Prop where
  lit : f.Lit a
  leaf : f.leaf e clk a.1 = z
  hit : f.hit z a = x

end Wing

variable [Zoom]

namespace Stave.Gear

/-- Band inside portal, including negative offsets. -/
def window (r : Gear) := r.band (-19/20) (19/20)

/-- Positive band (for wing separation). -/
def positive (r : Gear) : Set K :=
  if r.tiled then
    {z | ∃ k, IntK k ∧ z - k ∈ Set.Ioc 0 r.port}
  else Set.univ

end Stave.Gear

namespace Wing

/-! ## Posed data -/

variable (r : Gear) (g : K4 → M4)

/-- Screen quarter power. -/
def area (f : Wing K) (δ z : K) (a : Coord K) : K :=
  quarter (f.screen g δ z a)

/-- Relief for a posed bright patch point. The width index `b` needn't be
positive. -/
structure Posed (f : Wing K) (z : K) (a : Coord K) : Prop extends Pose r g f z a where
  screen_symm : (f.screen g 0 z a).IsSymm
  det_screen_pos : 0 < (f.screen g 0 z a).det
  det_screen_low : Low (2 * r.η) (f.screen g 0 z a).det
  inv_eq_pol : (f.screen g 0 z a)⁻¹ = f.pol z a * (f.pol z a).transpose
  pol_price : Price (-r.η) (f.pol z a)
  quad_pos (t : Fin 2 → K) : t ≠ 0 →
    0 < dotProduct t ((f.screen g 0 z a)⁻¹.mulVec t)
  quad_low {p} {t : Fin 2 → K} (i) : Low p (t i) →
    Low (2 * p + r.η) (dotProduct t ((f.screen g 0 z a)⁻¹.mulVec t))
  area_pos : 0 < f.area g 0 z a
  area_pow : (f.area g 0 z a) ^ 4 = (f.screen g 0 z a).det
  area_low : Low r.η (f.area g 0 z a)
  area : Price (-r.η) (f.area g 0 z a)

  jac_inv : Price (-(4 * r.b)) (f.jac z a)⁻¹
  opt_last : f.opt z a 3 = 0
  det_adapt : (f.adapt z a).det = f.opt z a 0
  adapt : Price (-r.b) (f.adapt z a)
  adapt_inv : Price (-(2 * r.b)) (f.adapt z a)⁻¹
  frame : Price (-(3 * r.b)) (f.frame 0 z a)
  frame_inv : Price (-(5 * r.b)) (f.frame 0 z a)⁻¹
  frame_low : Low (2 * r.b) (f.frame 0 z a).det
  frame_last (i) : f.frame 0 z a i 3 = f.jac z a i 3
  frame_clip {δ} : High r.b δ → f.frame δ z a = f.frame 0 z a

  hit_small : Price (r.pitch - 2 * r.b) (f.hit z a - f.chart.pos a)
  frame_small : Price (r.pitch - 10 * r.b) (f.frame 0 z a - f.frame 0 0 a)
  metric_small : Price (r.pitch - 20 * r.b) (f.metric g 0 z a - f.metric g 0 0 a)
  screen_small : Price (r.pitch - 20 * r.b) (f.screen g 0 z a - f.screen g 0 0 a)
  inv_small : Price (r.pitch - 22 * r.b) ((f.screen g 0 z a)⁻¹ - (f.screen g 0 0 a)⁻¹)
  area_small : Price (r.pitch - 30 * r.b) (f.area g 0 z a - f.area g 0 0 a)
  cq_pos : 0 < pair (f.screen g 0 z a)⁻¹ (f.q a.1)
  cq_low : Low r.b (pair (f.screen g 0 z a)⁻¹ (f.q a.1))

/-- Regularity of fields over a poses box. -/
structure PoseHol {X : Type} [Arcs X] (F : X → Wing K) (G : X → K4 → M4)
    (Z : X → K) (A : X → Coord K) (D : Set X) : Prop where
  jac_inv : Hol (fun x => ((F x).jac (Z x) (A x))⁻¹) D
  adapt_inv : Hol (fun x => ((F x).adapt (Z x) (A x))⁻¹) D
  frame : Hol (fun x => (F x).frame 0 (Z x) (A x)) D
  frame_inv : Hol (fun x => ((F x).frame 0 (Z x) (A x))⁻¹) D
  metric : Hol (fun x => (F x).metric (G x) 0 (Z x) (A x)) D
  screen : Hol (fun x => (F x).screen (G x) 0 (Z x) (A x)) D
  screen_inv : Hol (fun x => ((F x).screen (G x) 0 (Z x) (A x))⁻¹) D
  area : Hol (fun x => (F x).area (G x) 0 (Z x) (A x)) D
  area_inv : Hol (fun x => ((F x).area (G x) 0 (Z x) (A x))⁻¹) D

/-! ## Deck -/

/-- Relief for a pair of mate points. Works also when one offset is
replaced by the other plus an integer. -/
structure Twins (f : Wing K) (a c : Coord K) : Prop extends Deck r f a c where
  mate_shift {h} : High r.b h → f.Mate (a + h) (c + h)
  along {s} : f.Lit (a.1, s) → f.Mate (a.1, s) (c.1, s)
  snd : a.2 = c.2
  slope : f.warp.slope a = f.warp.slope c
  stretch :
    difZ f.warp.aff (f.warp.bend a) (0, 1) = difZ f.warp.aff (f.warp.bend c) (0, 1)
  hinge_dif : difZ f.hinge a (0, 1) = difZ f.hinge c (0, 1)
  along_slope {y} : f.Lit (f.warp.unbend (a.1, y)) →
    f.Mate (f.warp.unbend (a.1, y)) (f.warp.unbend (c.1, y))

  mesh : f.mesh a.1 = f.mesh c.1
  leaf (e clk) : IntK (f.leaf e clk a.1 - f.leaf e clk c.1)
  read (e clk) : IntK (f.read e clk a - f.read e clk c)
  hit {z w} : IntK (z - w) → f.hit z a = f.hit w c
  enter {z w} : IntK (z - w) → f.Mate (f.enter z a) (f.enter w c)
  leave {z w} : IntK (z - w) → f.Mate (f.leave z a) (f.leave w c)
  jac {z w} : IntK (z - w) → f.jac z a = f.jac w c
  opt {z w} : IntK (z - w) → f.opt z a = f.opt w c
  frame (δ) {z w} : IntK (z - w) → f.frame δ z a = f.frame δ w c

/-! ## Rose -/

section
variable (f : Wing K)

/-- Rose at a patch point: a local change to Rosen coordinates. It
suffices to invert very close to this launch. We can evaluate at any
ruling coordinate. -/
structure Rose (e : Bool) (clk : K) (l : Launch K) where
  read : Launch K → Launch K
  hol : Hol read (disc (20 * r.pitch) (f.rise e clk l))
  center : read (f.rise e clk l) = l
  lip {u v} : u ∈ disc (20 * r.pitch) (f.rise e clk l) →
    v ∈ disc (20 * r.pitch) (f.rise e clk l) →
    ∀ {p}, Price p (u - v) → Price (p - 2 * r.b) (read u - read v)

  rise_read {u} : u ∈ disc (20 * r.pitch) (f.rise e clk l) → f.rise e clk (read u) = u
  read_rise {l'} : l' ∈ disc (21 * r.pitch) l → read (f.rise e clk l') = l'

  pos_hol (s : K) :
    Hol (fun a : Coord K =>
      f.hit (f.leaf e clk (read a.1)) (read a.1, a.2))
      (disc (20 * r.pitch) (f.rise e clk l) ×ˢ disc r.b s)
  frame {a : Coord K} : a.1 ∈ disc (20 * r.pitch) (f.rise e clk l) →
    ∀ i j,
      difZ (fun a : Coord K =>
        f.hit (f.leaf e clk (read a.1)) (read a.1, a.2))
        a (unit j) i =
      f.frame 0 (f.leaf e clk (read a.1)) (read a.1, a.2) i j

end

/-! ## Snapshot readiness -/

/-- Regularity in one snapshot. -/
structure Smooth (f : Wing K) : Prop where
  chart_pos : UniformZ r.b f.chart.pos
  chart_back (j) : UniformZ r.b (f.chart.back j)
  chart_share (j) : UniformZ r.b (f.chart.share j)
  chart_light : UniformZ r.b f.chart.light
  chart_pad : UniformZ r.b f.chart.pad
  warp_slope : UniformZ r.b f.warp.slope
  warp_aff : UniformZ r.b f.warp.aff
  warp_g : UniformZ r.b f.warp.g
  warp_plus : UniformZ r.b f.warp.plus
  warp_minus : UniformZ r.b f.warp.minus
  leg : UniformZ r.b f.leg
  theta : UniformZ r.b f.theta
  shine : UniformZ r.b f.shine
  canvas : UniformZ r.b f.canvas
  hinge : UniformZ r.b f.hinge
  skew : Strip r (Function.uncurry f.skew)
  unskew : Strip r (Function.uncurry f.unskew)
  drift : Strip r (Function.uncurry f.drift)
  undrift : Strip r (Function.uncurry f.undrift)
  knit : UniformZ r.b f.knit
  fine : UniformZ r.b f.fine
  u : Strip r (Function.uncurry f.u)
  q : UniformZ r.b f.q
  p : UniformZ r.b f.p
  w : Strip r (Function.uncurry f.w)
  pol : Strip r (Function.uncurry f.pol)
  mesh : UniformZ r.b f.mesh
  enter : Strip r (Function.uncurry f.enter)
  leave : Strip r (Function.uncurry f.leave)
  hit : Strip r (Function.uncurry f.hit)
  send : Strip r (Function.uncurry f.send)
  recv : Strip r (Function.uncurry f.recv)
  jac : Strip r (Function.uncurry f.jac)
  opt : Strip r (Function.uncurry f.opt)
  adapt : Strip r (Function.uncurry f.adapt)

/-- Some cost bounds for a change of patch or core coordinates (possibly
also changing the spectator), starting from lit. -/
structure Motion (f : Wing K) (a : Coord K) (f' : Wing K) (a' : Coord K) (p : ℝ) :
    Prop where
  lit : f'.Lit a'
  light : Price (p - r.b) (f'.chart.light a' - f.chart.light a)
  pos : Price (p - r.b) (f'.chart.pos a' - f.chart.pos a)
  theta : Price (p - r.pitch - r.b) (f'.theta a'.1 - f.theta a.1)
  knit : Price (p - r.stitch - r.b) (f'.knit a'.1 - f.knit a.1)
  fine : Price (p - r.b) (f'.fine a'.1 - f.fine a.1)
  u (z) : Price (p - r.b) (f'.u z a'.1 - f.u z a.1)

/-- Snapshot pickup neighborhood. -/
structure PickUp (f : Wing K) (e : Bool) (clk : K) (j : Branch) (x : K4) : Prop where
  hol : Hol (fun u : K × K4 => f.pick e u.1 j u.2)
    (disc (10 * r.b) clk ×ˢ disc (r.pitch + 10 * r.b) x)
  lip {clk' x' p} : 0 ≤ p → clk' ∈ disc (10 * r.b + p) clk →
    x' ∈ disc (r.pitch + 10 * r.b + p) x →
    (f.pick e clk' j x').1 ∈ disc (r.b + p) (f.pick e clk j x).1 ∧
    (f.pick e clk' j x').2 ∈ disc (r.pitch + p) (f.pick e clk j x).2

/-- Snapshot API. Includes diagram facts for placements. `pick` can be
used for branches of positive share at bright pad.
The provider will need no mast for these facts. -/
structure Rich (f : Wing K) : Prop extends Legal r g f where
  valid : r.Valid
  nominal : Nominal r g
  metric_reg : UniformZ r.b g
  metric_inv_reg : UniformZ r.b (fun x => (g x)⁻¹)
  smooth : f.Smooth r
  twins {a c} : f.Mate a c → f.Twins r a c

  posed {z a} : z ∈ r.band (-1) 1 → f.Lit a → f.Posed r g z a
  posed_hol {z a} : z ∈ r.window → f.Lit a →
    PoseHol (fun _ => f) (fun _ => g) Prod.fst Prod.snd
      (disc r.offset z ×ˢ disc (100 * r.b) a)

  motion {a a' p} : f.Lit a → a' ∈ disc r.b a → Price p (a' - a) →
    Motion r f a f a' p
  u_motion {a} : f.Lit a → ∀ {p} {z z' : K}, Price p (z' - z) →
    Price (p + r.pitch - r.b) (f.u z' a.1 - f.u z a.1)

  rose {e clk a} : f.Lit a → f.leaf e clk a.1 ∈ r.window →
    Nonempty (f.Rose r e clk a.1)
  lit_disc {a a'} : f.Lit a → a' ∈ disc r.b a → f.Lit a'
  lit_enter (z a) : f.Lit (f.enter z a) ↔ f.Lit a
  lit_leave (z a) : f.Lit (f.leave z a) ↔ f.Lit a

  bright_pad {a} : f.Lit a → ∀ z, Bright (f.chart.pad (f.hit z a))
  canvas_pad {a} : 0 < f.canvas a → ∀ z, High 0 (f.chart.pad (f.hit z a) - 1)

  read_place {e clk x z a} : f.Places e clk x z a →
    f.read e clk (f.enter z a) = z
  pick {x j} : Bright (f.chart.pad x) → 0 < f.chart.share j x →
    ∀ e clk, f.Places e clk x (f.pick e clk j x).1 (f.pick e clk j x).2
  mate {e clk x z a z' a'} : f.Places e clk x z a → f.Places e clk x z' a' →
    f.Mate a a' ∧ IntK (z - z')
  pickup {x j} : Bright (f.chart.pad x) → Bright (f.chart.share j x) →
    ∀ e clk, f.PickUp r e clk j x

end Wing

open Wing

namespace Stave

/-- Snapshot API. Wing separation in the tiled case uses a mast
certifying compatibility between the wings. -/
structure Rich (r : Gear) (g : K4 → M4) (s : Stave K) : Prop extends Legal r g s where
  pen (e) : (s.wing e).Rich r g
  flag : UniformZ r.b s.sail.flag
  freq : UniformZ r.b s.sail.freq
  separate (mast : r.tiled = true → ∃ m : Mast, m.Legal r s)
      {e e' clk x z z' a a'} :
    (s.wing e).Places e clk x z a →
    (s.wing e').Places e' clk x z' a' →
    z ∈ r.positive → z' ∈ r.positive → e = e'

end Stave

namespace Wing

/-! ## Joint facts -/

variable {ρ : Type}
local notation "V" => (ρ → K)

/-- Family variation for one wing. -/
structure Varies (r : Gear) (g : V → K4 → M4) (f : V → Wing K) : Prop where
  mesh : UniformZ r.b (fun x : V × Launch K => (f x.1).mesh x.2)
  enter : Strip r (fun x : K × V × Coord K => (f x.2.1).enter x.1 x.2.2)
  leave : Strip r (fun x : K × V × Coord K => (f x.2.1).leave x.1 x.2.2)
  hit : Strip r (fun x : K × V × Coord K => (f x.2.1).hit x.1 x.2.2)
  send : Strip r (fun x : K × V × Coord K => (f x.2.1).send x.1 x.2.2)
  recv : Strip r (fun x : K × V × Coord K => (f x.2.1).recv x.1 x.2.2)
  jac : Strip r (fun x : K × V × Coord K => (f x.2.1).jac x.1 x.2.2)
  opt : Strip r (fun x : K × V × Coord K => (f x.2.1).opt x.1 x.2.2)
  adapt : Strip r (fun x : K × V × Coord K => (f x.2.1).adapt x.1 x.2.2)

  posed_hol {z v a} : z ∈ r.window → (f v).Lit a →
    PoseHol (fun x : K × V × Coord K => f x.2.1) (fun x => g x.2.1)
      Prod.fst (fun x => x.2.2) (disc r.offset z ×ˢ disc (100 * r.b) (v, a))
  motion {v v' a a' p} : (f v).Lit a → (v', a') ∈ disc r.b (v, a) →
    Price p ((v', a') - (v, a)) → Motion r (f v) a (f v') a' p

  pick_hol {v x j} : Bright ((f v).chart.pad x) → Bright ((f v).chart.share j x) →
    ∀ e clk,
      Hol (fun u : K × V × K4 => (f u.2.1).pick e u.1 j u.2.2)
        (disc (10 * r.b) clk ×ˢ disc (r.pitch + 10 * r.b) (v, x))
  pick_lip {v x j} : Bright ((f v).chart.pad x) → Bright ((f v).chart.share j x) →
    ∀ e {clk clk' v' x' p}, 0 ≤ p → clk' ∈ disc (10 * r.b + p) clk →
      (v', x') ∈ disc (r.pitch + 10 * r.b + p) (v, x) →
      ((f v').pick e clk' j x').1 ∈ disc (r.b + p) ((f v).pick e clk j x).1 ∧
      ((f v').pick e clk' j x').2 ∈ disc (r.pitch + p) ((f v).pick e clk j x).2

end Wing

namespace Stave

/-- Stave geometry kit. -/
class Theory : Prop where
  rich : ∀ [Zoom] {ρ : Type} [Finite ρ] {r : Gear}
    {g : (ρ → K) → K4 → M4} {s : (ρ → K) → Stave K},
    Quality r g s → ∀ v, Rich r (g v) (s v)
  varies : ∀ [Zoom] {ρ : Type} [Finite ρ] {r : Gear}
    {g : (ρ → K) → K4 → M4} {s : (ρ → K) → Stave K},
    Quality r g s → ∀ e, Wing.Varies r g (fun v => (s v).wing e)

namespace Quality
export Stave.Theory (rich varies)
end Quality

end Stave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
