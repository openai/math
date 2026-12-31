module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldProfile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Flown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRoom

/-!
# Chart changes at a glider station

A rectangle with its deck lattice is used to handle *all* the field profiles at a
junction. This includes both active and quiet data. There is one pitch origin, one
dilation. The Cartesian image is a whole collar in the final geometry.

This file gives conditions on the geometry (`Room.Proper`) and common laws for working
with fields in it (`Room.Kit`). It does not require any particular construction of
the stationary pilot. It also has a specification for the quiet geometry (`Whisper`).
See ADS `jbelt` and `janchor` for background.

Variables:

* `u`: Penrose coordinates
* `y`: unscaled moving coordinates
* `q`: final chart coordinates of the gliders
* `x`: Cartesian coordinates

Thus `r.deploy` is `y → q` and `r.pen s` is `u → x`. Both `y` and `u` are rectangle
coordinates; affine torus action and reversal. For `r.pen s` we use deck affine
translations `s.PenDeck`, including full turns of the circuit. "Mount" means deploy
a `u`-field in Cartesian coordinates.

The geometry uses a common width `s.shirt`. Data should vanish toward the edge
of this width if we want the mount to lift or be regular globally.

Given `h : r.Proper s G` use `h.kit` to get the derived laws.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide
open scoped Matrix

section

variable [Zoom] [Request] [Design] [Forecast]

namespace Params

/-- Glider geometry width at a junction. -/
abbrev seam (p : Params) := p.fy ((p.v 241.8)⁻¹)

/-- Sleeve width at a junction. -/
abbrev shirt (p : Params) := p.fy ((p.v 240.8)⁻¹)

/-- Small cost for coordinate changes. -/
abbrev fee (p : Params) := p.fy ((p.v 240.6)⁻¹)

end Params

namespace Stage

variable (s : Stage)

/-- Penrose sleeve. -/
def U : Set K4 := {u | High s.shirt (s.α * u 2)}

/-- Unscaled sleeve. -/
def Y : Set K4 := {y | High s.shirt (y 2)}

/-- Penrose deck displacement. -/
def PenDeck (v : K4) := Deck (s.frame.move v)

/-- Descent condition from the Penrose sleeve. -/
def Desc {A : Type} (f : K4 → A) : Prop :=
  ∀ u ∈ s.U, ∀ v, s.PenDeck v → f (u + v) = f u

end Stage

namespace Room

variable (r : Room) (s : Stage)

/-- Sleeve in final chart. -/
def Q : Set K4 := {q | High s.shirt (q 2 - r.pJ)}

/-- Cartesian sleeve. -/
def X : Set K4 := {x | High s.shirt (r.ann.pitch x - r.pJ)}

/-- Penrose to Cartesian. -/
def pen (u : K4) := r.φ (dil s.α u)

/-- Any choice of Penrose coordinates. -/
def back (x : K4) := Classical.epsilon fun u => u ∈ s.U ∧ r.pen s u = x

open Classical in
/-- Deploy a function from the Penrose sleeve, zero outside. -/
def mount {A : Type} [Zero A] (f : K4 → A) (x : K4) :=
  if x ∈ r.X s then f (r.back s x) else 0

variable {r s} in
theorem mount_zero {A : Type} [Zero A] (f : K4 → A) {x} (hx : x ∉ r.X s) :
    r.mount s f x = 0 := by
  rw [mount, ite_eq_right hx]

/-! ## Pointwise conversions of tensors between Cartesian and Penrose

Three kinds:
* G: metric or variations
* D: Einstein density
* B: gravitational boundary current (vector density)

The base point `u` parameterizes a point of the overlap (including choice of branch).
For example `fromPenG` takes the Penrose metric at `u` and gives the Cartesian metric at
`pen u`. `pullG` is a whole-field version for `toPenG`.

We work in four dimensions; the metric normalization is reflected in the other
weights. The cosmological term should be scaled opposite to the metric.

`E` could be `K` or complexified.
-/

/-- Jacobian from Penrose to Cartesian. -/
def boost (u : K4) := T.Glide.jac (r.pen s) u

/-- Jacobian inverse. -/
def lower (u : K4) := (r.boost s u)⁻¹

/-- Absolute Jacobian. -/
def tick (u : K4) := |(r.boost s u).det|

/-- Metric normalization. -/
def norm := ((r.len * s.α) ^ 2)⁻¹

section

variable {E : Type} [CommRing E] [Algebra K E] (u : K4)
local notation "M" => Matrix (Fin 4) (Fin 4) E
local notation "V" => Fin 4 → E
local notation "B" => Matrix.map (boost r s u) (algebraMap K E)
local notation "L" => Matrix.map (lower r s u) (algebraMap K E)

/-- Scaled left and right multiplication. -/
def sandwich (c : K) (D F : M) : M →ₗ[E] M where
  toFun H := c • (D * H * F)
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

/-- Scaled vector action. -/
def scaledAction (c : K) (D : M) : V →ₗ[E] V where
  toFun H := c • (D *ᵥ H)
  map_add' _ _ := by rw [Matrix.mulVec_add, smul_add]
  map_smul' _ _ := by rw [Matrix.mulVec_smul, smul_comm]; rfl

def toPenG : M →ₗ[E] M := sandwich (r.norm s) Bᵀ B
def fromPenG : M →ₗ[E] M := sandwich ((r.norm s)⁻¹) Lᵀ L

def toPenD : M →ₗ[E] M := sandwich (r.tick s u) L Lᵀ
def fromPenD : M →ₗ[E] M := sandwich ((r.tick s u)⁻¹) B Bᵀ

def toPenB : V →ₗ[E] V := scaledAction (r.norm s * r.tick s u) L
def fromPenB : V →ₗ[E] V := scaledAction ((r.norm s * r.tick s u)⁻¹) B

theorem toPenG_apply (H : M) :
    r.toPenG s u H = r.norm s • (Bᵀ * H * B) := rfl

theorem fromPenG_apply (H : M) :
    r.fromPenG s u H = (r.norm s)⁻¹ • (Lᵀ * H * L) := rfl

theorem toPenD_apply (H : M) :
    r.toPenD s u H = r.tick s u • (L * H * Lᵀ) := rfl

theorem fromPenD_apply (H : M) :
    r.fromPenD s u H = (r.tick s u)⁻¹ • (B * H * Bᵀ) := rfl

theorem toPenB_apply (H : V) :
    r.toPenB s u H = (r.norm s * r.tick s u) • (L *ᵥ H) := rfl

theorem fromPenB_apply (H : V) :
    r.fromPenB s u H = (r.norm s * r.tick s u)⁻¹ • (B *ᵥ H) := rfl

def pullG (g : K4 → M) : K4 → M := fun z => r.toPenG s z (g (r.pen s z))

end

/-! ## Geometric hypotheses -/

open Ultra in
/-- Chart data themselves. The raw branch condition at the end allows descent with
liftability, even with no price estimate on the field being descended. No liftability
assumption on `back`. -/
structure WellCut (G : Rest) : Prop where
  valid : s.Valid
  regular : r.ann.Regular s.seam
  len : Pos s.seam r.len
  x_lo : mon (s.fy s.w) / 2 ≤ r.xJ
  x_hi : r.xJ ≤ 2 * mon (s.fy s.w)
  deploy_maps {y} : y ∈ s.Y → r.deploy y ∈ r.Q s
  fold_maps {q} : q ∈ r.Q s → r.fold q ∈ s.Y
  deploy_fold {q} : q ∈ r.Q s → r.deploy (r.fold q) = q
  fold_deploy {y} : y ∈ s.Y → r.fold (r.deploy y) = y
  deploy_rate : ShiftRate s.shirt s.Y r.deploy
  fold_rate : ShiftRate s.shirt (r.Q s) r.fold
  deploy_shift {y v : K4} : y ∈ s.Y → v 2 = 0 → Turn (v 3) →
    r.deploy (y + v) = r.deploy y + s.frame.move (dil s.α⁻¹ v)
  deploy_rev {y} : y ∈ s.Y → r.deploy (rev y) = rev (r.deploy y)
  metric {y} : y ∈ s.Y → (r.len ^ 2)⁻¹ • T.Glide.pull r.ann.gCart r.φ y = G.g y
  selector : ∃ F : Hy ((Fin 4 → ℝ) → Fin 4 → ℝ), ∀ x ∈ r.X s,
    ∀ a : Hy (Fin 4 → ℝ), Reads x a →
    ∃ y ∈ s.Y, r.φ y = x ∧ Reads y (F a)

/-- Normal displacement and discrepancy. -/
structure Placement : Prop where
  deploy_diff {y} : y ∈ s.Y → Price (-s.fee) (r.deploy y - s.frame.move (dil s.α⁻¹ y))
  deploy_n {y} : y ∈ s.Y →
    |r.deploy y 2 - (r.pJ - y 2)| ≤ |y 2| / 10 + mon (s.fy (s.cost / 2))
  deploy_anti {y z} : y ∈ s.Y → z ∈ s.Y → (∀ i, i ≠ 2 → y i = z i) →
    y 2 ≤ z 2 → r.deploy z 2 ≤ r.deploy y 2
  deploy_s {y} : y ∈ s.Y →
    |r.deploy y 3 - y 3| ≤ |y 2| + mon (s.fy (s.cost / 2))
  deploy_ξ {y t} : y ∈ s.Y → Price t (y 2) →
    Price (min (s.fy (s.cost / 2)) (2 * t - s.fee)) (r.pJ - r.deploy y 2 - y 2 / s.ξ (y 3))

/-- Two tangent estimates close to the station (the first calibrated to give the
derivative of the phase along actual gliders). -/
structure Velocities : Prop where
  glider (q : K4) :
    let d := (r.pJ - q 2) / s.α
    let v := T.Glide.jac r.fold q *ᵥ r.ann.vel q
    Price (s.fy (-0.01)) d →
    Price (s.fy 0.25) (v 0 / s.α - d * difZ s.W (q 3) 1) ∧
    Price (s.fy 0.25) (v 1 / s.α ^ 2 +
      d ^ 2 / 2 * difZ (fun σ => difZ s.ξ σ 1 * s.ξ σ + s.W σ) (q 3) 1)
  pocket (z v : K4) :
    let q := r.ann.pocket z
    Price (s.fy (-0.01)) ((r.pJ - q 2) / s.α) →
    Price 0 v → pair (r.ann.gPocket z) v v = 0 →
    Low (s.fy (s.b' / 1000)) (v 2) →
    Low (s.fy (s.b' / 100))
      ((T.Glide.jac r.fold q *ᵥ (T.Glide.jac r.ann.pocket z *ᵥ v)) 1)

/-- Room geometric hypotheses with stationary pilot `G`. -/
structure Proper (G : Rest) : Prop
    extends WellCut r s G, Placement r s, Velocities r s

/-! ## Derived laws -/

/-- Cheapness before Penrose dilation. -/
structure Cheap (S : Set K4) (f : K4 → K4) : Prop where
  rate : ShiftRate s.fee S f
  lip {x x' t} : x ∈ S → 0 ≤ t → x' ∈ disc (t + s.fee) x → f x' ∈ disc t (f x)
  jac_adapted : Adapted s.fee S (T.Glide.jac f)
  det_ne {x} : x ∈ S → (T.Glide.jac f x).det ≠ 0
  jac_price {x} : x ∈ S → Price (-s.fee) (T.Glide.jac f x)
  inv_price {x} : x ∈ S → Price (-s.fee) ((T.Glide.jac f x)⁻¹)

/-- Basic neighborhoods and cheapness. -/
structure LocalKit : Prop where
  disc_U {u} : u ∈ s.U → disc s.fee u ⊆ s.U
  disc_Y {y} : y ∈ s.Y → disc s.fee y ⊆ s.Y
  disc_Q {q} : q ∈ r.Q s → disc s.fee q ⊆ r.Q s
  disc_X {x} : x ∈ r.X s → disc s.fee x ⊆ r.X s
  Q_quiet {q} : q ∈ r.Q s → r.ann.Quiet (q 2)
  Q_band : r.Q s ⊆ r.ann.band
  X_tube : r.X s ⊆ r.ann.tube
  φ_rate : ShiftRate (2 * s.shirt) s.Y r.φ
  φ_maps {y} : y ∈ s.Y → r.φ y ∈ r.X s
  φ_onto {x} : x ∈ r.X s → ∃ y ∈ s.Y, r.φ y = x
  pitch_φ {y} : y ∈ s.Y → r.ann.pitch (r.φ y) = r.deploy y 2
  deploy_cheap : Cheap s s.Y r.deploy
  fold_cheap : Cheap s (r.Q s) r.fold
  φ_cheap : Cheap s s.Y r.φ

/-- Local section of `pen`. Increments after dilating back to unscaled units are cheap. -/
structure PenBranch (u : K4) (k : K4 → K4) : Prop where
  base : k (r.pen s u) = u
  lifts : LiftsOn k (disc s.fee (r.pen s u))
  hol : Hol k (disc s.fee (r.pen s u))
  mem {x} : x ∈ disc s.fee (r.pen s u) → k x ∈ s.U
  right {x} : x ∈ disc s.fee (r.pen s u) → r.pen s (k x) = x
  diff {t x} : 0 ≤ t → x ∈ disc (t + s.fee) (r.pen s u) → High t (dil s.α (k x - u))

/-- Penrose change of coordinates. -/
structure CoordKit : Prop where
  pen_maps {u} : u ∈ s.U → r.pen s u ∈ r.X s
  pen_onto {x} : x ∈ r.X s → ∃ u ∈ s.U, r.pen s u = x
  pen_eq {u v} : u ∈ s.U → v ∈ s.U →
    (r.pen s u = r.pen s v ↔ s.PenDeck (u - v))
  pen_shift {u v : K4} : u ∈ s.U → v 2 = 0 → Turn (v 3) →
    r.pen s (u + v) = AxK.shiftT (s.frame.t v) (AxK.rot (s.frame.z v) (r.pen s u))
  pen_rev {u} : u ∈ s.U → r.pen s (rev u) = AxK.rev (r.pen s u)
  pen_desc : s.Desc (r.pen s)
  penDeck_iff (v) : s.PenDeck v ↔
    (∃ a b k, IntK k ∧ v = shift4 a b k) ∧ s.frame.t v = 0 ∧ Turn (s.frame.z v)
  pen_rate : ShiftRate s.fee s.U (r.pen s)
  back_spec {x} : x ∈ r.X s → r.back s x ∈ s.U ∧ r.pen s (r.back s x) = x
  pen_branch {u} : u ∈ s.U → ∃ k, r.PenBranch s u k

/-- Deploying fields from Penrose coordinates.

`glue_*` are to upgrade liftability on a sleeve to global liftability,
provided the support has slightly narrower width. -/
structure MountKit : Prop where
  liftsOn_of_pen {A B R S : Type} [Reps A R] [Reps B S]
      {Z : Set A} {g : A × K4 → B} :
    LiftsOn (fun z => g (z.1, r.pen s z.2)) (Z ×ˢ s.U) → LiftsOn g (Z ×ˢ r.X s)
  glue_cart {A B R S : Type} [Reps A R] [Reps B S] [Zero B]
      {Z : Set A} {g : A × K4 → B} {p : ℝ} :
    LiftsOn g (Z ×ˢ r.X s) → s.shirt < p →
    (∀ a ∈ Z, ∀ x, g (a, x) ≠ 0 → Price p (r.ann.pitch x - r.pJ)) →
    LiftsOn g (Z ×ˢ Set.univ)
  glue_pen {A B R S : Type} [Reps A R] [Reps B S] [Zero B]
      {Z : Set A} {g : A × K4 → B} {p : ℝ} :
    LiftsOn g (Z ×ˢ s.U) → s.shirt < p →
    (∀ a ∈ Z, ∀ u, g (a, u) ≠ 0 → Price p (s.α * u 2)) →
    LiftsOn g (Z ×ˢ Set.univ)
  mount_pen {A : Type} [Zero A] {f : K4 → A} {u} :
    s.Desc f → u ∈ s.U → r.mount s f (r.pen s u) = f u
  mount_lifts {A R : Type} [Reps A R] [Zero A] {f : K4 → A} :
    s.Desc f → LiftsOn f s.U → LiftsOn (r.mount s f) (r.X s)
  mount_global {A R : Type} [Reps A R] [Zero A] {f : K4 → A} {p : ℝ} :
    s.Desc f → LiftsOn f s.U → s.shirt < p →
    (∀ u ∈ s.U, f u ≠ 0 → Price p (s.α * u 2)) →
    Lifts (r.mount s f)
  mount_uniform {A R : Type} [Reps A R] [Arcs A] [Zero A] {f : K4 → A} {w p : ℝ} :
    s.Desc f → 0 ≤ w → Adapted w s.U f → s.shirt < p →
    (∀ u ∈ s.U, f u ≠ 0 → Price p (s.α * u 2)) →
    UniformZ (w + s.fy 2) (r.mount s f)

/-- Blocks for tensor transformations. `*_unscaled` says the block is adapted
on the wider (unscaled) geometry. -/
structure BlockKit : Prop where
  pen_nice {u} : u ∈ s.U → Cal.niceV (r.pen s) u
  boost_det {u} : u ∈ s.U → (r.boost s u).det ≠ 0
  tick_pos {u} : u ∈ s.U → 0 < r.tick s u
  norm_pos : 0 < r.norm s

  boost_price {u} : u ∈ s.U → Price (-s.fee) (r.boost s u)
  lower_price {u} : u ∈ s.U → Price (s.fy (-1)) (r.lower s u)
  tick_price {u} : u ∈ s.U → Price (s.fy (2 * (1 - s.β)) - s.fee) (r.tick s u)
  tick_inv_price {u} : u ∈ s.U → Price (s.fy (-2)) ((r.tick s u)⁻¹)
  norm_price : Price (s.fy (-1)) (r.norm s)
  norm_inv_price : Price (s.fy (1 - s.β) - s.fee) ((r.norm s)⁻¹)

  boost_adapted : Adapted s.fee s.U (r.boost s)
  lower_adapted : Adapted s.fee s.U (r.lower s)
  tick_adapted : Adapted s.fee s.U (r.tick s)
  tick_inv_adapted : Adapted s.fee s.U (fun u => (r.tick s u)⁻¹)
  boost_unscaled : Adapted s.fee s.Y (fun y => r.boost s (dil s.α⁻¹ y))
  lower_unscaled : Adapted s.fee s.Y (fun y => r.lower s (dil s.α⁻¹ y))
  tick_unscaled : Adapted s.fee s.Y (fun y => r.tick s (dil s.α⁻¹ y))
  tick_inv_unscaled : Adapted s.fee s.Y (fun y => (r.tick s (dil s.α⁻¹ y))⁻¹)

  boost_desc : s.Desc (r.boost s)
  lower_desc : s.Desc (r.lower s)
  tick_desc : s.Desc (r.tick s)
  boost_shift {u v : K4} : u ∈ s.U → v 2 = 0 → Turn (v 3) →
    r.boost s (u + v) = AxK.rotM (s.frame.z v) * r.boost s u
  lower_shift {u v : K4} : u ∈ s.U → v 2 = 0 → Turn (v 3) →
    r.lower s (u + v) = r.lower s u * (AxK.rotM (s.frame.z v))ᵀ
  tick_shift {u v : K4} : u ∈ s.U → v 2 = 0 → Turn (v 3) → r.tick s (u + v) = r.tick s u
  boost_rev {u} : u ∈ s.U →
    r.boost s (rev u) = AxK.revM * r.boost s u * Matrix.diagonal revWeight
  lower_rev {u} : u ∈ s.U →
    r.lower s (rev u) = Matrix.diagonal revWeight * r.lower s u * AxK.revM
  tick_rev {u} : u ∈ s.U → r.tick s (rev u) = r.tick s u

open EE.Spot Filter Cal in
/-- Covariance and pilot identification. All stated in field terms. -/
structure TensorKit (G : Rest) : Prop where
  pullG_ann {u} : u ∈ s.U → r.pullG s r.ann.gCart u = (G.pen s.α).g u
  pullG_metric {u} {g : Metric} : u ∈ s.U → IsMetricAt g (r.pen s u) →
    IsMetricAt (r.pullG s g) u
  pullG_vol {u} {g : Metric} : u ∈ s.U → IsMetricAt g (r.pen s u) →
    vol (r.pullG s g) u = (r.norm s ^ 2 * r.tick s u) * vol g (r.pen s u)
  pullG_density (Λ : K) {u} {g : Metric} : u ∈ s.U → IsMetricAt g (r.pen s u) →
    density ((r.norm s)⁻¹ * Λ) (vol (r.pullG s g)) (r.pullG s g) u =
    r.toPenD s u (density Λ (vol g) g (r.pen s u))
  pullG_boundary {u} {g h : Metric} : u ∈ s.U → IsMetricAt g (r.pen s u) →
    niceM h (r.pen s u) → (∀ᶠ x in hood (r.pen s u), (h x).IsSymm) →
    boundary (vol (r.pullG s g)) (r.pullG s g) (r.pullG s h) u =
    r.toPenB s u (boundary (vol g) g h (r.pen s u))

/-- Derived room laws. Also includes derived algebraic lemmas, for instance
`kit.to_from_G`. -/
structure Kit (G : Rest) : Prop extends
    LocalKit r s, CoordKit r s, MountKit r s, BlockKit r s, TensorKit r s G

end Room

end

/-- Chart interface. -/
class RoomTheory : Prop where
  kit [Zoom] [Request] [Design] [Forecast] {r : Room} {s : Stage} {G : Rest} :
    r.Proper s G → r.Kit s G

namespace Room

variable [Zoom] [Request] [Design] [Forecast]

theorem Proper.kit [RoomTheory] {r : Room} {s : Stage} {G : Rest}
    (h : r.Proper s G) : r.Kit s G :=
  RoomTheory.kit h

/-! ## Further conditions at a junction -/

/-- Relation to the naked glider geometry, before training of the pilot.
`pull` uses no unit conversion. -/
structure Hatched (r : Room) (s : Stage) (b : Spine K) : Prop where
  deploy {y} : y ∈ s.Y →
    Price (s.fy (0.75 * s.cost)) (r.deploy y - b.moveChart r.pJ y)
  pull {q} : q ∈ r.Q s → Price (s.fy (0.75 * s.cost))
    (T.Glide.pull r.ann.gCart r.ann.chart q - T.Glide.pull b.gCart b.chart q)
  cart {q} : q ∈ r.Q s → Price (s.fy (0.9 * s.cost))
    (r.ann.gCart (r.ann.chart q) - b.gCart (r.ann.chart q))
  cart' {q} : q ∈ r.Q s → Price (s.fy (0.9 * s.cost))
    (r.ann.gCart (r.ann.chart q) - b.gCart (b.chart q))
  chart {q} : q ∈ r.Q s → Price (s.fy s.cost) (r.ann.chart q - b.chart q)

/-- Width for the quiet geometry (unscaled). -/
def hushWidth (s : Stage) : Fin 4 → ℝ :=
  fun i => if i = 2 then s.fy (1.1 * s.w) else s.fy (0.5 * s.b')

/-- Quiet geometry: regularity, lattice, vacuum, comparison to hot pilot. -/
structure Hushed (s : Stage) (G : Rest) (g : Metric) : Prop where
  lifts : Lifts g
  hol (y) : Hol g (box (hushWidth s) y)
  sym : SymF g
  rev : revF g = g
  lattice (y a b k) : IntK k → IntK (s.fast * (s.ct * a / (2 * K.pi) + s.τ * k)) →
    g (y + shift4 a b k) = g y
  metric (y) : EE.Spot.IsMetricAt g y
  vacuum {y : K4} : High (s.fy (0.31 * s.w)) (y 2) → EE.Spot.einstein G.lam g y = 0
  ricci {y : K4} : High (s.fy (0.31 * s.w)) (y 2) → EE.Spot.ricci g y = G.lam • g y
  close : Price (s.fy (s.v 239.9)) (g - G.g)

/-- Quiet geometry: metric `b` (beacon) in Gaussian gauge and a version `shh`.
Agreement toward the quiet edge. Both in *unscaled* coordinates. -/
structure Whisper (s : Stage) (G : Rest) (b shh : Metric) : Prop where
  beacon : Hushed s G b
  quiet : Hushed s G shh
  gaussian : ({ G with g := b } : Rest).Gaussian
  uniform : UniformZ (s.fy (0.5 * s.b')) b
  agree {y : K4} : Price (s.fy (1.09 * s.w)) (y 2) → shh y = b y

end Room

/-! ## Tensor algebra -/

namespace Room

variable [Zoom]
variable {E : Type} [CommRing E] [Algebra K E]
local notation "M" => Matrix (Fin 4) (Fin 4) E
local notation "V" => Fin 4 → E

theorem sandwich_symm {c : K} {D F H : M} (hH : H.IsSymm) (h : Fᵀ = D) :
    (sandwich c D F H).IsSymm := by
  subst D
  change (c • (Fᵀ * H * F)).IsSymm
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    hH, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem sandwich_cancel {c c' : K} {D F D' F' : M}
    (hc : c * c' = 1) (hd : D * D' = 1) (hf : F' * F = 1) (H : M) :
    sandwich c D F (sandwich c' D' F' H) = H := by
  change c • (D * (c' • (D' * H * F')) * F) = H
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc, one_smul,
    ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, hd, Matrix.one_mul,
    Matrix.mul_assoc, hf, Matrix.mul_one]

theorem scaledAction_cancel {c c' : K} {D D' : M} (hc : c * c' = 1) (hd : D * D' = 1) (H : V) :
    scaledAction c D (scaledAction c' D' H) = H := by
  change c • (D *ᵥ (c' • (D' *ᵥ H))) = H
  rw [Matrix.mulVec_smul, smul_smul, hc, one_smul,
    Matrix.mulVec_mulVec, hd, Matrix.one_mulVec]

variable [Request] [Design] [Forecast] (r : Room) (s : Stage) (u : K4)

theorem toPenG_symm {H : M} (h : H.IsSymm) : (r.toPenG s u H).IsSymm :=
  sandwich_symm h rfl

theorem fromPenG_symm {H : M} (h : H.IsSymm) : (r.fromPenG s u H).IsSymm :=
  sandwich_symm h rfl

theorem toPenD_symm {H : M} (h : H.IsSymm) : (r.toPenD s u H).IsSymm :=
  sandwich_symm h (Matrix.transpose_transpose _)

theorem fromPenD_symm {H : M} (h : H.IsSymm) : (r.fromPenD s u H).IsSymm :=
  sandwich_symm h (Matrix.transpose_transpose _)

namespace BlockKit

variable {r s u} (h : r.BlockKit s)
include h

theorem boost_lower (hu : u ∈ s.U) : r.boost s u * r.lower s u = 1 :=
  Matrix.mul_nonsing_inv _ (h.boost_det hu).isUnit

theorem lower_boost (hu : u ∈ s.U) : r.lower s u * r.boost s u = 1 :=
  Matrix.nonsing_inv_mul _ (h.boost_det hu).isUnit

local notation "B" => Matrix.map (boost r s u) (algebraMap K E)
local notation "L" => Matrix.map (lower r s u) (algebraMap K E)

theorem boost_lower_map (hu : u ∈ s.U) : B * L = 1 := by
  rw [← Matrix.map_mul, h.boost_lower hu]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem lower_boost_map (hu : u ∈ s.U) : L * B = 1 := by
  rw [← Matrix.map_mul, h.lower_boost hu]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem to_from_G (hu : u ∈ s.U) (H : M) : r.toPenG s u (r.fromPenG s u H) = H := by
  refine sandwich_cancel (mul_inv_cancel₀ h.norm_pos.ne') ?_ (h.lower_boost_map hu) H
  rw [← Matrix.transpose_mul, h.lower_boost_map hu, Matrix.transpose_one]

theorem from_to_G (hu : u ∈ s.U) (H : M) : r.fromPenG s u (r.toPenG s u H) = H := by
  refine sandwich_cancel (inv_mul_cancel₀ h.norm_pos.ne') ?_ (h.boost_lower_map hu) H
  rw [← Matrix.transpose_mul, h.boost_lower_map hu, Matrix.transpose_one]

theorem to_from_D (hu : u ∈ s.U) (H : M) : r.toPenD s u (r.fromPenD s u H) = H := by
  refine sandwich_cancel (mul_inv_cancel₀ (h.tick_pos hu).ne') (h.lower_boost_map hu) ?_ H
  rw [← Matrix.transpose_mul, h.lower_boost_map hu, Matrix.transpose_one]

theorem from_to_D (hu : u ∈ s.U) (H : M) : r.fromPenD s u (r.toPenD s u H) = H := by
  refine sandwich_cancel (inv_mul_cancel₀ (h.tick_pos hu).ne') (h.boost_lower_map hu) ?_ H
  rw [← Matrix.transpose_mul, h.boost_lower_map hu, Matrix.transpose_one]

theorem to_from_B (hu : u ∈ s.U) (H : V) : r.toPenB s u (r.fromPenB s u H) = H :=
  scaledAction_cancel (mul_inv_cancel₀ (mul_pos h.norm_pos (h.tick_pos hu)).ne') (h.lower_boost_map hu) H

theorem from_to_B (hu : u ∈ s.U) (H : V) : r.fromPenB s u (r.toPenB s u H) = H :=
  scaledAction_cancel (inv_mul_cancel₀ (mul_pos h.norm_pos (h.tick_pos hu)).ne') (h.boost_lower_map hu) H

end BlockKit

end Room

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
