module

public import OAI.Analysis.AsymptoticField.ConormalBounds.Algebra
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.Point
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayerExponents
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PolarDefinition


open OAI.Analysis.AsymptoticField.ConormalBounds OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip
open Analysis.AsymptoticField Set
variable [Scale]

/-- Guide height. -/
def topZ : 𝓡 := 0.97

/-- Horizontal radius. -/
def L (x : AsymptoticVector3) : 𝓡 := clen (hor x)

/-- Product of signed distances to the guides. -/
def gapScale (z : 𝓡) : 𝓡 := (topZ - z) * (topZ + z)

def K (x : AsymptoticVector3) : 𝓡 := gapScale (x 2)

/-- Box lengths. -/
def len (x : AsymptoticVector3) (i : Fin 3) : 𝓡 := if i = 2 then K x else L x

@[simp] theorem len_0 (x : AsymptoticVector3) : len x 0 = L x := rfl
@[simp] theorem len_1 (x : AsymptoticVector3) : len x 1 = L x := rfl
@[simp] theorem len_2 (x : AsymptoticVector3) : len x 2 = K x := rfl

/-- Short scale. -/
abbrev shortLen (x : AsymptoticVector3) : ℝ := min ‖L x‖ ‖K x‖

/-- Long scale. -/
abbrev longLen (x : AsymptoticVector3) : ℝ := max ‖L x‖ ‖K x‖

/-- Convert tangent vectors from box to physical coordinates. -/
def S (x : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  ContinuousLinearMap.pi fun i => len x i • ContinuousLinearMap.proj i

/-- Convert tangent vectors from physical to box coordinates. -/
def Sinv (x : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  ContinuousLinearMap.pi fun i => (len x i)⁻¹ • ContinuousLinearMap.proj i

theorem S_apply (x v : AsymptoticVector3) (i) : S x v i = len x i * v i := rfl
theorem Sinv_apply (x v : AsymptoticVector3) (i) : Sinv x v i = (len x i)⁻¹ * v i := rfl

theorem S_asymptoticUnitVec (x i) : S x (asymptoticUnitVec i) = len x i • asymptoticUnitVec i := by
  ext j
  by_cases h : j = i <;> simp [S_apply, asymptoticUnitVec, h]

/-- Position of `v` in the box at `x`. -/
def pos (x v : AsymptoticVector3) : AsymptoticVector3 := x + S x v

/-- Coordinates of `y` in the box at `x`. -/
def coord (x y : AsymptoticVector3) : AsymptoticVector3 := Sinv x (y - x)

@[simp] theorem pos_zero (x : AsymptoticVector3) : pos x 0 = x := by simp [pos]
@[simp] theorem coord_self (x : AsymptoticVector3) : coord x x = 0 := by simp [coord]

/-- Open unit box. -/
def cell (x : AsymptoticVector3) : Set AsymptoticVector3 := {y | ‖coord x y‖ < 1}

/-- Open norm unit ball for boxes. -/
abbrev small : Set AsymptoticVector3 := Metric.ball 0 1

/-- A position of positive thickness, off the axis, with horizontal radius
of norm at most one (the thickness automatically has norm at most one). -/
structure Spot (x : AsymptoticVector3) : Prop where
  horiz : 0 < L x
  vert : 0 < K x
  horiz_le : ‖L x‖ ≤ 1

theorem Spot.len_pos {x : AsymptoticVector3} (h : Spot x) (i) : 0 < len x i := by
  unfold len
  split
  · exact h.vert
  · exact h.horiz

theorem Spot.Sinv_S {x : AsymptoticVector3} (h : Spot x) (v) : Sinv x (S x v) = v := by
  ext i
  rw [Sinv_apply, S_apply, inv_mul_cancel_left₀ (h.len_pos _).ne']

theorem Spot.S_Sinv {x : AsymptoticVector3} (h : Spot x) (v) : S x (Sinv x v) = v := by
  ext i
  rw [S_apply, Sinv_apply, mul_inv_cancel_left₀ (h.len_pos _).ne']

theorem Spot.pos_coord {x : AsymptoticVector3} (h : Spot x) (y) : pos x (coord x y) = y := by
  simp [pos, coord, h.S_Sinv]

theorem Spot.coord_pos {x : AsymptoticVector3} (h : Spot x) (v) : coord x (pos x v) = v := by
  simp [coord, pos, h.Sinv_S]

theorem Spot.pos_mem_cell {x v : AsymptoticVector3} (h : Spot x) : pos x v ∈ cell x ↔ ‖v‖ < 1 := by
  change ‖_‖ < 1 ↔ _
  rw [h.coord_pos]

/-!
## Scales at the guides

The boolean `true` stands for the upper guide.
-/

def guideZ (b : Bool) : 𝓡 := if b then topZ else -topZ

/-- Disk coordinates on a guide. -/
def atGuide (r : 𝓡) (b : Bool) (x : AsymptoticVector2) : AsymptoticVector3 :=
  mk3 (r • x) (guideZ b)

@[simp] theorem hor_atGuide (r b x) : hor (atGuide r b x) = r • x := hor_mk3 _ _
@[simp] theorem atGuide_two (r b x) : atGuide r b x 2 = guideZ b := rfl

/-! ## Charts and node data -/

/-- One tangent-plane chart, in box coordinates. `i` is chosen so the
normal `n` is normalized there (a short direction). -/
structure Patch where
  i : Fin 3
  n : AsymptoticVector3 → AsymptoticVector3

/-- Tangent fields; with the normalization of `n`, these span its kernel. -/
def Patch.tg (p : Patch) (j : Fin 3) (v : AsymptoticVector3) : AsymptoticVector3 :=
  asymptoticUnitVec j - p.n v j • asymptoticUnitVec p.i

/-- Data for node-local estimates. Only marked points matter; in particular
`patch` need only be populated in **safe** cells (away from caps).
No near-internality is stipulated here. -/
structure Shape where
  /-- A fixed radius constant. -/
  radius : 𝓡
  /-- Radial scale on both guides. -/
  m : 𝓡
  mark : AsymptoticVector3 → Prop
  cap : AsymptoticVector3 → Prop
  patch : AsymptoticVector3 → Patch

/-- Determines (via the gauge) the scale of the far cutoff
in the frame construction. -/
def Shape.height (s : Shape) (x : AsymptoticVector3) : ℝ :=
  max ‖K x‖ ‖s.m‖

/-- A smooth scale computing `Shape.height` in the active region; identically
one if `s.m = 1` (e.g. at horizontal nodes). -/
def Shape.gauge (s : Shape) (x : AsymptoticVector3) : 𝓡 :=
  csqrt (s.m ^ 2 + ((1 - s.m) * K x) ^ 2)

/-- The box slope acting on vectors in physical coordinates. -/
def Shape.row (s : Shape) (x v : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] 𝓡 :=
  (dotProductBilin 𝓡 𝓡 ((s.patch x).n v)).toContinuousLinearMap.comp (Sinv x)

theorem Shape.row_apply (s : Shape) (x v d) :
    s.row x v d = (s.patch x).n v ⬝ᵥ Sinv x d := rfl

/-- Scaled normal covector at `pos x v` on the non-cap cell based at
`x`. Measured in the isotropic physical norm; since the pivot is
in a shortest direction, this scaling gives it norm one. -/
def Shape.normal (s : Shape) (x v : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] 𝓡 :=
  len x (s.patch x).i • s.row x v

theorem Shape.normal_apply (s : Shape) (x v d) :
    s.normal x v d = len x (s.patch x).i * s.row x v d := rfl

/-- Tangency in physical coordinates. -/
def Shape.tan (s : Shape) (x v : AsymptoticVector3) : Prop :=
  (s.patch x).n 0 ⬝ᵥ Sinv x v = 0

section
variable [Params]

/-- Short differentiation step in *box* coordinates. -/
abbrev fineAxis : 𝓡 := ds (-1) * ps (-1)

namespace Patch

def smallFields : Set (AsymptoticVector3 → AsymptoticVector3) :=
  range fun j _ => fineAxis • asymptoticUnitVec j

/-- Conormal alphabet: small coordinate derivatives and slow tangential derivatives. -/
def fields (p : Patch) : Set (AsymptoticVector3 → AsymptoticVector3) :=
  smallFields ∪ range fun j v => ts (-1) • p.tg j v

/-- Slope control: one ordinary derivative in addition to all conormal words. -/
structure Good (p : Patch) : Prop where
  reg : RegularOn p.n small
  normed : ∀ ⦃v⦄, ‖v‖ < 1 → p.n v p.i = 1
  co : ∀ ⦃v⦄, ‖v‖ < 1 → CoAt p.fields p.n v 1
  co_dirDerivWithin : ∀ j, ∀ ⦃v⦄, ‖v‖ < 1 → CoAt p.fields
    (dirDerivWithin univ (asymptoticUnitVec j) p.n) v 1

end Patch

/-- Local activation mask. In a cap the patch need not be good and
only the ubiquitous small fields are active. Carry a decision on the
flag for convenience (the always-active mask recovers the patch
fields definitionally). -/
structure Mask where
  cap : Prop
  patch : Patch
  test : Decidable cap

def Patch.mask (p : Patch) : Mask := ⟨False, p, .isFalse id⟩
def Shape.mask (s : Shape) (x : AsymptoticVector3) :
    Mask := ⟨s.cap x, s.patch x, Classical.propDecidable _⟩

namespace Mask

def fields (m : Mask) : Set (AsymptoticVector3 → AsymptoticVector3) :=
  @ite _ m.cap m.test Patch.smallFields m.patch.fields

theorem fin (m : Mask) (i) : (fun _ => fineAxis • asymptoticUnitVec i) ∈ m.fields := by
  rw [fields]
  split
  · exact ⟨i, rfl⟩
  · exact .inl ⟨i, rfl⟩

theorem tg {m : Mask} (h : ¬m.cap) (i) :
    (fun z => ts (-1) • m.patch.tg i z) ∈ m.fields := by
  rw [fields, ite_eq_right h]
  exact .inr ⟨i, rfl⟩

theorem cases_fields {m : Mask} {w} (h : w ∈ m.fields) :
    (∃ i, (fun _ => fineAxis • asymptoticUnitVec i) = w) ∨
    (¬m.cap ∧ ∃ i, (fun z => ts (-1) • m.patch.tg i z) = w) := by
  by_cases hc : m.cap
  · rw [fields, ite_eq_left hc] at h; exact .inl h
  · rw [fields, ite_eq_right hc] at h
    exact h.elim .inl (fun ht => .inr ⟨hc, ht⟩)

end Mask

namespace Shape

abbrev fields (s : Shape) (x : AsymptoticVector3) := (s.mask x).fields

theorem fields_safe {s : Shape} {x} (h : ¬s.cap x) :
    s.fields x = (s.patch x).fields :=
  ite_eq_right (c := (s.mask x).cap) h

section
variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Conormal estimate throughout the box.

We require `RegularOn` on the whole box; pointwise CoAt alone wouldn't express
near-internality there. -/
structure Co (s : Shape) (x : AsymptoticVector3) (f : AsymptoticVector3 → Y) (A : ℝ) : Prop where
  reg : RegularOn (fun v => f (pos x v)) small
  jets : ∀ ⦃v⦄, ‖v‖ < 1 → CoAt (s.fields x) (fun w => f (pos x w)) v A

variable {s : Shape} {x : AsymptoticVector3} {f : AsymptoticVector3 → Y} {A B : ℝ}

theorem Co.center (h : s.Co x f A) :
    CoAt (s.fields x) (fun w => f (pos x w)) 0 A :=
  h.jets (by simp)

theorem Co.le (h : s.Co x f A) : ‖f x‖ ≤ A := by
  simpa using h.center.le

theorem Co.nonneg (h : s.Co x f A) : 0 ≤ A := h.center.nonneg

theorem Co.mono (h : s.Co x f A) (hab : A ≤ B) : s.Co x f B :=
  ⟨h.reg, fun _ hv => (h.jets hv).mono hab⟩
end

/-- Nominal geometric information at a node. -/
structure Good (s : Shape) : Prop where
  radius_one : 1 ≤ s.radius
  radius_arch : s.radius ≼ₐ 1
  m_pos : 0 < s.m
  m_le : ‖s.m‖ ≤ 1
  m_ge : de (-60) ≤ ‖s.m‖
  box : ∀ ⦃x⦄, s.mark x → Spot x
  radius_bound : ∀ ⦃x⦄, s.mark x → L x ≤ s.radius / 100
  L_ge : ∀ ⦃x⦄, s.mark x → de (-60) ≤ ‖L x‖
  K_ge : ∀ ⦃x⦄, s.mark x → de (-120) ≤ ‖K x‖
  full : ∀ ⦃x⦄, s.mark x → ∀ ⦃v⦄, ‖v‖ < 1 → s.mark (pos x v)
  equiv : ∀ ⦃x⦄, s.mark x → ∀ g : O2, s.mark (g.act x)
  reach : ∀ ⦃x⦄, s.mark x → longLen x = s.height x
  near_disk : ∀ ⦃x⦄, s.mark x → ‖K x‖ < 1 → L x ≤ s.radius * s.m / 100
  /-- Isolation in an isotropic neighborhood. -/
  star : ∀ ⦃x y⦄, s.mark x → s.mark y → ‖y - x‖ < longLen x →
    ‖L y‖ = ‖L x‖ ∧ ‖K y‖ = ‖K x‖ ∧ (s.cap y ↔ s.cap x)
  cap_len : ∀ ⦃x⦄, s.mark x → s.cap x → ‖L x‖ < ‖K x‖ ∧ ‖L x‖ ≤ de (-40)
  cap_equiv : ∀ ⦃x⦄, s.mark x → ∀ g : O2, s.cap (g.act x) ↔ s.cap x
  slope : ∀ ⦃x⦄, s.mark x → ¬s.cap x → (s.patch x).Good
  pivot : ∀ ⦃x⦄, s.mark x → ¬s.cap x → ‖len x (s.patch x).i‖ = shortLen x
  spin : ∀ ⦃x⦄, s.mark x → ¬s.cap x → s.tan x (O2.spin x)
  tan_pos : ∀ ⦃x⦄, s.mark x → ¬s.cap x → ∀ ⦃v⦄, ‖v‖ < 1 →
    ∀ u, s.tan (pos x v) u ↔ (s.patch x).n v ⬝ᵥ Sinv x u = 0
  tan_equiv : ∀ ⦃x⦄, s.mark x → ¬s.cap x →
    ∀ (g : O2) u, s.tan (g.act x) (g.act u) ↔ s.tan x u

theorem Good.disk {s : Shape} (hs : s.Good) ⦃x⦄ (hx : s.mark x) (hk : ‖K x‖ < ‖L x‖) :
    L x ≤ s.radius * s.m / 100 :=
  hs.near_disk hx (hk.trans_le (hs.box hx).horiz_le)

end Shape

end

/-!
## Maps between local boxes

`Shape.Pull` is a compatibility condition for transferring estimates (Co
and weak) from one box to another, by a map in the reverse direction.
-/

/-- A map from the box at `y` to the box at `x`, in the respective units. -/
def boxMap (x y : AsymptoticVector3) (back : AsymptoticVector3 → AsymptoticVector3)
    (v : AsymptoticVector3) : AsymptoticVector3 :=
  coord x (back (pos y v))

/-- Change of box having all rescaled jet costs at most one. -/
structure Patch.Local (φ : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn φ small
  maps : MapsTo φ small small
  jet : ∀ ⦃v⦄, ‖v‖ < 1 → JetBound {w | ‖w‖ ≤ 1} φ v 1

structure Patch.Pull (p q : Patch) (φ : AsymptoticVector3 → AsymptoticVector3) : Prop where
  norm : ∀ ⦃v⦄, ‖v‖ < 1 → ∀ u,
    ‖p.n (φ v) ⬝ᵥ dirDerivWithin univ u φ v‖ = ‖q.n v ⬝ᵥ u‖

namespace Shape

/-- Transfer criterion. Notably, no bounds on a forward map are necessary. -/
structure Pull (s t : Shape) (x y : AsymptoticVector3)
    (back : AsymptoticVector3 → AsymptoticVector3) : Prop
    extends Patch.Local (boxMap x y back) where
  cap : s.cap x → t.cap y
  transverse : ¬t.cap y → (s.patch x).Pull (t.patch y) (boxMap x y back)

/-- A back map between nodes; overall transfer criterion with marks. -/
structure Transfer (s t : Shape) (back : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular back
  equiv : ∀ (g : O2) y, back (g.act y) = g.act (back y)
  mark : ∀ y, s.mark (back y) ↔ t.mark y
  pull : ∀ ⦃y⦄, t.mark y → s.Pull t (back y) y back

end Shape

/-!
## Geometry at entry to the stretches

`Bend` describes one tangent in the meridian, in coordinates `(radius²/2, z)`.
The meander of Paper II supplies this geometry. To pass a whole tangent
field from the DA folding dynamics to the Tip dynamics we use `Feed`.
The nominal stretch programs will depend only on `Turn`, not on this field.

The width `w` covers a central panel in each turn where a horizontal stretch
is permitted. `h` denotes a clearance threshold separating these panels from
other coils. On the panels the tangent always projects radially. Except very
close to the midpoint, the gap from the corresponding guide increases with
distance from the midpoint at a rate bounded below.
-/

/-- Parameters fixed in the meander design; `center` specifies two
horizontal locations (we use a dummy location on the side which has only
one turn). -/
structure Turn where
  center : Bool → 𝓡
  w : 𝓡
  h : 𝓡
  R : 𝓡

namespace Turn

def radius (T : Turn) : 𝓡 := 10 ^ 6 * T.R

structure Good (T : Turn) : Prop where
  one_le : 1 ≤ T.R
  limited : T.R ≼ₐ 1
  lower : ∀ i, T.R⁻¹ ≤ T.center i
  upper : ∀ i, T.center i ≤ T.R
  sep : 1 ≼ₐ (T.center true - T.center false)
  h_pos : 0 < T.h
  h_le : T.h ≤ 0.1
  h_arch : 1 ≼ₐ T.h
  w_pos : 0 < T.w
  w_arch : T.w ≺ₐ 1
  w_norm : ‖T.w‖ = 1

/-- Orientation of the signed distance coordinate `gap`. -/
def inward (b : Bool) : 𝓡 := if b then -1 else 1

/-- Inward distance from guide. -/
def gap (b : Bool) (z : 𝓡) : 𝓡 := topZ + inward b * z

def panel (T : Turn) (b i : Bool) (a z : 𝓡) : Prop :=
  |a - T.center i| ≤ T.w ∧ gap b z ≤ T.h

/-- Width on which a rounded cusp may cost transversality. -/
def cusp (T : Turn) : 𝓡 := T.w ^ 100 / clogN ^ 100

/-- At one location, the input geometry for the stretch nominal-motion
theorem. -/
structure Bend (T : Turn) (a z da dz : 𝓡) : Prop where
  lower : T.R⁻¹ ≤ a
  upper : a ≤ T.R
  inside : |z| < topZ
  depth : ∀ b, 1 ≼ₐ gap b z
  clear : ∀ b i, |a - T.center i| ≤ T.w → T.w ≤ |gap b z - T.h|
  da_le : ‖da‖ ≤ 1
  dz_le : ‖dz‖ ≤ 1
  straight : (∀ b i, ¬T.panel b i a z) → ‖dz‖ = 1
  radial : ∀ b i, T.panel b i a z → ‖da‖ = 1
  bounded : ∀ b i, T.panel b i a z → dz / da ≼ₐ 1
  turns : ∀ b i, T.panel b i a z → T.cusp ≤ |a - T.center i| →
    1 ≼ₐ dz / da ∧ 0 < (a - T.center i) * (inward b * dz / da)

end Turn

/-- A vertical/meridional tangent lifted with zero angular part. -/
def radial (x : AsymptoticVector3) (da dz : 𝓡) : AsymptoticVector3 :=
  mk3 ((da / (2 * area x)) • hor x) dz

/-- Ratios of evaluations of a normal covector at a marked point.
On `ratioSet` the denominator vector is nontangent. -/
def Shape.ratio (s : Shape) (p : AsymptoticVector3 × AsymptoticVector3 × AsymptoticVector3) : 𝓡 :=
  s.row p.1 0 p.2.1 / s.row p.1 0 p.2.2

def Shape.ratioSet (s : Shape) : Set (AsymptoticVector3 × AsymptoticVector3 × AsymptoticVector3) :=
  {p | s.mark p.1 ∧ ¬s.tan p.1 p.2.2}

/-- A shape with clearance. `belt` is a slightly larger envelope;
`entry` restricts it to the actual marks (keeping all the tangent
information). -/
structure Feed where
  belt : Shape
  mark : AsymptoticVector3 → Prop
  cut : AsymptoticVector3 → 𝓡

def Feed.entry (f : Feed) : Shape := { f.belt with mark := f.mark }

variable [Params]

structure Feed.Good (f : Feed) (T : Turn) : Prop where
  radius : f.belt.radius = T.radius
  m : f.belt.m = 1
  safe : ∀ x, ¬f.belt.cap x
  belt : f.belt.Good
  bend : ∀ ⦃x⦄, f.belt.mark x → ∃ da dz,
    f.belt.tan x (radial x da dz) ∧ T.Bend (area x) (x 2) da dz
  reg_ratio : RegularOn f.belt.ratio f.belt.ratioSet
  cut_regular : Regular f.cut
  cut_cost : ∀ x, JetBound {v | ‖v‖ ≤ 1} f.cut x 1
  cut_equiv : ∀ (g : O2) x, f.cut (g.act x) = f.cut x
  outer : ∀ ⦃x⦄, f.cut x ≠ 0 → f.belt.mark x
  inner : ∀ ⦃x⦄, f.mark x → f.cut x = 1
  full : ∀ ⦃x⦄, f.mark x → ∀ ⦃v⦄, ‖v‖ < 1 → f.mark (pos x v)
  equiv : ∀ ⦃x⦄, f.mark x → ∀ g : O2, f.mark (g.act x)

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
