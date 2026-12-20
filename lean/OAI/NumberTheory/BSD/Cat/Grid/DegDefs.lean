module

public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

/-!
# Degree product-grid rule

`R.Grid D E F`: regular boxes and crosses are regular, with the expected
Leibniz degree. Needs no USC. We deduce the same on sliced boxes; and
separately on whole poset grids.

`R.corner a x b y`: the low endpoint of the cell cut from intervals [a,x],
[b,y]. High endpoint is `R.box x y`.

Conventions: `_left` etc. for cylinders, `_box` and `_cross` as in `RectDefs`;
`Grid.d_split` adds degrees across a base cylinder corner.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Rect

section Corner
variable {L M P : Type*} [ValLat L] [BoundedOrder L]
  [ValLat M] [BoundedOrder M] [ValLat P] [BoundedOrder P]
  (R : Rect L M P) {a x : L} {b y : M}

/-- For intervals [a,x] and [b,y], the low endpoint of the corresponding
grid cell. -/
def corner (a x : L) (b y : M) := R.box a y ⊔ R.box x b

theorem corner_le_box (hx : a ≤ x) (hy : b ≤ y) : R.corner a x b y ≤ R.box x y :=
  sup_le (R.box_mono hx le_rfl) (R.box_mono le_rfl hy)

instance corner_le_fact [Fact (a ≤ x)] [Fact (b ≤ y)] :
    Fact (R.corner a x b y ≤ R.box x y) := ⟨R.corner_le_box Fact.out Fact.out⟩

theorem corner_mono {a' x' b' y'} (ha : a ≤ a') (hx : x ≤ x') (hb : b ≤ b') (hy : y ≤ y') :
    R.corner a x b y ≤ R.corner a' x' b' y' :=
  sup_le_sup (R.box_mono ha hy) (R.box_mono hx hb)

@[simp] theorem swap_corner (b y a x) : R.swap.corner b y a x = R.corner a x b y :=
  sup_comm ..

theorem corner_le_cross (a x b y) : R.corner a x b y ≤ R.cross a b :=
  sup_le_sup (R.box_le_left ..) (R.box_le_right ..)

@[simp] theorem corner_bot_left (x b y) : R.corner ⊥ x b y = R.box x b := by simp [corner]
@[simp] theorem corner_bot_right (a x y) : R.corner a x ⊥ y = R.box a y := by simp [corner]
@[simp] theorem corner_top_top (a b) : R.corner a ⊤ b ⊤ = R.cross a b := by simp [corner, cross]

theorem len_corner (hx : a ≤ x) (hy : b ≤ y) :
    len (R.corner a x b y) = len a * len y + len x * len b - len a * len b := by
  rw [corner, eq_sub_iff_add_eq, ← R.len_box, ← R.len_box, ← R.len_box]
  rw [← len_val (R.box a y), ← box_inf, inf_eq_left.mpr hx, inf_eq_right.mpr hy, add_comm]

theorem len_box_sub_corner (hx : a ≤ x) (hy : b ≤ y) :
    len (R.box x y) - len (R.corner a x b y) = (len x - len a) * (len y - len b) := by
  rw [len_box, R.len_corner hx hy]
  ring

theorem corner_eq_inf [Strict P] (hx : a ≤ x) (hy : b ≤ y) :
    R.corner a x b y = R.box x y ⊓ R.cross a b := by
  rw [box_inf_cross, inf_eq_right.mpr hx, inf_eq_right.mpr hy, corner]

end Corner

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]

/-- Product-grid rule for ranks and degrees, specified at the level of
two-step grids. -/
structure Grid (R : Rect L M P) (D : Degree L) (E : Degree M) (F : Degree P) : Prop where
  reg_box {x y} : D.reg x → E.reg y → F.reg (R.box x y)
  d_box {x y} : D.reg x → E.reg y →
    F.d (R.box x y) = D.d x * len y + len x * E.d y
  d_cross {x y} : D.reg x → E.reg y →
    F.d (R.cross x y) = F.d (R.left x) + F.d (R.right y) - F.d (R.box x y)

namespace Grid

theorem zero (R : Rect L M P) : R.Grid 0 0 0 where
  reg_box := by simp
  d_box := by simp
  d_cross := by simp

variable {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}
  (g : R.Grid D E F) {a x : L} {b y : M}

include g

theorem swap : R.swap.Grid E D F where
  reg_box hy hx := g.reg_box hx hy
  d_box hy hx := (g.d_box hx hy).trans (by ring)
  d_cross hy hx := by rw [swap_cross, g.d_cross hx hy, add_comm]; rfl

theorem reg_left (hx : D.reg x) : F.reg (R.left x) := by
  simpa using g.reg_box hx E.reg_top

theorem reg_right (hy : E.reg y) : F.reg (R.right y) := by
  simpa using g.reg_box D.reg_top hy

theorem reg_cross (hx : D.reg x) (hy : E.reg y) : F.reg (R.cross x y) :=
  F.reg_sup (g.reg_left hx) (g.reg_right hy)

theorem reg_corner (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y) :
    F.reg (R.corner a x b y) := F.reg_sup (g.reg_box ha hy) (g.reg_box hx hb)

theorem d_left (hx : D.reg x) :
    F.d (R.left x) = D.d x * total M + len x * E.d ⊤ := by
  rw [← R.box_top_right, g.d_box hx E.reg_top]; rfl

theorem d_right (hy : E.reg y) :
    F.d (R.right y) = D.d ⊤ * len y + total L * E.d y := by
  rw [← R.box_top_left, g.d_box D.reg_top hy]; rfl

theorem d_top :
    F.d ⊤ = D.d ⊤ * total M + total L * E.d ⊤ := by
  simpa using g.d_box D.reg_top E.reg_top

theorem d_codim_cross (hx : D.reg x) (hy : E.reg y) :
    F.d ⊤ - F.d (R.cross x y) =
      (D.d ⊤ - D.d x) * (total M - len y) + (total L - len x) * (E.d ⊤ - E.d y) := by
  rw [g.d_top, g.d_cross hx hy, g.d_left hx, g.d_right hy, g.d_box hx hy]
  ring

theorem scale (c : ℝ) : R.Grid (D.scale c) (E.scale c) (F.scale c) where
  reg_box := g.reg_box
  d_box hx hy := by
    simp only [Degree.d_scale_eq, g.d_box hx hy]
    ring
  d_cross hx hy := by
    simp only [Degree.d_scale_eq, g.d_cross hx hy]
    ring

theorem shift (s t : ℝ) : R.Grid (D.shift s) (E.shift t) (F.shift (s + t)) where
  reg_box := g.reg_box
  d_box hx hy := by
    rw [F.d_shift (g.reg_box hx hy), D.d_shift hx, E.d_shift hy, g.d_box hx hy, len_box]
    ring
  d_cross hx hy := by
    rw [F.d_shift (g.reg_cross hx hy), F.d_shift (g.reg_left hx),
      F.d_shift (g.reg_right hy), F.d_shift (g.reg_box hx hy),
      g.d_cross hx hy, len_cross, len_left, len_right, len_box]
    ring

/-- Two slices arranged along the perpendicular cylinders and containing
their intersection pay additively. Supermodularity gives one inequality.
For the reverse, uncross with the cylinders; at the end use the known
degree of the cross. -/
theorem d_split (hx : D.reg x) (hy : E.reg y) {U V : P} (hu : F.reg U) (hv : F.reg V)
    (ulo : R.box x y ≤ U) (uhi : U ≤ R.left x)
    (vlo : R.box x y ≤ V) (vhi : V ≤ R.right y) :
    F.d (U ⊔ V) = F.d U + F.d V - F.d (R.box x y) := by
  have iv : V ⊓ R.left x = R.box x y := by
    refine le_antisymm ?_ (le_inf vlo (R.box_le_left ..))
    rw [inf_comm, box_eq_inf]
    exact inf_le_inf le_rfl vhi
  have iuv : U ⊓ V = R.box x y := by
    refine le_antisymm ?_ (le_inf ulo vlo)
    rw [box_eq_inf]
    exact inf_le_inf uhi vhi
  refine le_antisymm ?_ ?_
  · have s := F.supermod (F.reg_sup hu hv) (g.reg_left hx)
    rw [sup_inf_assoc_of_le _ uhi, iv, sup_eq_left.mpr ulo] at s
    rw [sup_comm U V, sup_assoc, sup_eq_right.mpr uhi, sup_comm V U] at s
    have t := F.supermod (F.reg_sup hv (g.reg_left hx)) (g.reg_right hy)
    rw [sup_inf_assoc_of_le _ vhi, ← box_eq_inf, sup_eq_left.mpr vlo,
      sup_assoc, ← cross_eq_sup, sup_eq_right.mpr (vhi.trans (R.right_le_cross ..)),
      g.d_cross hx hy] at t
    linarith only [s, t]
  · rw [sub_le_iff_le_add', ← iuv]
    exact F.supermod hu hv

theorem d_corner (hax : a ≤ x) (hby : b ≤ y)
    (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y) :
    F.d (R.corner a x b y) =
      F.d (R.box a y) + F.d (R.box x b) - F.d (R.box a b) :=
  g.d_split ha hb (g.reg_box ha hy) (g.reg_box hx hb)
    (R.box_mono le_rfl hby) (R.box_le_left ..) (R.box_mono hax le_rfl) (R.box_le_right ..)

theorem d_box_sub_corner (hax : a ≤ x) (hby : b ≤ y)
    (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y) :
    F.d (R.box x y) - F.d (R.corner a x b y) =
      (D.d x - D.d a) * (len y - len b) + (len x - len a) * (E.d y - E.d b) := by
  rw [g.d_corner hax hby ha hx hb hy, g.d_box hx hy, g.d_box ha hy, g.d_box hx hb,
    g.d_box ha hb]
  ring

end Grid
end OAI.NumberTheory.BSD.Rect
