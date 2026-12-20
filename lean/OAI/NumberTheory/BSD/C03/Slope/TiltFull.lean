module
public import OAI.NumberTheory.BSD.C03.Slope.GridLower
public import OAI.NumberTheory.BSD.C03.Slope.SliceTilt
import OAI.NumberTheory.BSD.C03.Slope.TiltCylinder
import OAI.NumberTheory.BSD.C03.ExtD.Reverse
import OAI.NumberTheory.BSD.Prob.Degree.Law

/-!
# Tilted compatibility gives full grid and cellwise convolution

Final assembly of slope theory on grids. For closed degrees:

* `TiltedUpper` plus `CylLower` upgrades to `Tilted`.
* `Tilted` implies the grid rule, staircase HN formula, and cell
  convolution. It passes to each slice.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Rect
variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}

theorem TiltedUpper.tilted (u : R.TiltedUpper D E F)
    (d : D.Closed) (e : E.Closed) (f : F.Closed) (l : R.CylLower D E F) :
    R.Tilted D E F :=
  u.tilted_of_grid d e f (u.grid d e l)

theorem tilted_iff (d : D.Closed) (e : E.Closed) (f : F.Closed) :
    R.Tilted D E F ↔ R.TiltedUpper D E F ∧ R.CylLower D E F :=
  ⟨fun t => ⟨t.upper f, t.cylLower d e f⟩, fun h => h.1.tilted d e f h.2⟩

namespace Tilted
variable (t : R.Tilted D E F) (d : D.Closed) (e : E.Closed) (f : F.Closed)
include t d e f

theorem grid : R.Grid D E F :=
  (t.upper f).grid d e (t.cylLower d e f)

theorem hn : R.HN D E F :=
  (t.grid d e f).hn d e f t.whole

theorem cellConv : R.CellConv D E F :=
  ((t.upper f).cellUpper d e (t.cylLower d e f)).cellConv_of_grid d e f (t.grid d e f)

/-- Inherit tilted compatibility on a rectangle identified with a cell. -/
theorem of_isCell {L₀ M₀ P₀ : Type*} [RankLat L₀] [RankLat M₀] [RankLat P₀]
    {R₀ : Rect L₀ M₀ P₀} {D₀ : Degree L₀} {E₀ : Degree M₀} {F₀ : Degree P₀}
    {i : L₀ → L} {j : M₀ → M} {k : P₀ → P}
    (c : R₀.IsCell D₀ E₀ F₀ R D E F i j k) :
    R₀.Tilted D₀ E₀ F₀ :=
  c.tilted_of_penalty_cellConv fun p q =>
    (t.penalize p q).cellConv (d.penalize p) (e.penalize q) (f.penalize _)

theorem slice {a x b y} [Fact (a ≤ x)] [Fact (b ≤ y)]
    (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y) :
    (R.slice a x b y).Tilted (D.interval ha hx) (E.interval hb hy)
      (F.interval ((t.grid d e f).reg_corner ha hx hb hy)
        ((t.grid d e f).reg_box hx hy)) :=
  t.of_isCell d e f ((t.grid d e f).sliceCell ha hx hb hy)

end Tilted

namespace CellConv
variable (c : R.CellConv D E F) (g : R.Grid D E F) (d : D.Closed) (e : E.Closed) (f : F.Closed)
include c g d e f

theorem sliceHN {a x b y} [Fact (a ≤ x)] [Fact (b ≤ y)]
    (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y) :
    (R.slice a x b y).HN (D.interval ha hx) (E.interval hb hy)
      (F.interval (g.reg_corner ha hx hb hy) (g.reg_box hx hy)) := by
  refine (g.slice ..).hn (d.interval ..) (e.interval ..) (f.interval ..) ?_
  rw [D.law_interval, E.law_interval, F.law_interval]
  exact c Fact.out Fact.out ha hx hb hy

theorem box_strictBetween {a x b y} (ax : a ≤ x) (by' : b ≤ y)
    (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y) (s t : ℝ) :
    R.box (D.strictBetween a x s) (E.strictBetween b y t) ≤
      F.strictBetween (R.corner a x b y) (R.box x y) (s + t) := by
  have : Fact (a ≤ x) := ⟨ax⟩
  have : Fact (b ≤ y) := ⟨by'⟩
  have h := Subtype.coe_le_coe.mpr ((c.sliceHN g d e f ha hx hb hy).box_strict s t)
  rw [slice_box, d.strict_interval, e.strict_interval, f.strict_interval] at h
  exact le_sup_right.trans h

theorem box_strictOn (x : L) (y : M) (s t : ℝ) :
    R.box (D.strictOn x s) (E.strictOn y t) ≤ F.strictOn (R.box x y) (s + t) := by
  have ox := d.opt_strictOn x s
  have oy := e.opt_strictOn y t
  refine le_trans ?_ (f.strictOn_mono (R.box_mono ox.hi oy.hi) (s + t))
  have h := c.box_strictBetween g d e f bot_le bot_le D.reg_bot ox.reg E.reg_bot oy.reg s t
  rw [d.strictBetween_restrict D.reg_bot D.reg_bot le_rfl ox.hi bot_le le_rfl,
    e.strictBetween_restrict E.reg_bot E.reg_bot le_rfl oy.hi bot_le le_rfl,
    corner_bot_left, box_bot_right] at h
  exact h

end CellConv

theorem Tilted.box_strictOn (c : R.Tilted D E F)
    (d : D.Closed) (e : E.Closed) (f : F.Closed) (x : L) (y : M) (s t : ℝ) :
    R.box (D.strictOn x s) (E.strictOn y t) ≤ F.strictOn (R.box x y) (s + t) :=
  (c.cellConv d e f).box_strictOn (c.grid d e f) d e f x y s t

end OAI.NumberTheory.BSD.Rect
