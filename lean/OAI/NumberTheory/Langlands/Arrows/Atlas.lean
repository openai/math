module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators
public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows
public import OAI.NumberTheory.Langlands.AR.Stationary

/-!
# Arithmetic systems from scenes

Scene-level data (height with augmented inequalities, solar maps) give
the indicator-level arithmetic category axioms (including angular rebate).
This is a version of P7 wave-ranks AR4, AR5.

We only need height on indicators, and augmented inequalities on indicators
with bounded references. We use signed degree `d` in place of height, for
flexibility with non-neutral rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene

variable {C : Ac.{0}}

/-- Solar map. -/
structure Solar (S T : Scene C) where
  app {X} : S.P X → T.P X
  map_arr {X Y} {x : S.P X} {y : S.P Y} {f} :
    S.arrow.arr x f y → T.arrow.arr (app x) f (app y)
  map_shift {X} (x : S.P X) (r : ℝ) : app (shift x r) = shift (app x) r
  norm {X} (x : S.P X) : dist (app x) 0 = dist x 0

namespace Solar

variable {S T : Scene C} (R : S.Solar T) {X : C}

instance : CoeFun (S.Solar T) (fun _ => ∀ {X}, S.P X → T.P X) :=
  ⟨fun R => @app _ _ _ R⟩
attribute [coe] app

theorem monotone : Monotone (R.app (X := X)) :=
  fun _ _ h => T.arrow.arr_id.mp (R.map_arr (S.arrow.arr_id.mpr h))

/-- Local charge of a generic point against a local point, via the solar ray.
Works also if `T` does not have complete metric spaces (e.g. bounded emitters). -/
def J (x : S.P X) (z : T.P X) : ℝ :=
  Filter.limUnder Filter.atTop fun s : ℝ =>
    (s ^ 2 * dist x 0 ^ 2 - dist (R (dilate s x)) z ^ 2) / (2 * s)

variable (g : S.Indicators) (w : T.Windows)

/-- Specialization of indicators. -/
def sp (u : Sb (g.gen X)) (a b : ℝ) : Sb (w.win X a b) :=
  Classical.epsilon fun v =>
    (w.lens a b).read (X := X) v = shift (R (dilate (b - a) (g.lens.read u))) a

/-- Laws of specialization. -/
structure Laws : Prop where
  mass (X : C) : BT.mass (T.P X) = BT.mass (S.P X)
  strict {X : C} (u : Sb (g.gen X)) : Win.Strict (w.win X) (R.sp g w u) ((len g.D).sb u)
  natural {X Y : C} (f : Mor X Y) {u : Sb (g.gen X)} {v : Sb (g.gen Y)} :
    (g.gen.map f).push u ≤ v → ∀ a b,
      ((w.win.map f).seg a b).push (R.sp g w u a b) ≤ R.sp g w v a b
  move_sp {X : C} (u : Sb (g.gen X)) (s a b : ℝ) :
    (w.clock X).move s (R.sp g w u a b) = R.sp g w u (a + s) (b + s)
  read_sp {X : C} (u : Sb (g.gen X)) (a b : ℝ) :
    (w.lens a b).read (X := X) (R.sp g w u a b) =
      shift (R (dilate (b - a) (g.lens.read u))) a
  loss {X : C} (u : Sb (g.gen X)) {a b : ℝ} (z : Sb (w.win X a b)) :
    R.J (g.lens.read u) ((w.lens a b).read (X := X) z) =
      (len w.D).sb (R.sp g w u a b ⊓ z) + a * (len g.D).sb u

end Solar

/-- Specialization theorem. -/
class SolarTheorem : Prop where
  laws {C : Ac.{0}} {S T : Scene C} [S.IsCone] (R : S.Solar T)
    (g : S.Indicators) (w : T.Windows) : R.Laws g w

alias Solar.laws := SolarTheorem.laws

end OAI.NumberTheory.Langlands.Arrows.Scene

namespace OAI.NumberTheory.Langlands.Arrows

/-- Data specifying arithmetic, on scenes. -/
structure Atlas {I : Type} (n : I → ℝ) (C : Ac.{0}) where
  n_pos (v : I) : 0 < n v
  gen : Scene C
  [genCone : gen.IsCone]
  loc : I → Scene C
  sun (v : I) : gen.Solar (loc v)
  d (X : C) : gen.P X → EReal
  d_bdd (X) : ∃ r : ℝ, ∀ x, IsLamp x → d X x ≤ r
  d_usc (X) (x : gen.P X) (hx : IsLamp x) (r : ℝ) (h : d X x < r) :
    ∃ ε > 0, ∀ y, IsLamp y → dist x y < ε → d X y < r
  d_zero (X) : d X 0 = 0
  d_one_ne_bot (X) : d X (gen.anchor X 1) ≠ ⊥
  d_pair {X Y} {x : gen.P X} {y : gen.P Y} (hx : IsLamp x) (hy : IsLamp y) :
    d (bip X Y) (gen.arrow.pair x y) = d X x + d Y y
  d_tr {X Y} (e : IsoA X Y) {x} (hx : IsLamp x) :
    d Y (gen.arrow.tr e x) = d X x
  augmented {X} {x y : gen.P X} (hx : IsLamp x) (hy : IsLamp y)
    (s : Finset I) (z : ∀ v, (loc v).P X)
    (hz : ∀ v, ∃ a b, (loc v).anchor X a ≤ z v ∧ z v ≤ (loc v).anchor X b) :
    let p := fun t => d X t + ↑(∑ v ∈ s, n v * (sun v).J t (z v))
    p x + p y ≤ p (x ⊔ y) + p (x ⊓ y)

attribute [instance] Atlas.genCone

open Scene
variable {I : Type} {n : I → ℝ} {C : Ac.{0}}

namespace Atlas

variable (A : Atlas n C)

/-- Neutrality. -/
structure Flat : Prop where
  d_nonpos (X) (x : A.gen.P X) (hx : IsLamp x) : A.d X x ≤ 0
  d_one (X) : A.d X (A.gen.anchor X 1) = 0

variable (g : A.gen.Indicators) (w : ∀ v, (A.loc v).Windows)

/-- Specialization on indicators. -/
abbrev sp (v) {X} (u : Sb (g.gen X)) (a b : ℝ) : Sb ((w v).win X a b) :=
  (A.sun v).sp g (w v) u a b

/-- Degree on indicators. -/
abbrev deg (X) (u : Sb (g.gen X)) : EReal :=
  A.d X (g.lens.read u)

end Atlas

/-- Bridge theorem for arithmetic systems. -/
class AtlasTheorem : Prop where
  [solarThm : SolarTheorem]
  [indicatorThm : IndicatorTheorem]
  [windowThm : WindowTheorem]
  usc {I : Type} {n : I → ℝ} {C : Ac.{0}} (A : Atlas n C) (g : A.gen.Indicators)
    (X : C) (u : Sb (g.gen X)) (r : ℝ) (h : A.deg g X u < r) :
    ∃ ε > 0, ∀ v, (len g.D).sbDist u v < ε → A.deg g X v < r
  angle {I : Type} {n : I → ℝ} {C : Ac.{0}} (A : Atlas n C)
    (g : A.gen.Indicators) (w : ∀ v, (A.loc v).Windows)
    (X : C) (x y : Sb (g.gen X)) (s : Finset I) (a b : I → ℝ) :
    let d := A.deg g X
    let δ v :=
      let ℓ := len (w v).D
      let f := fun z => A.sp g w v z (a v) (b v)
      ℓ.sb (f x ⊓ f y) - ℓ.sb (f (x ⊓ y))
    d x + d y + ↑(∑ v ∈ s, n v * δ v) ≤ d (x ⊔ y) + d (x ⊓ y)

namespace Atlas

attribute [instance] AtlasTheorem.solarThm AtlasTheorem.indicatorThm AtlasTheorem.windowThm

variable [AtlasTheorem] (A : Atlas n C)
  (g : A.gen.Indicators) (w : ∀ v, (A.loc v).Windows)

/-- Arithmetic system on the given generic and local realizations. -/
@[instance_reducible]
def present : AR n where
  n_pos := A.n_pos
  C := C
  G := g.D
  L v := (w v).D
  gen := g.gen
  win v := (w v).win
  win_law v X := by
    rw [g.len_gen, ← ((A.sun v).laws g (w v)).mass]
    exact (w v).law X
  sp := A.sp g w
  sp_strict v := ((A.sun v).laws g (w v)).strict
  sp_natural v := ((A.sun v).laws g (w v)).natural
  d := A.deg g
  d_bdd X := (A.d_bdd X).imp (fun _ h u => h _ (g.isLamp u))
  d_usc := AtlasTheorem.usc A g
  d_bot X := by rw [deg, g.lens.read_bot, anchor_zero, A.d_zero]
  d_top_ne_bot X := by rw [deg, g.lens.read_top]; exact A.d_one_ne_bot X
  d_bip X Y u v := by
    rw [deg, g.lens.read_prod]
    exact A.d_pair (g.isLamp u) (g.isLamp v)
  d_iso e u := by
    rw [deg, g.lens.read_tr]
    exact A.d_tr e (g.isLamp u)
  angle := AtlasTheorem.angle A g w

/-- Stationary structure on presentation. -/
@[instance_reducible]
def station : (A.present g w).Stationary where
  clock v := (w v).clock
  move_sp v := ((A.sun v).laws g (w v)).move_sp
  shift v := (w v).shift
  shift_exact v := (w v).shift_exact
  len_shift v := (w v).len_shift
  iso v := (w v).iso
  move_eq v := (w v).move_eq

/-- Default arithmetic system. -/
@[instance_reducible]
def ar : AR n :=
  A.present A.gen.indicators (fun v => (A.loc v).windows)

/-- Stationary structure. -/
@[instance_reducible]
def stationary : A.ar.Stationary :=
  A.station _ _

theorem read_sp (v) {X} (u : Sb (g.gen X)) (a b : ℝ) :
    ((w v).lens a b).read (X := X) ((A.present g w).sp v u a b) =
      shift (A.sun v (dilate (b - a) (g.lens.read u))) a :=
  ((A.sun v).laws g (w v)).read_sp ..

variable {A}

theorem Flat.present (h : A.Flat) : (A.present g w).Flat where
  d_nonpos X u := h.d_nonpos X _ (g.isLamp u)
  d_top X := by
    change A.d X (g.lens.read ⊤) = 0
    rw [g.lens.read_top, h.d_one]

theorem Flat.ar (h : A.Flat) : A.ar.Flat :=
  h.present _ _

end Atlas
end OAI.NumberTheory.Langlands.Arrows
