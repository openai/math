module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators
public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Morphisms of scenes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene

variable {C D E : Ac.{0}}

/-- A morphism of scenes over `F`, scaling rank by `r`. -/
structure Hom (S : Scene C) (T : Scene D) (F : AF C D) (r : ℝ) where
  app {X} : S.P X → T.P (F X)
  nonneg : 0 ≤ r
  map_arr {X Y} {x : S.P X} {y : S.P Y} {f} :
    S.arrow.arr x f y → T.arrow.arr (app x) (F.map f) (app y)
  map_zero (X) : app (X := X) 0 = 0
  map_shift {X} (x : S.P X) (a : ℝ) : app (shift x a) = shift (app x) a
  map_inf {X} (x y : S.P X) : app (x ⊓ y) = app x ⊓ app y
  rk_map {X} (x : S.P X) : rk (app x) = r * rk x

namespace Hom

variable {S : Scene C} {T : Scene D} {U : Scene E} {F : AF C D} {G : AF D E} {r s : ℝ}

instance : CoeFun (S.Hom T F r) (fun _ => ∀ {X}, S.P X → T.P (F X)) :=
  ⟨fun h => @app _ _ _ _ _ _ h⟩

attribute [coe] app

/-- Identity. -/
def id (S : Scene C) : S.Hom S (.id C) 1 where
  app x := x
  nonneg := zero_le_one
  map_arr h := h
  map_zero _ := rfl
  map_shift _ _ := rfl
  map_inf _ _ := rfl
  rk_map _ := (one_mul _).symm

/-- Composition. -/
def seq (h : S.Hom T F r) (k : T.Hom U G s) :
    S.Hom U (F.seq G) (r * s) where
  app x := k (h x)
  nonneg := mul_nonneg h.nonneg k.nonneg
  map_arr p := k.map_arr (h.map_arr p)
  map_zero X := by rw [h.map_zero, k.map_zero]
  map_shift _ _ := by rw [h.map_shift, k.map_shift]
  map_inf _ _ := by rw [h.map_inf, k.map_inf]
  rk_map _ := by rw [k.rk_map, h.rk_map, ← mul_assoc, mul_comm s r]

variable (h : S.Hom T F r) {X : C}

theorem monotone : Monotone (h.app (X := X)) := fun x y hxy => by
  rw [← inf_eq_left, ← h.map_inf, inf_of_le_left hxy]

theorem map_sup (x y : S.P X) : h (x ⊔ y) = h x ⊔ h y := by
  refine (eq_of_le_of_rk_ge (sup_le (h.monotone le_sup_left) (h.monotone le_sup_right)) ?_).symm
  have e := rk_sup_add_rk_inf (h x) (h y)
  rw [← h.map_inf, h.rk_map, h.rk_map, h.rk_map, ← mul_add, ← rk_sup_add_rk_inf x y,
    mul_add] at e
  rw [h.rk_map, add_right_cancel e]

theorem map_anchor (X : C) (a : ℝ) : h (S.anchor X a) = T.anchor (F X) a := by
  rw [anchor, anchor, h.map_shift, h.map_zero]

include h in
theorem mass (X : C) : BT.mass (T.P (F X)) = r * BT.mass (S.P X) := by
  have e := h.rk_map (S.anchor X 1)
  rw [h.map_anchor, anchor, anchor, rk_shift, rk_shift, S.rk_zero, T.rk_zero,
    mul_one, mul_one, zero_add, zero_add] at e
  exact e

theorem gap_map (x y : S.P X) : gap (h x) (h y) = r * gap x y := by
  rw [gap, gap, ← h.map_inf, h.rk_map, h.rk_map, mul_sub]

theorem isLamp {x : S.P X} (hx : IsLamp x) : IsLamp (h x) where
  nonneg := by rw [← h.map_zero X]; exact h.monotone hx.nonneg
  le_one := (h.monotone hx.le_one).trans (h.map_anchor ..).le
  tight := by
    rw [← h.map_zero X, ← h.map_shift, h.gap_map, hx.tight, h.rk_map, h.rk_map]
    ring

theorem dist_map (x y : S.P X) : dist (h x) (h y) = Real.sqrt r * dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂, d₂, d₂, ← Real.sqrt_mul h.nonneg]
  simp_rw [← h.map_shift, h.gap_map, MeasureTheory.integral_const_mul]
  rw [← mul_add, mul_left_comm]

theorem dist_map_zero (x : S.P X) : dist (h x) 0 = Real.sqrt r * dist x 0 := by
  rw [← h.map_zero X, h.dist_map]

theorem map_dilate [S.IsCone] [T.IsCone] (c : ℝ) (x : S.P X) :
    h (dilate c x) = dilate c (h x) := by
  have hc := le_max_right c 0
  rw [← dilate_clamp c x, ← dilate_clamp c (h x)]
  refine IsRadialPoint.eq ⟨?_, ?_⟩ hc
  · rw [h.dist_map_zero, h.dist_map_zero, dist_dilate_zero x hc, mul_left_comm]
  · rw [h.dist_map, h.dist_map_zero, dist_dilate_self x hc, mul_left_comm]

end Hom
end OAI.NumberTheory.Langlands.Arrows.Scene

namespace OAI.NumberTheory.Langlands.Arrows.Scene

namespace Hom

variable {C D : Ac.{0}} {S : Scene C} {T : Scene D} {F : AF C D} {r : ℝ}
variable (h : S.Hom T F r)

/-- Lift to indicators. -/
structure GenLift (g : S.Indicators) (g' : T.Indicators) where
  map : AF g.D g'.D
  scales : map.Scales r
  iso : AI (g.gen.seq map) (F.seq g'.gen)
  read_sub {X} (u : Sb (g.gen X)) :
    g'.lens.read ((iso.app X).hom.push (map.sub u)) = h (g.lens.read u)

/-- Lift to windows. -/
structure WinLift (w : S.Windows) (w' : T.Windows) where
  map : AF w.D w'.D
  scales : map.Scales r
  iso : AI (w.win.seq (Win.map map)) (F.seq w'.win)
  read_sub {X} {a b} (u : Sb (w.win X a b)) :
    (w'.lens a b).read (X := F X) (((iso.app X).hom.seg a b).push (map.sub u)) =
      h ((w.lens a b).read (X := X) u)

end Hom

/-- Lifting theorem. -/
class LiftTheorem : Prop where
  gen {C D : Ac.{0}} {S : Scene C} {T : Scene D} {F : AF C D} {r : ℝ}
    (h : S.Hom T F r) (g : S.Indicators) (g' : T.Indicators) :
    Nonempty (h.GenLift g g')
  win {C D : Ac.{0}} {S : Scene C} {T : Scene D} {F : AF C D} {r : ℝ}
    (h : S.Hom T F r) (w : S.Windows) (w' : T.Windows) :
    Nonempty (h.WinLift w w')

namespace Hom

variable {C D : Ac.{0}} {S : Scene C} {T : Scene D} {F : AF C D} {r : ℝ}
variable [LiftTheorem] (h : S.Hom T F r)

/-- A fixed choice of indicator lift. -/
def genLift (g : S.Indicators) (g' : T.Indicators) : h.GenLift g g' :=
  Classical.choice (LiftTheorem.gen ..)

/-- A fixed choice of window lift. -/
def winLift (w : S.Windows) (w' : T.Windows) : h.WinLift w w' :=
  Classical.choice (LiftTheorem.win ..)

end Hom
end OAI.NumberTheory.Langlands.Arrows.Scene
