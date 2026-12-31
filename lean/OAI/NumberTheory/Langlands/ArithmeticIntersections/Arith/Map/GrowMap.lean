module

public import OAI.NumberTheory.Langlands.AF.SubVia
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ExtensionSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-!
# Local windows and arithmetic maps
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open Place

variable {R S : Arith} (m : Map R S) {v : R.Place} {w : S.Place}
    (h : m.place v = w) {A : R.Bundle}

theorem lat_mono : Monotone (m.lat h (A := A)) := by
  intro x y hxy
  exact sup_eq_right.mp (by rw [← m.lat_sup, sup_eq_right.mpr hxy])

theorem lat_scalar (t : ℝ) :
    m.lat h (v.scalarLat A t) = w.scalarLat (m.bundle A) t := by
  change m.lat h (BT.shift (0 : v.Lat A) t) = _
  rw [m.lat_shift, m.lat_zero]
  rfl

theorem lat_between {a b : ℝ} {x : v.Lat A} (hx : x.Between a b) :
    (m.lat h x).Between a b :=
  ⟨hx.le, by rw [← m.lat_scalar h]; exact m.lat_mono h hx.lo,
    by rw [← m.lat_scalar h]; exact m.lat_mono h hx.hi⟩

theorem part_lat {b : ℝ} {x : v.Lat A} (hx : x ≤ v.scalarLat A b) :
    (m.lat h x).part b = m.c.subVia (m.shiftIso h b A.obj) (x.part b) := by
  let B := A.shift v b
  let C := (m.bundle A).shift w b
  have hx' : x.form ≤ B.form := Lat.le_scalarLat_iff.mp hx
  have hm : m.form x.form ≤ (m.bundle B).form := by
    rw [← m.form_bundle]
    exact m.form_mono hx'
  symm
  change (m.shiftIso h b A.obj).hom.push (m.c.sub (B.shadow x.form)) =
    C.shadow (m.form x.form)
  rw [m.sub_shadow B hx',
    shiftIso_hom, Bundle.push_shadow (m.bundle B) hm C (.refl _) _ (m.map_shiftHom h b A),
    Form.reframe_refl]

theorem lat_grow (a b : ℝ) (A : R.Bundle) (X : Sb (v.reduce a b A.obj)) :
    m.lat h (v.grow a b A X) =
      w.grow a b (m.bundle A) (m.c.subVia (m.reduceIso h a b A.obj) X) := by
  have hx := v.grow_upper a b A X
  have hm := m.lat_mono h hx
  rw [m.lat_scalar] at hm
  apply (Lat.part_inj hm (w.grow_upper _ _ _ _)).mp
  rw [m.part_lat h hx, part_grow, part_grow]
  exact (m.carries_proj h a b _).subVia_pull m.exactC X

theorem lat_strip {s : Specialization v} {t : Specialization w} (hs : m.CarriesSpec s t)
    (a b : ℝ) (A : R.Bundle) (X : A.Cut) :
    m.lat h (s.strip a b A X) =
      t.strip a b (m.bundle A) (m.g.sub X) := by
  rw [Specialization.strip, Specialization.strip, hs, m.lat_grow]
  rfl

theorem lat_inf (x y : v.Lat A) : m.lat h (x ⊓ y) = m.lat h x ⊓ m.lat h y := by
  apply eq_of_le_of_rk_ge (le_inf (m.lat_mono h inf_le_left) (m.lat_mono h inf_le_right))
  apply le_of_eq
  apply add_left_cancel (a := Ranked.rk (m.lat h x ⊔ m.lat h y))
  rw [Ranked.rk_sup_add_rk_inf, ← m.lat_sup, rank_lat, rank_lat, rank_lat, rank_lat,
    Ranked.rk_sup_add_rk_inf]

theorem peek_lat (x : v.Lat A) (a b : ℝ) :
    (m.lat h x).peek a b =
      m.c.subVia (m.reduceIso h a b A.obj) (x.peek a b) := by
  have hi : Function.Injective (w.grow a b (m.bundle A)) :=
    Function.LeftInverse.injective (g := fun y => Lat.peek y a b) Lat.peek_grow
  apply hi
  rw [Lat.grow_peek, ← m.lat_grow, Lat.grow_peek, m.lat_sup, m.lat_inf,
    lat_scalar, lat_scalar]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
