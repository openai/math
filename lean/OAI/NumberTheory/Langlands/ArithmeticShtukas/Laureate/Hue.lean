module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Sprig
public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Vocabulary for colored lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Y : Type}
variable {A C D E : DGCat.{0}} {x : Y → K → A.Obj}

/-- Extra color arrows. -/
structure Hue (V : Stock K R) (x : Y → K → A.Obj) (j : Enh A C) where
  act (y : Y) {X Z} (f : V.arr X Z) : j.ob (x y X) ⟶ j.ob (x y Z)

namespace Hue

variable {j : Enh A C} {t : Hue V x j} {m : Enh A D} {u : Hue V x m}
  {F : Enh C D} {w : Brand (Enh A D)} {G : Enh D E}

/-- Send the extra arrows through `F`. -/
@[instance_reducible] def push (t : Hue V x j) (F : Enh C D) : Hue V x (F.comp j) where
  act y _ _ f := F.h.map (t.act y f)

/-- `F` sends `t` to `u` compatibly with a comparison on plain input. -/
structure To (t : Hue V x j) (u : Hue V x m) (F : Enh C D) (w : Brand (Enh A D)) : Prop where
  fits : w.Fits (F.comp j) m
  across (y : Y) {X Z} (f : V.arr X Z) :
    Across (vertex (x y X) w) (vertex (x y Z) w) (F.h.map (t.act y f)) (u.act y f)


lemma To.push (a : t.To u F w) (G : Enh D E) :
    t.To (u.push G) (G.comp F) (post G w) where
  fits := (a.fits.post G).adjust (G.comp_assoc _ _).symm rfl
  across y _ _ f := by
    rw [G.comp_h_map, vertex_post, vertex_post]
    exact (a.across y f).push G

lemma To.trans (a : t.To u F w) {n : Enh A E} {v : Hue V x n} {z : Brand (Enh A E)}
    (b : u.To v G z) : t.To v (G.comp F) (post G w * z) where
  fits := (a.push G).fits.trans b.fits
  across y _ _ f := by
    rw [map_mul,map_mul]
    exact ((a.push G).across y f).trans (b.across y f)

end Hue

variable [Stable A] [Stable C]

/-- The universal property we will need: solving a priced color assignment after a
display suffices to solve it, and solutions are unique, calibrated on plain input
(not just generators). -/
structure Telescope {J : Type} (p : J → Price A.triCat) (q : J → Price C.triCat)
    {j : Enh A C} (t : Hue V x j) : Prop where
  speed : Speed p q 1 j
  compare {D : DGCat.{0}} [Stable D] {r : J → Price D.triCat} (c : Rich .full r)
    {k l : ℝ} {m : Enh A D} {u : Hue V x m} {F H : Enh C D} {w z : Brand (Enh A D)} :
    Speed q r k F → Speed q r l H → t.To u F w → t.To u H z →
    ∃ a, Fits a F H ∧ pre j a * z = w

  lift {D E : DGCat.{0}} [Stable D] [Stable E]
    {r : J → Price D.triCat} {s : J → Price E.triCat}
    (c : Rich .full r) (d : Rich .full s)
    {k : ℝ} {m : Enh A D} {u : Hue V x m}
    {G : Enh D E} (e : Speed r s 1 G)
    {H : Enh C E} {z : Brand (Enh A E)} :
    Speed q s k H → t.To (u.push G) H z →
    ∃ F w, Speed q r k F ∧ t.To u F w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
