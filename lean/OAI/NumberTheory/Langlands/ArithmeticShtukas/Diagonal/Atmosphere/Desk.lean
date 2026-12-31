module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

/-!
# Internal presentation of an orchestra in two pieces

`Desk` for the integral arrows, `Performance` for one simultaneous
specialization of them. These don't mention an external mass function
or a reference weather.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

variable {K : Ac.{0}}

/-- Action on active arrows, fixing passive ones. -/
structure Transform {C D : Ac.{0}} (F : AF K C) (G : AF K D) where
  map {X Y} : Mor (F X) (F Y) → Mor (G X) (G Y)
  map_map {X Y} (f : Mor X Y) : map (F.map f) = G.map f
  map_seq {X Y Z} (f : Mor (F X) (F Y)) (g : Mor (F Y) (F Z)) :
    map (f ≫ₐ g) = map f ≫ₐ map g
  map_add {X Y} (f g : Mor (F X) (F Y)) :
    map (f + g) = map f + map g

namespace Transform

variable {C D : Ac.{0}} {F : AF K C} {G : AF K D} (t : Transform F G)

theorem map_aid (X : K) : t.map (aid (F X)) = aid (G X) := by
  rw [← F.map_aid, t.map_map, G.map_aid]

def iso {X Y} (e : IsoA (F X) (F Y)) : IsoA (G X) (G Y) where
  hom := t.map e.hom
  inv := t.map e.inv
  hom_inv := by rw [← t.map_seq, e.hom_inv, t.map_aid]
  inv_hom := by rw [← t.map_seq, e.inv_hom, t.map_aid]

end Transform

variable [Tensor K] {S : Store.{0}} {G H : Stock K S}

structure Desk (t : Tie G H) where
  D : Ac.{0}
  ob : AF K D
  A : Active ob
  stored : Stored S A
  ink : Transform ob G.F
  res : Transform ob H.F
  ho : Transform H.F ob
  inj {X Y} {f g : Mor (ob X) (ob Y)} : ink.map f = ink.map g → f = g
  wr {X Y} (f : Mor (ob X) (ob Y)) (Z) :
    ink.map (A.wr f Z) = G.A.wr (ink.map f) Z
  move {X Y} (f : Mor (ob X) (ob Y)) (m) :
    ink.map (stored.move m f) = G.stored.move m (ink.map f)
  spec {X Y} (f : Mor (ob X) (ob Y)) :
    t.res.sb (G.F.graphSb (ink.map f)) = H.F.graphSb (res.map f)
  horiz {X Y} (f : H.arr X Y) : ink.map (ho.map f) = t.inc.map f
  fill {X Y} (f : G.arr X Y) (hf : t.Integral f) :
    ∃ g, ink.map g = f
  laws : t.Laws
  handles : t.Handles

variable {t : Tie G H}

namespace Desk

variable (P : Desk t)

abbrev arr (X Y : K) := Mor (P.ob X) (P.ob Y)

structure Column {X} (p : Sb (G.F X)) where
  R : K
  e : P.arr R X
  b : P.arr X R
  split : e ≫ₐ b = aid _
  range : (P.ink.map e).range = p

structure Row {X} (p : Sb (G.F X)) where
  U : K
  d : P.arr X U
  c : P.arr U X
  split : c ≫ₐ d = aid _
  ker : (P.ink.map d).ker = p

structure Charted : Prop where
  column {X} (p : Sb (G.F X)) : Nonempty (P.Column p)
  row {X} (p : Sb (G.F X)) : Nonempty (P.Row p)

end Desk

variable [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}

structure Performance (P : Desk t) (w : Weather G H B F) where
  play {X Y} : P.arr X Y → B.W.Mat (F X) (F Y)
  mass (X) : B.W.rank (F X) = G.rank X
  map {X Y} (f : Mor X Y) : play (P.ob.map f) = B.W.wire.map (F.map f)
  seq {X Y Z} (f : P.arr X Y) (g : P.arr Y Z) :
    play (f ≫ₐ g) = play f ≫ₐ play g
  add {X Y} (f g : P.arr X Y) : play (f + g) = play f + play g
  wr {X Y} (f : P.arr X Y) (Z) :
    play (P.A.wr f Z) =
      B.W.wire.map (F.mul X Z).inv ≫ₐ
        B.R.active.wr (play f) (F Z) ≫ₐ B.W.wire.map (F.mul Y Z).hom
  graph {X Y} (f : P.arr X Y) (d : ℝ) :
    (F.toAF.seq (B.W.eval d)).graphSb (B.W.coeff (play f) d) =
      w.cut d (G.F.graphSb (P.ink.map f))
  seed {X Y} (f : P.arr X Y) (d : ℝ) (hd : 0 < d) :
    d * (len H.C).rk (P.res.map f) ≤ B.W.crk d (play f)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
