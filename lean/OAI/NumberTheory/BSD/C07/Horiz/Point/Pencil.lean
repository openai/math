module

public import OAI.NumberTheory.BSD.C07.Horiz.Plain
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C06.Lex.WidthAct
public import OAI.NumberTheory.BSD.Central.Point.Core
import OAI.NumberTheory.BSD.Central.Point.Exact
import OAI.NumberTheory.BSD.Cat.Mat.Link

/-!
# Pencil sequence for horizontal modules
-/

public section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Horiz
open AC

variable {A : AC} [A.Tensor]

theorem map_pencil (P : A.Point) {B D E : A.Bundle}
    {a b : B ⟶ᵦ D} {c d : D ⟶ᵦ E}
    (h : (a.obj.prod b.obj).Short ((-d.obj).desc c.obj)) :
    ((P.map a).prod (P.map b)).Short ((-P.map d).desc (P.map c)) :=
  P.short_tf ((P.rel_map a).prod (P.rel_map b))
    ((P.rel_map d).neg.desc (P.rel_map c)) (D ×ᵦ D).free E.free h

open AG
variable [PlainAPI] [EncodeAPI] [stage.GradeAPI]
variable (C : A.Coord ⊤) {E : Geo} {J : Scope} {U V W D : Width}
    {s t : MarkVal}

theorem plain_pencil (h : Pos J U) (h₀ : Step J U V D) (h₁ : Step J V W D)
    (hs : s ∈ marks E D) (ht : t ∈ marks E D) (hn : NoBase s t) :
    (((plain C E J).act U V s).obj.prod ((plain C E J).act U V t).obj).Short
      ((-((plain C E J).act V W t).obj).desc ((plain C E J).act V W s).obj) := by
  have seq := ((plainLaws C E).good h).short_pencil h₀.valid.good h₀.valid.good hs ht hn
  rw [h₀.add_eq, h₁.add_eq, LexMod.act_neg] at seq
  exact seq

theorem P_plain_pencil (P : A.Point)
    (h : Pos J U) (h₀ : Step J U V D) (h₁ : Step J V W D)
    (hs : s ∈ marks E D) (ht : t ∈ marks E D) (hn : NoBase s t) :
    ((P.map ((plain C E J).act U V s)).prod (P.map ((plain C E J).act U V t))).Short
      ((-P.map ((plain C E J).act V W t)).desc (P.map ((plain C E J).act V W s))) :=
  map_pencil P (plain_pencil C h h₀ h₁ hs ht hn)

end OAI.NumberTheory.BSD.Horiz
