module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cover
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room

/-!
# Markers

References to primitive legs for a joint script. T action shifts X and lays
on its right; S uses the shifted coupon followed by carrying over to Y.
The same marker sets parameters for both.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}

structure Pack (a o : Room K r) (g : SSP.Gate a.br.W o.br.W) where
  src : a.br.Spool
  dst : o.br.Spool
  bill : Cover g src dst

set_option backward.isDefEq.respectTransparency.types false in
structure Marker (a o : Room K r) (g : SSP.Gate a.br.W o.br.W) (F G : Face) where
  x : Option (a.bow.Lad F Layout.R₂)
  y : a.bow.Y G (big r)
  v : Pack a o g
  w : Pack a o g

variable {a o : Room K r} {g : SSP.Gate a.br.W o.br.W} {F G : Face}

abbrev Pack.unit : Pack a o g := ⟨_,_,Cover.unit g⟩

namespace Marker

abbrev rent (y : a.bow.Y G (big r)) (w : Pack a o g) : Marker a o g F G :=
  ⟨none, y, .unit, w⟩

def shift (m : Marker a o g F G) : Col → ℚ :=
  match m.x with
  | none => 0
  | some v => v.width

def displacement (m : Marker a o g F G) (i : F) : ℝ :=
  m.shift i

end Marker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
