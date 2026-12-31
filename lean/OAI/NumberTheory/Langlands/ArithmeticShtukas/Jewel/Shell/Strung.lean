module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Listed

/-! # Stringing the native unit-X pose -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T} {m : S.Records} {n : T.Records}
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M}
  {h : Shell g x U m}


namespace Shell

structure Placed (h : Shell g x U m) (p : x.Buttons) : Prop where
  listed : h.h.Listed p g.schedule g.σ h.recp
  wide : Cache.Open g.σ.left g.ξ

structure UnitReady (h : Shell g x U m) (v : h.h.seed) : Prop where
  width : labelX h.h v (unitX h.h) = g.ξ
  mass : massX h.h v (unitX h.h) = g.rX

structure Strung (h : Shell g x U m) (v : h.h.seed) (a : Aglet I) : Prop where
  unit : h.UnitReady v
  moon : h.h.Moon a
  width : a.width = g.ζ

abbrev Blank (h : Shell g x U m) (v : h.h.seed) (a : Aglet I) :=
  Luff (h.cart a) v (unitX h.h)

variable {v : h.h.seed} {a : Aglet I}

abbrev carve (l : h.Blank v a) : h.Cameo :=
  ⟨_, _, _, l⟩

theorem Strung.ok (w : h.Strung v a) (l : h.Blank v a) : (carve l).OK :=
  ⟨w.width, w.unit.width, w.unit.mass⟩

theorem Cameo.moon (c : h.Cameo) : h.h.Moon c.a :=
  ⟨c.live.usage, c.live.width⟩

end Shell
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
