module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Luff
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Ruby

/-! # Slot language, native Y side -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel


structure Game (M : Type) where
  t : Twin
  σ : Tide.Strait t
  ζ : Qty
  ξ : Qty
  rX : ℝ
  Ω : M
  z : t.fy → ℂ
  zone : z ∈ (Lab.orthant t.fy).tube
  schedule : ℕ → ℕ
  r : ℝ

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S} {m : S.Records}
  {M : Type} {g : Game M}

abbrev Game.course (g : Game M) : Course :=
  ⟨g.t.fy, .direct, g.z, g.zone, g.schedule⟩

structure Shell (g : Game M) (x : Years K S) (U : UFrame I) (m : S.Records) where
  cfg : Cache.Config x
  recp : Recipe U (x.lamp m) M

namespace Shell
variable (s : Shell g x U m)

abbrev h : Perch x U g.t.fx g.t.fy m :=
  ⟨{s.cfg with B i := ⟨(x i).rolesSeed, (x i).rolesTest, (x i).regionSeed, (x i).regionTest⟩}⟩

abbrev cart := s.h.cart g.σ s.recp g.Ω

variable [GeneralizedBooleanAlgebra M]

/-- A playing lease. -/
structure Cameo where
  a : Aglet I
  v : s.h.seed
  p : s.h.tX.Packet
  l : Luff (s.cart a) v p

abbrev pint (_ : Shell g x U m) := g.course.pier x U m

namespace Cameo
variable {s} (c : s.Cameo)

abbrev live : Rod.Live U x g.t.fy m c.a := c.l.core
abbrev wire : s.pint.wires := c.l.payload
abbrev target : s.pint.C.Obj := c.l.tgt
abbrev view : (c.live.lee .direct).obj c.wire ⟶ c.target := c.l.arrow g.Ω

structure OK : Prop where
  y : c.a.width = g.ζ
  x : labelX s.h c.v c.p = g.ξ
  mass : massX s.h c.v c.p = g.rX

def Lit := s.pint.price.Icc (-g.r) g.r c.target
end Cameo
end Shell

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
