module

public import OAI.NumberTheory.EllipticRank.Apex.Wind.Fresh
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Type
public import OAI.NumberTheory.EllipticRank.LEX.Support

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Wind
open Filter

/-- Pressure Kit with an angular chart and normalization units. -/
structure Studio (ι : Type) [Fintype ι] where
  K : Type
  [field : Field K]
  [num : NumberField K]
  S : Scene
  C : Config.Costs S K
  kit : Kit C
  a : Chart S ι
  D : ℝ
  D_pos : 0 < D
  Z : ℝ
  Z_pos : 0 < Z

attribute [instance] Studio.field Studio.num

variable {ι : Type} [Fintype ι]

namespace Studio

structure Kind (ι : Type) [Fintype ι] where
  m : ℕ
  [ne : NeZero m]
  l : Sector ι
  r : Sector ι

attribute [instance] Kind.ne

variable (E : Studio ι)

/-- LEX environment for angular calculus. Menu of split declarations
by sum in a cyclic group; fresh pads on a pair of sectors.
The Key.Legal price-test will certify these for arguments typed
on a sector segmented into the pair. -/
abbrev lex : LEX.Env where
  K := E.K
  S := E.S
  C := E.C
  kit := E.kit
  D := E.D
  D_pos := E.D_pos
  Z := E.Z
  Z_pos := E.Z_pos
  Kind := Kind ι
  Arg k := ZMod k.m
  Pad k := ZMod k.m × ZMod k.m
  pad k := ((sectorReady E.C E.a k.l (ZMod k.m)).prod (sectorReady E.C E.a k.r (ZMod k.m))).box
  Out k := ZMod k.m
  residual _ x p := x - p.1 - p.2

abbrev Ω := E.lex.Ω

end Studio

abbrev gallery {E : LEX.Env} (c : E.Chart) : Station E.C c.ctx.Ω :=
  (Kit.rig_ready c.ctx).box

/-- Sector type in the universal product. -/
structure Typed {E : Studio ι} {A : Type} (K : Sector ι) (f : E.Ω → A) : Prop where
  on_ : LEX.Env.On Set.univ f
  hue : ∀ᶠ c in E.lex.charts, Hue E.a (gallery c) K (f ∘ c.emb)

end OAI.NumberTheory.EllipticRank.ANG
