module

public import OAI.NumberTheory.BSD.C12.Test.Short
public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.C06.LexCut.Good

/-! Additivity specialized to submodule and quotient. -/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BSD.Probes.Good

open ShaFiniteness RankCircuits.EC AG EP

variable {E : Geo} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
  [stage.GradeAPI] [stage.SetupAPI] [LexSiteAPI] [LexCogenAPI]
  [ShortAPI]
  {P : Probes E C} {k : C.KLin Kalg} (hp : P.Good k)
  {s : Scope} {W : Width} {F : LexMod (widthChart E s) C} {X : F.Cut}

include hp

theorem H_quot [API]
    (lin : F.IsLinear k.toScalars) (hF : F.Good W) (hx : X.Good W) :
    P.H X.quot = P.H F - P.H X.sub := by
  rw [hp.H_short hx.hasQuot.short ⟨lin.cut _, hx.hasGood⟩ ⟨lin, hF.hasGood⟩
    ⟨lin.quot hx.hasQuot, (LexMod.Cut.quot_good hx hF).hasGood⟩, add_sub_cancel_left]

theorem xp_quot
    (lin : F.IsLinear k.toScalars) (hF : F.Good W) (hx : X.Good W)
    {T} (hT : OK Set.univ s T) :
    P.xp k X.quot T = P.xp k F T - P.xp k X.sub T := by
  rw [hp.xp_short hx.hasQuot.short ⟨lin.cut _, hx.hasGood⟩ ⟨lin, hF.hasGood⟩
    ⟨lin.quot hx.hasQuot, (LexMod.Cut.quot_good hx hF).hasGood⟩ hT, add_sub_cancel_left]

end OAI.NumberTheory.BSD.Probes.Good
