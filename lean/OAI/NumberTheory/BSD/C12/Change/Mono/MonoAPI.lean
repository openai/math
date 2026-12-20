module
public import OAI.NumberTheory.BSD.C12.Change.Mono.Live
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
public import OAI.NumberTheory.BSD.C12.Gram.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove
public import OAI.NumberTheory.BSD.C06.LexCut.Short

/-!
# Undecorated strictness in the curve change

We start with a box product on a triple and split hypotheses as
below. In a live triple we also know the numerical Euler formulas on
the good parts of certain rays. Then for the difference-square delta on
the two like axes, a shift map from a generating pencil is strictly monic.
Any cokernel completing the short sequence is exact, neutral at base,
and of rank one there.

Formulated on underlying modules (`over`).
-/

public section
namespace OAI.NumberTheory.BSD.C12.Change

open RankCircuits.EC (Geo)
open AG AC LexMod

class MonoAPI : Prop where
  diag {E : Geo} {A : AC} [A.Tensor] [A.Conv]
    {P : Triple}
    {F : BLex (widthChart E {P.x}) A}
    {G : BLex (widthChart E P.t.scope) A}
    {T : BLex (widthChart E P.scope) A}
    {k : A.KLin Kalg}
    (b : BLex.IsBox₂ F G T)
    (hf : F.IsLine k)
    (hs : ∀ W, GoodWidthIn {P.x} W → ∃ s, (F.eval W).Semistable s)
    (hg : ∀ a b : ℚ, 0 < a + b →
      G.Good (P.t.diag a b) ∧ (G.eval (P.t.diag a b)).Neutral) :
    P.Split T (F.score P.x.sq)
  pencil (E : Geo) (P : Triple) :
    ∃ f ∈ marks E P.delta, ∃ g ∈ marks E P.delta, NoBase f g
  strict [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]
    {E : Geo} {A : AC}
    {P : Triple} {T : BLex (widthChart E P.scope) A} {σ : ℝ}
    (h : P.Live T σ)
    {f g : MarkVal} (hf : f ∈ marks E P.delta)
    (hg : g ∈ marks E P.delta) (hn : NoBase f g)
    (U) :
    let i := (T.over.shiftMap P.delta_valid hf).app U
    Function.Injective i ∧ TF i.range.quot
  finish [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]
    {E : Geo} {A : AC}
    {P : Triple} {T : BLex (widthChart E P.scope) A} {σ : ℝ}
    (h : P.Live T σ)
    {f g : MarkVal} (hf : f ∈ marks E P.delta)
    (hg : g ∈ marks E P.delta) (hn : NoBase f g)
    {J : BLex (widthChart E P.scope) A}
    {q : (T.over.shift P.delta_valid).Hom J.over}
    (hq : Short (T.over.shiftMap P.delta_valid hf) q) :
    J.Exact ∧ J.base.Neutral ∧ J.base.rank = 1

end OAI.NumberTheory.BSD.C12.Change
