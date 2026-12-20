module
public import OAI.NumberTheory.BSD.C12.Test.Degree
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.C06.Poly.DegreeMore
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

/-! More compatibility of passing from neutrals to bundles. -/

public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD
open BLex

variable {A : AC}

section
variable {E : Geo} {s : Scope}
  {F : LexMod (widthChart E s) A.N}

theorem BLex.ofNeutral_eval (W) : (ofNeutral F).eval W = A.nb (F.eval W) := rfl

theorem BLex.ofNeutral_eval_neutral (W) : ((ofNeutral F).eval W).Neutral :=
  A.nb_neutral _

theorem LexMod.Good.ofNeutral {W} (h : F.Good W) : (ofNeutral F).Good W :=
  h.push A.nC

theorem LexMod.HasGood.ofNeutral (h : F.HasGood) : (ofNeutral F).HasGood :=
  h.push A.nC

theorem BLex.ofNeutral_degreeEuler (F : LexMod (widthChart E s) A.N) :
    (ofNeutral F).degreeEuler = 0 :=
  degreeEuler_eq ((EP.space s).zero_mem) (Filter.Eventually.of_forall fun W =>
    (BLex.ofNeutral_eval_neutral (F := F) W).mass_zero.trans (EP.Poly.zero_apply W).symm)

theorem BLex.ofNeutral_rankEuler (F : LexMod (widthChart E s) A.N) :
    (ofNeutral F).rankEuler = F.volEuler := rfl

end

variable [A.Tensor] [A.Ntensor] {K : Type} [CommRing K] {S : LexChart}

namespace LexMod

theorem IsLinear.ofNeutral [AG.Over K S.X] {F : LexMod S A.N} {k : A.KLin K}
    (h : F.IsLinear k.N.toScalars) : (ofNeutral F).IsLinear k :=
  h.push k.nC_linear

theorem Regular.ofNeutral {E : Geo} {s : Scope} {k : A.KLin Kalg}
    {F : LexMod (widthChart E s) A.N} (h : F.Regular k.N) :
    (ofNeutral F).Regular k :=
  ⟨h.linear.ofNeutral,h.hasGood.ofNeutral⟩

variable {S' T : LexChart} {p : AG.Hom T.X S.X} {q : AG.Hom T.X S'.X}
  {F : LexMod S A.N} {G : LexMod S' A.N} {H : LexMod T A.N}

@[expose] def XP₂.ofNeutral (x : LexMod.XP₂ p q F G H) :
    BLex.XP₂ p q (ofNeutral F) (ofNeutral G) (ofNeutral H) where
  «over» := x.push A.nC
  gen := x.push A.nG
  comm U V := (A.nbIso (x.iso U V)).comm

theorem XP₂.ofNeutral_over (x : LexMod.XP₂ p q F G H) :
    x.ofNeutral.over = x.push A.nC := rfl

theorem XP₂.ofNeutral_gen (x : LexMod.XP₂ p q F G H) :
    x.ofNeutral.gen = x.push A.nG := rfl

theorem XP₂.ofNeutral_iso (x : LexMod.XP₂ p q F G H) (U V) :
    x.ofNeutral.iso U V = A.nbIso (x.iso U V) := rfl

end LexMod

namespace Probes

variable {E : Geo} {P : Probes E A.N} {k : A.KLin Kalg}
  (hp : P.Good k.N)

include hp

theorem Good.good_diagB (t) {a b : ℚ} (h : 0 < a + b) :
    (P.oneB t).Good (t.diag a b) :=
  (hp.good_diag t h).ofNeutral

theorem Good.regular_oneB (t) : (P.oneB t).Regular k :=
  (hp.regular t).ofNeutral

end Probes
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.Probes

variable {E : Geo} {A B : AC} {F : AC.Map A B} [F.PresNeutral]
  {P : Probes E A.N} {Q : Probes E B.N}

@[expose] def Link.gen (l : Link F.N P Q) : Link F.G P.gen Q.gen :=
  fun t => (l t).push B.nG

theorem Link.gen_apply (l : Link F.N P Q) (t) :
    l.gen t = (l t).push B.nG := rfl

end OAI.NumberTheory.BSD.Probes
