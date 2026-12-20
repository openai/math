module

public import OAI.NumberTheory.BSD.Central.Point.Neutral
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
public import OAI.NumberTheory.BSD.C06.LexCut.RedLinear
public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.C12.Test.Gen

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.BLex

variable {A : AC} [A.Tensor] {S : LexChart}
  (M : LexMod S A.N) (v : A.Point)

theorem isPointwise_ofNeutral : (ofNeutral M).IsPointwise v :=
  (M.push v.n).map_ses

theorem redPointwise_ofNeutral :
    (ofNeutral M).redPointwise v (isPointwise_ofNeutral M v) = M.push v.n := rfl

def redOfNeutralIso : (M.push v.n).Iso ((ofNeutral M).red v) :=
  (ofNeutral M).redPointwiseIso v (isPointwise_ofNeutral M v)

theorem redOfNeutralIso_app_hom (U : S.Obj) :
    ((redOfNeutralIso M v).app U).hom = (ofNeutral M).compare v U := rfl

end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD.Probes

variable {E : Geo} {A : AC} [A.Tensor]

@[implicit_reducible]
def point (P : Probes E A.N) (v : A.Point) : Probes E v.D := P.push v.n

def pointOneIso (P : Probes E A.N) (v : A.Point) (t : EP.Test) :
    ((P.point v).one t).Iso ((P.oneB t).red v) :=
  BLex.redOfNeutralIso (P.one t) v

theorem point_genPoint (P : Probes E A.N) : P.point A.genPoint = P.gen := rfl

structure PointLaw (P : Probes E A.N) (k : A.KLin Kalg) (v : A.Point) : Prop where
  good : (P.point v).Good (v.pushKLin k)
  red : ∀ {s} {F : BLex (widthChart E s) A},
    F.IsLinear k → F.over.HasGood →
    (P.point v).H (F.red v) = P.gen.H F.gen
  sub : ∀ {s} {F : BLex (widthChart E s) A}
    {X : F.gen.Cut} {Y : (F.red v).Cut} {W},
    F.IsLinear k → F.Specializes v X Y W →
    (P.point v).H Y.sub = P.gen.H X.sub
  quot : ∀ {s} {F : BLex (widthChart E s) A}
    {X : F.gen.Cut} {Y : (F.red v).Cut} {W},
    F.IsLinear k → F.Specializes v X Y W →
    (P.point v).H Y.quot = P.gen.H X.quot

class PointAPI : Prop where
  law : ∀ {E : Geo} {A : AC} [A.Tensor] [A.Ntensor]
    {k : A.KLin Kalg} {P : Probes E A.N}
    (v : A.Point) [v.D.TensorFlat] [v.D.TensorVol],
    P.Good k.N → PointLaw P k v

namespace Good

variable [A.Ntensor] [PointAPI]
  {k : A.KLin Kalg} {P : Probes E A.N} (hp : P.Good k.N)
  (v : A.Point) [v.D.TensorFlat] [v.D.TensorVol]
  {s : Scope} {F : BLex (widthChart E s) A}
include hp

theorem point : (P.point v).Good (v.pushKLin k) :=
  (PointAPI.law v hp).good

theorem H_red (lin : F.IsLinear k) (h : F.over.HasGood) :
    (P.point v).H (F.red v) = P.gen.H F.gen :=
  (PointAPI.law v hp).red lin h

variable {v} {X : F.gen.Cut} {Y : (F.red v).Cut} {W : Width}

theorem H_specializes (lin : F.IsLinear k) (h : F.Specializes v X Y W) :
    (P.point v).H Y.sub = P.gen.H X.sub :=
  (PointAPI.law v hp).sub lin h

theorem H_quot_specializes (lin : F.IsLinear k) (h : F.Specializes v X Y W) :
    (P.point v).H Y.quot = P.gen.H X.quot :=
  (PointAPI.law v hp).quot lin h

end Good
end OAI.NumberTheory.BSD.Probes
