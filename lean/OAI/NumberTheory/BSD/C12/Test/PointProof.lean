module

public import OAI.NumberTheory.BSD.C12.Test.Point
public import OAI.NumberTheory.BSD.C12.Test.Quot
public import OAI.NumberTheory.BSD.C06.LexCut.RedEuler
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Red.Spec
public import OAI.NumberTheory.BSD.C06.XP.BoxOK

import OAI.NumberTheory.BSD.C12.Test.GenAPI
import OAI.NumberTheory.BSD.C06.LexCut.ShortHom
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C12.Test.NeutralMore
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.Central.Point.NeutralTensor

/-!
# Specialization preserves quaternionic forms

For one fresh test, append its probe as a **bundle-valued**
box factor. Thus a specialization extends to a specialization
in the box. Importantly, this realizes *both* external products
(with the generic probe, resp. the probe at the point). Hence Euler
polynomials with that test agree in both fibers.

Passing from Euler polynomial readings to quaternionic forms is
unique. Thus agreement at each test settles specialization of
the form on a subobject. This also handles the ambient module
(by specializing the top subobject) and the quotient (by additivity).
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Probes
open ShaFiniteness Stage RankCircuits.EC AG EP LexMod

private theorem read_box
    [LexCogenAPI] [XPStageAPI]
    {E : Geo} {C : Stage} [C.Tensor] (P : Probes E C)
    {s : Scope} (M : LexMod (widthChart E s) C) {t : Test}
    (d : Disjoint s t.scope) {N : LexMod (widthChart E (s ∪ t.scope)) C}
    (x : IsBox₂ M (P.one t) N) :
    P.read M t = N.volEuler :=
  let h : CanBox₂ (s ∪ t.scope) M (P.one t) := ⟨_, ⟨x⟩⟩
  (h.isBox.compare x ((FParts₂.of_disjoint d).boxDense E)).volEuler_eq

variable [EulerAPI] [LexCogenAPI] [XPAPI] [XPStageAPI]
  [LexRedAPI] [SpecBoxAPI]

section

variable {E : Geo} {A : AC} [A.Tensor] [A.Ntensor]
  {k : A.KLin Kalg} {P : Probes E A.N} (hp : P.Good k.N)
  {v : A.Point} [v.D.TensorFlat]
  {s : Scope} {F : BLex (widthChart E s) A}

include hp

private theorem read_sub {X : F.gen.Cut} {Y : (F.red v).Cut} {W}
    (lin : F.IsLinear k) (h : F.Specializes v X Y W)
    (t : Test) (d : Disjoint s t.scope) :
    (P.point v).read Y.sub t = P.gen.read X.sub t := by
  let part := FParts₂.of_disjoint d
  have ht := hp.regular_oneB t
  have box := part.canBBox k lin ht.linear
  obtain ⟨V,hV⟩ := ht.hasGood
  obtain ⟨_, _, hs, ⟨x⟩, ⟨y⟩⟩ := box.isBox.specializes_ext part h hV
  rw [read_box P.gen X.sub d x,
    read_box (P.point v) Y.sub d (y.congr (.refl _) (P.pointOneIso v t).symm (.refl _)),
    hs.volEuler]

variable [API] [v.D.TensorVol]
  (hv : (P.point v).Good (v.pushKLin k))

include hv

private theorem H_sub {X : F.gen.Cut} {Y : (F.red v).Cut} {W}
    (lin : F.IsLinear k) (h : F.Specializes v X Y W) :
    (P.point v).H Y.sub = P.gen.H X.sub := by
  funext U
  have a := hv.api.reads ⟨(lin.red v).cut Y, h.good_red.hasGood⟩ U
  have b := hp.gen.api.reads ⟨lin.gen.cut X, h.good_gen.hasGood⟩ U
  exact (a.congr (read_sub hp lin h)).uniq b

private theorem H_top (lin : F.IsLinear k) (h : F.over.HasGood) :
    (P.point v).H (F.red v) = P.gen.H F.gen := by
  obtain ⟨W,hW⟩ := h
  have a := hv.api.H_iso (F.red v).topSubIso.symm
    ⟨lin.red v, (F.good_red v hW).hasGood⟩
  have b := hp.gen.api.H_iso F.gen.topSubIso.symm
    ⟨lin.gen, (BLex.Good.gen hW).hasGood⟩
  rw [a, b]
  exact H_sub hp hv lin (F.specializes_top v hW)

private theorem pointLaw
    [ShortAPI] [stage.GradeAPI] [stage.SetupAPI] [LexSiteAPI] :
    PointLaw P k v where
  good := hv
  red := H_top hp hv
  sub := H_sub hp hv
  quot lin h := by
    rw [hv.H_quot (lin.red v) (BLex.good_red _ _ h.good) h.good_red,
      hp.gen.H_quot lin.gen (BLex.Good.gen h.good) h.good_gen,
      H_top hp hv lin h.good.hasGood, H_sub hp hv lin h]

end

public theorem pointAPI
    [API] [ShortAPI] [stage.GradeAPI] [stage.SetupAPI] [LexSiteAPI] : PointAPI where
  law v _ _ hp := by
    let := v.nMonoidal
    exact pointLaw hp (hp.api.good_push (v.n_linear _) v.n.vol_obj)

end OAI.NumberTheory.BSD.Probes
