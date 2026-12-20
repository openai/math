module
public import OAI.NumberTheory.BSD.C12.Test.Degree
public import OAI.NumberTheory.BSD.C12.Test.GenAPI
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
public import OAI.NumberTheory.BSD.C12.Gram.Defs

import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.AG.Widths.Cross

/-!
# Degree form: API

See also `API.lean` for volume forms on the underlying generic fiber.
Use `hp.degree` for `hp : P.Good k.N`. See below for available lemmas
expressed as fields of `DegreeRules`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD
open EP

theorem BLex.IsLine.regular {E : Geo} {A : AC} [A.Tensor]
    {s : Scope} {F : BLex (widthChart E s) A} {k : A.KLin Kalg}
    (h : F.IsLine k) : F.Regular k :=
  ⟨h.linear, h.exact.hasGood⟩

namespace Probes

variable {E : Geo} {A : AC} [A.Tensor] [A.Ntensor]

local notation "M" => (fun s => BLex (widthChart E s) A)

structure DegreeRules (P : Probes E A.N) (k : A.KLin Kalg) : Prop where
  good : P.Good k.N
  -- Probe laws
  regular_one (t) : (P.oneB t).Regular k
  -- Products of probes
  regular_many {T} (hT : Bunch T) : (P.manyB k T).Regular k
  good_many_proj {T} (hT : Bunch T) {r : ℚ} (hr : 0 < r) :
    (P.manyB k T).Good ((r:ℝ) • projW (axes T))
  many_union {T U} (h : Bunch (T ∪ U)) (d : Disjoint T U) :
    Nonempty (BLex.IsBox₂ (P.manyB k T) (P.manyB k U) (P.manyB k (T ∪ U)))
  many_singleton (t) : Nonempty ((P.oneB t).Iso (axes_singleton t ▸ P.manyB k {t}))
  many_two {t u : Test} (d : Disjoint t.scope u.scope) :
    Nonempty (BLex.IsBox₂ (P.oneB t) (P.oneB u) (P.manyB k {t,u}))

  -- Extended family
  dxp_ok {s} {F : M s} (hF : F.Regular k) : XP (P.tau k.N) s (P.dxp k F)
  dxp_empty {s} {F : M s} (hF : F.Regular k) : P.dxp k F ∅ = F.degreeEuler
  dxp_singleton {s} {F : M s} (hF : F.Regular k) {t} (ht : Disjoint s t.scope) :
    P.dxp k F {t} = P.dread F t
  dxp_nonneg {s} {F : M s} (lin : F.IsLinear k) (ex : F.Exact)
    (neutral : F.base.Neutral) (hs : AllDiv s)
    {T} (hT : OK Set.univ s T) : (P.dxp k F T).Nonneg 0
  dH_eq {s} {F : M s} (hF : F.Regular k) : P.dH F = EP.H s (P.dxp k F)

  -- Convenient direct API, some redundant for users who don't need full XP
  reads {s} {F : M s} (hF : F.Regular k) (W) :
    ReadsOn s s (P.dread F) W (P.dH F W)
  dH_re {s} {F : M s} (hF : F.Regular k) {W : Width} (hW : W.In s)
    {c} {x y} (hx : RealRowIn s c x) (hy : RealRowIn s c y) :
    2 * (P.dH F W x.toQ y.toQ).re = F.degreeEuler.grad W (crossW x y)
  dH_pos {s} {F : M s} (lin : F.IsLinear k) (exact : F.Exact)
    (neutral : F.base.Neutral) (hs : AllDiv s) :
    (P.dH F 0).Pos
  dH_box_left {s t u} {F : M s} {G : M t} {R : M u}
    (e : BLex.IsBox₂ F G R) (part : FParts₂ s t u) (hF : F.Regular k) (hG : G.Regular k)
    {W V : Width} (hW : W.In s) (hV : V.In t) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (P.dH R (W+V)).entry i j =
      G.rankEuler V • (P.dH F W).entry i j + G.degreeEuler V • (P.gen.H F.gen W).entry i j

  dH_box_right {s t u} {F : M s} {G : M t} {R : M u}
    (e : BLex.IsBox₂ F G R) (part : FParts₂ s t u) (hF : F.Regular k) (hG : G.Regular k)
    {W V : Width} (hW : W.In s) (hV : V.In t) {i j} (hi : i ∈ t) (hj : j ∈ t) :
    (P.dH R (W+V)).entry i j =
      F.rankEuler W • (P.dH G V).entry i j + F.degreeEuler W • (P.gen.H G.gen V).entry i j

  good_gen : P.gen.Good k.G
  rank_read {s} {F : M s} (hF : F.Regular k) {t} (ht : Disjoint s t.scope) :
    P.gen.read F.gen t = (F.box (s ∪ t.scope) (P.oneB t)).rankEuler
  rank_xp {s} {F : M s} (hF : F.Regular k) {T} (hT : Bunch T) (ht : Disjoint s (axes T)) :
    P.gen.xp k.G F.gen T = (F.box (s ∪ axes T) (P.manyB k T)).rankEuler
  many_gen {T} (hT : Bunch T) :
    Nonempty ((P.gen.many k.G T).Iso (P.manyB k T).gen)
  tau_rank {T} (hT : Bunch T) : P.tau k.N T = (P.manyB k T).rankEuler
  tau_gen {T} (hT : Bunch T) : P.gen.tau k.G T = P.tau k.N T
  dH_tensLeft {s} {F : M s} (hF : F.Regular k) (X : A.Bundle) (W) :
    P.dH (F.tensLeft X) W = X.rank • P.dH F W + X.mass • P.gen.H F.gen W

  dH_tensRight {s} {F : M s} (hF : F.Regular k) (X : A.Bundle) (W) :
    P.dH (F.tensRight X) W = X.rank • P.dH F W + X.mass • P.gen.H F.gen W

  dH_iso {s} {F G : M s} (e : F.Iso G) (hF : F.Regular k) : P.dH F = P.dH G

class DegreeAPI : Prop where
  rules {E : Geo} {A : AC} [A.Tensor] [A.Ntensor]
    {P : Probes E A.N} {k : A.KLin Kalg} : P.Good k.N → P.DegreeRules k

theorem Good.degree [DegreeAPI] {A : AC} [A.Tensor] [A.Ntensor]
    {P : Probes E A.N} {k : A.KLin Kalg} : P.Good k.N → P.DegreeRules k :=
  DegreeAPI.rules

namespace DegreeRules

open scoped Quaternion

variable {P : Probes E A.N} {k : A.KLin Kalg} {s : Scope}
  {F : BLex (widthChart E s) A}
  (hp : P.DegreeRules k)
include hp

theorem dH_diag (hF : F.Regular k) {W : Width} (hW : W.In s)
    {c} {x} (hx : RealRowIn s c x) :
    (P.dH F W).diag x.toQ = F.degreeEuler.grad W (FMat.outer x) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [QPair.diag, hp.dH_re hF hW hx hx, crossW_self, two_smul, map_add, two_mul]

theorem dH_diag_entry (hF : F.Regular k) {W : Width} (hW : W.In s)
    {i} (hi : i ∈ s) (di : i.div = true) :
    (P.dH F W).entry i i = (F.degreeEuler.grad W i.sq : ℍ) := by
  rw [QPair.entry, (P.dH F W).self_eq_diag, ← i.toQ_row,
    hp.dH_diag hF hW (RealRowIn.axis hi rfl di)]

theorem degreeEuler_add_smul_sq (hF : F.Regular k) {W : Width} (hW : W.In s)
    {i} (hi : i ∈ s) (di : i.div = true) (r : ℝ) :
    F.degreeEuler (W + r • i.sq) = F.degreeEuler W + r * (P.dH F W).diag i.qrow := by
  rw [← i.toQ_row, hp.dH_diag hF hW (RealRowIn.axis hi rfl di)]
  exact F.degreeEuler.add_smul_outer i.sqRow W r

theorem dH_rotate [DegreeAPI] (hF : F.Regular k) (q W i j) :
    ((P.rotate q).dH F W).entry i j =
      (phase q i.color : ℍ) * (P.dH F W).entry i j * star (phase q j.color : ℍ) :=
  (hp.reads hF W).rotate_entry ((hp.good.rotate q).degree.reads hF W) (fun _ _ => rfl) i j

theorem dH_re_eq_pair (h : F.IsLine k)
    {c} {x y} (hx : RealRowIn s c x) (hy : RealRowIn s c y) :
    (P.dH F 0 x.toQ y.toQ).re = F.pair x y := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [hp.dH_re h.regular .zero hx hy, ← F.score_crossW, F.score_def, h.rank,
    inv_one, one_smul]
  rfl

theorem dH_entry_re (h : F.IsLine k)
    {i j} (hi : i ∈ s) (hj : j ∈ s) (di : i.div = true) (dj : j.div = true)
    (c : i.color = j.color) :
    ((P.dH F 0).entry i j).re = F.pair i.row j.row := by
  simpa only [Axis.toQ_row, QPair.entry] using
    hp.dH_re_eq_pair h (RealRowIn.axis hi c di) (RealRowIn.axis hj rfl dj)

theorem dH_score (h : F.IsLine k)
    {i} (hi : i ∈ s) (di : i.div = true) :
    (P.dH F 0).diag i.qrow = F.score i.sq :=
  (hp.dH_entry_re h hi hi di di rfl).trans (F.pair_self_axis i)

end DegreeRules
end Probes
end OAI.NumberTheory.BSD
