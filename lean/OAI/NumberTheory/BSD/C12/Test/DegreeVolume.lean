module
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.C06.Lex.Scalars
public import OAI.NumberTheory.BSD.C15.Correction.Positive
import OAI.NumberTheory.BSD.C06.Poly.DegreeSplit
import OAI.NumberTheory.BSD.C06.Poly.DegreeChange
import OAI.NumberTheory.BSD.C06.XP.BinaryOps
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C12.Test.Recipe
public import OAI.NumberTheory.BSD.C12.Test.Volume
import OAI.NumberTheory.BSD.C12.Test.Positive
import OAI.NumberTheory.BSD.C12.Test.NeutralMore
import OAI.NumberTheory.BSD.C12.Test.RegularB
public import OAI.NumberTheory.BSD.C12.Test.DegreeAPI

/-!
# The degree form

Proof of `Probes.DegreeAPI`.

* Many probes as above in the neutral stage. Their box rank matches
  volume there; degree vanishes. Thus the Leibniz rule splits
  the extended degree against the same probe volumes.
* Hence XP and readings. For positivity use joint generation
  (see `Positive.lean`).
* In a general box, compute readings again by Leibniz and
  reassociation; the rank part gives the volume form in the generic
  stage, where the probes remain good. This also describes
  the effect of tensoring with a spectator bundle.

-/

-- avoid slow module instance synthesis on Kalg
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.Probes.Degree
open BLex EP
open LexMod (XPAPI XPStageAPI XPUpgradeAPI)

variable {E : Geo} {A : AC} [A.Tensor]
  {k : A.KLin Kalg}
  {s t u v w z : Scope}
  {F F' : BLex (widthChart E s) A} {G : BLex (widthChart E t) A} {H : BLex (widthChart E u) A}

abbrev swap (x : IsBox₂ F G H) : IsBox₂ G F H :=
  XP₂.ofOver _ _ _ x.over.swap

omit [A.Tensor] in
theorem same_neutral {F : LexMod (widthChart E s) A.N}
    {G : LexMod (widthChart E t) A.N} (e : t = s)
    (i : Nonempty (F.Iso (e ▸ G))) :
    Nonempty ((ofNeutral F).Iso (e ▸ ofNeutral G)) := by
  subst t
  exact ⟨i.some.ofNeutral⟩

theorem degree_box_congr [LexCogenAPI] [XPStageAPI]
    {G' : BLex (widthChart E v) A} {H' : BLex (widthChart E w) A}
    (p : FParts₂ s t u) (q : FParts₂ s v w)
    (x : IsBox₂ F G H) (y : IsBox₂ F' G' H')
    (i : F.Iso F') (e : v = t) (j : G.Iso (e ▸ G')) :
    H.degreeEuler = H'.degreeEuler := by
  subst v
  obtain rfl : u = w := p.union.symm.trans q.union
  exact (H.ofIso H' (Volume.cmp p (x.over.congr i.over j.over (.refl _)) y.over).some).degreeEuler_eq

section

variable [AG.stage.GradeAPI]

public theorem assoc [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI] [XPUpgradeAPI]
    {L : BLex (widthChart E v) A} {R : BLex (widthChart E w) A} {K : BLex (widthChart E z) A}
    (l : FParts₂ s t v) (r : FParts₂ t u w) (d : FParts₂ s w z)
    (x : IsBox₂ F G L) (y : IsBox₂ G H R) (a : IsBox₂ F R K) :
    Nonempty (IsBox₂ L H K) :=
  ⟨XP₂.ofOver _ _ _ (Volume.assocFlat l r d x.over y.over a.over
    (fun U => (L.obj U).flat) (fun U => (H.obj U).flat)).some⟩

theorem leibniz [XPAPI] [XPStageAPI] [EulerAPI]
    (x : IsBox₂ F G H) (p : FParts₂ s t u) (hF : F.Regular k) (hG : G.Regular k)
    {W V : Width} (hW : W.In s) (hV : V.In t) :
    H.degreeEuler (W+V) = F.degreeEuler W * G.rankEuler V + F.rankEuler W * G.degreeEuler V :=
  x.degreeEuler p hF.hasGood hG.hasGood (x.regular p hF hG).hasGood hW hV

end

variable [API] [A.Ntensor]
  {P : Probes E A.N} {T U : Finset Test}
  (hp : P.Good k.N)
include hp

theorem regular_many (h : Bunch T) : (P.manyB k T).Regular k :=
  (hp.api.regular_many h).ofNeutral

theorem good_many_proj (h : Bunch T) {r : ℚ} (hr : 0 < r) :
    (P.manyB k T).Good ((r:ℝ) • projW (axes T)) :=
  (hp.api.good_many_proj h hr).ofNeutral

theorem many_singleton (t) :
    Nonempty ((P.oneB t).Iso (axes_singleton t ▸ P.manyB k {t})) :=
  same_neutral _ (hp.api.many_singleton t)

theorem union (h : Bunch (T ∪ U)) (d : Disjoint T U) :
    Nonempty (IsBox₂ (P.manyB k T) (P.manyB k U) (P.manyB k (T ∪ U))) :=
  ⟨(hp.api.many_union h d).some.ofNeutral⟩

variable [XPStageAPI] [XPAPI] [LexCogenAPI]

theorem many_gen (h : Bunch T) :
    Nonempty ((P.gen.many k.G T).Iso (P.manyB k T).gen) :=
  ⟨(Volume.isBox hp.gen h).compare ((Volume.isBox hp h).push A.nG)
    ((h.parts.boxOK E).denseFor (hp.gen.api.regular_many h).linear (regular_many hp h).gen.linear)⟩

theorem tau_gen (h : Bunch T) :
    P.gen.tau k.G T = P.tau k.N T :=
  (many_gen hp h).some.volEuler_eq

theorem rank_xp (hF : F.Regular k) {T} (h : Bunch T) (d : Disjoint s (axes T)) :
    P.gen.xp k.G F.gen T = (F.box (s ∪ axes T) (P.manyB k T)).rankEuler := by
  have p := FParts₂.of_disjoint d
  exact (Volume.cmp p
    ((hF.gen.isBox (hp.gen.api.regular_many h) p).congr (.refl _) (many_gen hp h).some (.refl _))
    (hF.isBox (regular_many hp h) p).gen).some.volEuler_eq

omit [API] in
theorem rank_read (hF : F.Regular k) {t : Test} (d : Disjoint s t.scope) :
    P.gen.read F.gen t = (F.box (s ∪ t.scope) (P.oneB t)).rankEuler := by
  rw [rankEuler_gen,(hF.canBox (hp.regular_oneB t) (.of_disjoint d)).gen_eq]
  rfl

variable [AG.stage.GradeAPI] [EulerAPI]

omit [LexCogenAPI] in
theorem many_split (x : IsBox₂ F (P.manyB k T) H)
    (p : FParts₂ s (axes T) u) (hF : F.Regular k) (h : Bunch T) :
    Split s (axes T) H.degreeEuler F.degreeEuler (P.tau k.N T) := by
  intro W V hW hV
  have z : (P.manyB k T).degreeEuler = 0 := ofNeutral_degreeEuler _
  rw [leibniz x p hF (regular_many hp h) hW hV, z, Poly.zero_apply, mul_zero, add_zero]
  rfl

variable [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI] [XPUpgradeAPI]

theorem recipe (hF : F.Regular k) :
    Recipe (P.tau k.N) s (P.dxp k F) F.degreeEuler (P.dread F) := by
  have hon T : (P.dxp k F T).On (s ∪ axes T) :=
    (F.box _ (P.manyB k T)).degreeEuler_on
  refine
    { xp := {
        qt := hp.api.qt
        colors := .univ _
        sub := Finset.Subset.refl _
        «on» := fun T _ => hon T
        split := ?_ }
      empty := ?_
      singleton := ?_ }
  · intro T U h d
    have l := (h.mono Finset.subset_union_left).parts₂
    have r := h.bunch.parts₂ d
    have m := regular_many hp h.bunch.left
    obtain ⟨b⟩ := assoc l r h.parts₂
      (hF.isBox m l) (union hp h.bunch d).some
      (hF.isBox (regular_many hp h.bunch) h.parts₂)
    exact many_split hp b (h.parts₂_assoc d) (hF.box m l) h.bunch.right
  · have m := regular_many hp Bunch.empty
    have p : FParts₂ s (axes ∅) (s ∪ axes ∅) := .of_disjoint (by simp)
    exact poly_eq_of_split_empty (hp.api.qt) F.degreeEuler_on (hon ∅)
      (many_split hp (hF.isBox m p) p hF Bunch.empty)
  · intro t d
    have l := FParts₂.of_disjoint d
    have r : FParts₂ s (axes {t}) (s ∪ axes {t}) := .of_disjoint (by simpa)
    exact (degree_box_congr l r
      (hF.isBox (hp.regular_oneB t) l)
      (hF.isBox (regular_many hp (.singleton t)) r)
      (.refl _) (axes_singleton _) (many_singleton hp t).some).symm

variable [TestAPI]

theorem reads (hF : F.Regular k) (W) :
    ReadsOn s s (P.dread F) W (P.dH F W) :=
  (recipe hp hF).reads' W

theorem read_mix (hF : F.Regular k) (W) (r d : ℝ) :
    ReadsOn s s (fun t =>
      let R := F.box (s ∪ t.scope) (P.oneB t)
      r • R.degreeEuler + d • R.rankEuler)
      W (r • P.dH F W + d • P.gen.H F.gen W) :=
  (((reads hp hF W).smul r).add
      ((hp.gen.api.reads hF.gen W).smul d)).congr (fun t dis => by
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, rank_read hp hF dis]
        rfl)

theorem dH_iso (e : F.Iso F') (hF : F.Regular k) :
    P.dH F = P.dH F' := by
  funext W
  have hF' := hF.iso e
  symm
  refine (reads hp hF' W).uniq ((reads hp hF W).congr ?_)
  intro t d
  have l := FParts₂.of_disjoint d
  have m := hp.regular_oneB t
  exact degree_box_congr l l (hF.isBox m l) (hF'.isBox m l) e rfl (.refl _)

theorem dH_left (x : IsBox₂ F G H) (p : FParts₂ s t u)
    (hF : F.Regular k) (hG : G.Regular k)
    {W V : Width} (hW : W.In s) (hV : V.In t) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (P.dH H (W+V)).entry i j =
      G.rankEuler V • (P.dH F W).entry i j + G.degreeEuler V • (P.gen.H F.gen W).entry i j := by
  have hH := x.regular p hF hG
  have r := (read_mix hp hF W (G.rankEuler V) (G.degreeEuler V)).mono p.left
  symm
  rw [QPair.entry, QPair.entry, ← QPair.smul_apply, ← QPair.smul_apply, ← QPair.add_apply]
  refine r.spectator hW p.left (hV.mono p.right) (reads hp hH _) ?_ hi hj
  intro a d U hU
  have l := FParts₂.of_disjoint (d.mono_left p.left)
  have ha := hp.regular_oneB a
  have q := FParts₂.of_disjoint d
  obtain ⟨b⟩ := assoc l.swap p q.swap (swap (hF.isBox ha l)) x (swap (hH.isBox ha q))
  rw [dread, leibniz b (parts₂_spectator p d) (hF.box ha l) hG hU hV,
    Poly.add_apply, Poly.smul_apply, Poly.smul_apply]
  exact congrArg₂ _ (mul_comm _ _) (mul_comm _ _)

theorem dH_tensLeft (hF : F.Regular k) (X : A.Bundle) (W) :
    P.dH (F.tensLeft X) W = X.rank • P.dH F W + X.mass • P.gen.H F.gen W := by
  refine (reads hp (hF.tensLeft X) W).uniq ((read_mix hp hF W _ _).congr ?_)
  intro t d
  have p := FParts₂.of_disjoint d
  have m := hp.regular_oneB t
  let I := s ∪ t.scope
  let R := F.box I (P.oneB t)
  let R' := (F.tensLeft X).box I (P.oneB t)
  obtain ⟨e⟩ := Volume.linkBox (.tensLeft X.obj) p (hF.isBox m p).over ((hF.tensLeft X).isBox m p).over
    (F.over.rootLink _) (.id _)
  symm
  apply ((R.tensLeft X).ofIso R' e).degreeEuler_eq.symm.trans
  exact (degreeEuler_tensLeft X (hF.box m p).hasGood).trans (add_comm _ _)

variable [LexPSD]

omit [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI] [XPUpgradeAPI] [TestAPI] in
theorem dxp_nonneg (lin : F.IsLinear k) (ex : F.Exact)
    (neutral : F.base.Neutral) (hs : AllDiv s)
    {T} (hT : OK Set.univ s T) :
    (P.dxp k F T).Nonneg 0 := by
  have hF : F.Regular k := ⟨lin,ex.hasGood⟩
  exact degree_box_nonneg (hF.isBox (regular_many hp hT.bunch) hT.parts₂) hT.parts₂ ex neutral
    ofNeutral_eval_neutral (fun _ => good_many_proj hp hT.bunch) hs (axes_allDiv T)

theorem rules [LinkAPI] : P.DegreeRules k where
  good := hp
  regular_one := hp.regular_oneB
  regular_many := regular_many hp
  good_many_proj := good_many_proj hp
  many_union := union hp
  many_singleton := many_singleton hp
  many_two d := ⟨(hp.api.many_two d).some.ofNeutral⟩
  dxp_ok hF := (recipe hp hF).xp
  dxp_empty hF := (recipe hp hF).empty
  dxp_singleton hF _ d := (recipe hp hF).singleton d
  dxp_nonneg := dxp_nonneg hp
  dH_eq hF := (recipe hp hF).eq
  reads := reads hp
  dH_re hF _ _ _ _ _ hx hy := (recipe hp hF).re hx hy _
  dH_pos lin ex neutral hs :=
    (recipe hp ⟨lin, ex.hasGood⟩).pos .zero (fun _ => dxp_nonneg hp lin ex neutral hs)
  dH_box_left := dH_left hp
  dH_box_right x p hF hG W V hW hV _ _ hi hj := by
    rw [add_comm W V]
    exact dH_left hp (swap x) p.swap hG hF hV hW hi hj
  good_gen := hp.gen
  rank_read := rank_read hp
  rank_xp := rank_xp hp
  many_gen := many_gen hp
  tau_rank _ := rfl
  tau_gen := tau_gen hp
  dH_iso := dH_iso hp
  dH_tensLeft := dH_tensLeft hp
  dH_tensRight {s F} hF X W := by
    rw [← dH_iso hp (F.tensBraid X) (hF.tensLeft X), dH_tensLeft hp hF]

end OAI.NumberTheory.BSD.Probes.Degree

namespace OAI.NumberTheory.BSD.Probes.Degree

open LexMod EP

public theorem api [API] [XPStageAPI] [XPAPI] [LexCogenAPI] [EulerAPI]
    [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI] [XPUpgradeAPI]
    [TestAPI] [LexPSD] [AG.stage.GradeAPI] [LinkAPI] : DegreeAPI where
  rules hp := rules hp

end OAI.NumberTheory.BSD.Probes.Degree
