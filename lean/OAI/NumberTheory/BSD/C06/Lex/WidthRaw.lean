module
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove
import OAI.NumberTheory.BSD.C06.Lex.WidthSite
import OAI.NumberTheory.BSD.AG.Stage.SubComp

/-!
# Comparison to geometric twists and pulls

The precompositions for width changes are isomorphic to plain
pull-then-twist (`WidthAffine.preIso`). This file provides:

* `WidthAffine.preRawIso` more flexible about parameters
* `WidthAffine.preShiftIso` (from plain twist)
* `WidthAffine.prePullIso` (from plain pull), when offset is zero
* `F.twistShiftIso`, `F.pullChangeIso`, etc.
* `F.shiftRawMap`: multiplication by a marker, totalized even
  for invalid markers. Equals `F.shiftMap` if valid. Comes from
  a pre-level map.

These comparison isos act by the identity on fibers for untagged bundles;
on tags they are rigidified per the `Rel` framework (`decodeHom ... 1`).

Also gives pencil exactness for raw widths.
-/

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG

namespace LexChart.Pre

variable (S T : LexChart)

abbrev rawTwist (φ : AG.Hom T.X S.X) (L : Line T.X) : Pre S T :=
  (twist T L).comp (.pull S T φ)

def rawTwistIso {φ φ' : AG.Hom T.X S.X} {L L' : Line T.X} (hp : φ = φ') (hL : L = L') :
    (rawTwist S T φ L).Iso (rawTwist S T φ' L') where
  app U :=
    VB.isoOfFrameEq (show ∀ p, ((U.vb.pull φ).twist L).frame p =
      ((U.vb.pull φ').twist L').frame p from by subst φ' L'; intro; rfl)
  naturality _ _ _ := by subst φ' L'; rfl

def rawTwistZero (φ : AG.Hom T.X S.X) :
    (pull S T φ).Iso (rawTwist S T φ 0) where
  app U := (U.vb.pull φ).isoTwistZero.symm
  naturality _ _ _ := rfl

end LexChart.Pre

variable {E : Geo} {I J : Scope} {W T : Width}
variable {φ : AG.Hom (widthChart E J).X (widthChart E I).X}

namespace WidthAffine

theorem sub_shift (E : Geo) (ht : GoodWidthIn J T) :
    (shift ht).sub E = .id _ :=
  stage.sub_projW_self

theorem sub_incl (E : Geo) (hs : I ⊆ J) :
    (incl hs).sub E = stage.resize E Kalg true J I :=
  stage.sub_projW_target

variable [stage.GradeAPI]

section

variable (c : WidthAffine I J)
variable {L : Line (stage E Kalg true J)} (hp : φ = c.sub E) (hL : L = c.line E)

def preRawIso :
    (LexChart.Pre.rawTwist (widthChart E I) (widthChart E J) φ L).Iso (c.pre E) :=
  (LexChart.Pre.rawTwistIso _ _ hp hL).trans (c.preIso E)

variable {N : Line (stage E Kalg true J)} (hN : (tagLine E I W).pull φ + L = N)

include hp hL hN in
theorem rel_raw : stage.Rel N (tagLine E J (c.wt W)) := by
  subst N φ L
  exact c.rel_tag E W

theorem preRawIso_tag :
    (c.preRawIso hp hL).app (.ofTag W) =
      (VB.isoLineTwist' hN).trans (c.rel_raw hp hL hN).iso.vb := by
  subst N φ L; rfl

end

section

variable (c : WidthAffine I J) (h : c.T = 0) (hp : φ = c.sub E)

include h in
theorem line_zero (E : Geo) : c.line E = 0 := by
  rw [line, h]
  exact stage.line_zero ..

def prePullIso :
    (LexChart.Pre.pull (widthChart E I) (widthChart E J) φ).Iso (c.pre E) :=
  (LexChart.Pre.rawTwistZero _ _ φ).trans (c.preRawIso hp (c.line_zero h E).symm)

include h hp in
theorem rel_pull (W : Width) : stage.Rel ((tagLine E I W).pull φ) (tagLine E J (c.wt W)) :=
  c.rel_raw hp (c.line_zero h E).symm (add_zero _)

theorem prePullIso_tag (W : Width) :
    (c.prePullIso h hp).app (.ofTag W) = (c.rel_pull h hp W).iso.vb := by
  change ((((tagLine E I W).pull φ).vb.isoTwistZero).symm.trans
    ((c.preRawIso hp (c.line_zero h E).symm).app (.ofTag W))) = _
  rw [c.preRawIso_tag _ _ (add_zero _)]
  rfl

theorem prePullIso_hom_tag [EncodeAPI] (W : Width) :
    ((c.prePullIso h hp).app (.ofTag W)).hom =
      decodeHom ((tagLine E I W).pull φ) (tagLine E J (c.wt W)) 1 := by
  rw [prePullIso_tag, stage.Rel.iso_vb_hom]

end

variable (E) (ht : GoodWidthIn J T)

def preShiftIso :
    (LexChart.Pre.twist (widthChart E J) (widthLine E J T)).Iso ((shift ht).pre E) :=
  (shift ht).preRawIso (sub_shift E ht).symm rfl

include ht in
theorem rel_shift (W : Width) :
    stage.Rel (tagLine E J W + widthLine E J T) (tagLine E J (W+T)) :=
  (shift ht).rel_raw (W := W) (sub_shift E ht).symm rfl rfl

theorem preShiftIso_tag (W : Width) :
    (preShiftIso E ht).app (.ofTag W) =
      (VB.isoLineTwist (tagLine E J W) (widthLine E J T)).trans (rel_shift E ht W).iso.vb :=
  (shift ht).preRawIso_tag (W := W) (sub_shift E ht).symm rfl rfl

theorem preShiftIso_hom_tag [EncodeAPI] (W : Width) :
    ((preShiftIso E ht).app (.ofTag W)).hom =
      (decodeHom (tagLine E J W + widthLine E J T) (tagLine E J (W+T)) 1).comp
        (VB.isoLineTwist (tagLine E J W) (widthLine E J T)).hom := by
  rw [preShiftIso_tag, ← (rel_shift E ht W).iso_vb_hom]
  rfl

/-- Geometric map: multiply by a decoded marker. -/
def preShiftMap (s : MarkVal) :
    (LexChart.Pre.id (widthChart E J)).Hom ((shift ht).pre E) :=
  (preShiftIso E ht).hom.comp {
    app U := (decode_section (widthLine E J T) s).act U.vb
    naturality _ _ f := ((decode_section (widthLine E J T) s).act_naturality f).symm
  }

theorem preShiftMap_app (s : MarkVal) (U : (widthChart E J).Obj) :
    (preShiftMap E ht s).app U =
      ((preShiftIso E ht).app U).hom.comp ((decode_section (widthLine E J T) s).act U.vb) :=
  rfl

theorem preShiftMap_tag [EncodeAPI] (s : MarkVal) (W : Width) :
    (preShiftMap E ht s).app (.ofTag W) =
      decodeHom (tagLine E J W) (tagLine E J (W+T)) s := by
  apply encodeHom_injective (tagLine E J W) (tagLine E J (W+T))
  rw [preShiftMap_app, preShiftIso_tag, encodeHom_act_rel, encode_decode_project,
    encodeHom_decodeHom_project, (HasWidth.good E ht).realized_eq]
  exact congrArg (fun L => MarkLift.project L s) (tagMarks_add E W ht).symm

end WidthAffine

namespace LexMod

variable [stage.GradeAPI] {C : Stage} (F : LexMod (widthChart E J) C)

section pull

variable (c : WidthAffine I J) (h : c.T = 0) (hp : φ = c.sub E)

def pullChangeIso :
    (F.pull (widthChart E I) φ).Iso (F.change c) :=
  F.preIso (c.prePullIso h hp)

theorem pullChangeIso_eval (W : Width) :
    (F.pullChangeIso c h hp).eval W =
      F.mapIso (.ofVB ((tagLine E I W).pull φ).vb) (.ofTag (c.wt W))
        (c.rel_pull h hp W).iso.vb := by
  rw [pullChangeIso, Iso.eval, preIso_app, WidthAffine.prePullIso_tag]
  rfl

theorem pullChangeIso_eval_hom [EncodeAPI] (W : Width) :
    ((F.pullChangeIso c h hp).eval W).hom =
      F.map (.ofVB ((tagLine E I W).pull φ).vb) (.ofTag (c.wt W))
        (decodeHom ((tagLine E I W).pull φ) (tagLine E J (c.wt W)) 1) := by
  rw [pullChangeIso_eval, mapIso_hom, stage.Rel.iso_vb_hom]

end pull

def pullSubstIso {A : Width} (ha : RoundSubst A) (hs : A.On I J) :
    (F.pull (widthChart E I) (stage.sub E Kalg.I true J true I A)).Iso (F.subst ha hs) :=
  F.pullChangeIso (.linear ha hs) rfl rfl

def pullShrinkIso (hs : I ⊆ J) :
    (F.pull (widthChart E I) (stage.resize E Kalg true J I)).Iso (F.shrink hs) :=
  F.pullChangeIso (.incl hs) rfl (WidthAffine.sub_incl E hs).symm

theorem pullShrinkIso_eval_hom [EncodeAPI] (hs : I ⊆ J) (W : Width) :
    let M := (tagLine E I W).pull (stage.resize E Kalg true J I)
    ((F.pullShrinkIso hs).eval W).hom =
      F.map (.ofVB M.vb) (.ofTag (pullW (projW I) W))
        (decodeHom M (tagLine E J (pullW (projW I) W)) 1) :=
  F.pullChangeIso_eval_hom (.incl hs) rfl (WidthAffine.sub_incl E hs).symm W

variable (ht : GoodWidthIn J T)

def twistShiftIso : (F.twist (widthLine E J T)).Iso (F.shift ht) :=
  F.preIso (WidthAffine.preShiftIso E ht)

theorem twistShiftIso_eval (W : Width) :
    (F.twistShiftIso ht).eval W =
      F.mapIso (.ofVB ((tagLine E J W).vb.twist (widthLine E J T))) (.ofTag (W+T))
        ((VB.isoLineTwist _ _).trans (WidthAffine.rel_shift E ht W).iso.vb) := by
  rw [twistShiftIso, Iso.eval, preIso_app, WidthAffine.preShiftIso_tag]
  rfl

def shiftRawMap (s : MarkVal) : F.Hom (F.shift ht) :=
  F.preMap (WidthAffine.preShiftMap E ht s)

theorem shiftRawMap_app (s : MarkVal) (U : (widthChart E J).Obj) :
    (F.shiftRawMap ht s).app U =
      ((F.twistShiftIso ht).app U).hom.comp
        (F.map U (.ofVB _) ((decode_section (widthLine E J T) s).act U.vb)) :=
  F.map_comp U (.ofVB _) _
    ((WidthAffine.preShiftIso E ht).app U).hom
    ((decode_section (widthLine E J T) s).act U.vb)

variable [EncodeAPI]

theorem shiftRawMap_eval (s : MarkVal) (W : Width) :
    (F.shiftRawMap ht s).eval W = F.act W (W+T) s := by
  rw [shiftRawMap, Hom.eval, preMap_app, WidthAffine.preShiftMap_tag]
  rfl

variable [stage.SetupAPI] [LexCogenAPI]

theorem shiftRawMap_eq {s : MarkVal} (hs : s ∈ marks E T) :
    F.shiftRawMap ht s = F.shiftMap ht hs :=
  Hom.eval_ext fun _ => by rw [shiftRawMap_eval, shiftMap_eval]

theorem shiftRawMap_project (s : MarkVal) :
    F.shiftRawMap ht (MarkLift.project (marks E T) s) = F.shiftRawMap ht s :=
  Hom.eval_ext fun W => by
    rw [shiftRawMap_eval, shiftRawMap_eval, ← tagMarks_add E W ht, act_project]

theorem shiftRawMap_zero : F.shiftRawMap ht 0 = 0 :=
  Hom.eval_ext fun _ => by rw [shiftRawMap_eval, act_zero]; rfl

theorem shiftRawMap_add (s t : MarkVal) :
    F.shiftRawMap ht (s+t) = F.shiftRawMap ht s + F.shiftRawMap ht t :=
  Hom.eval_ext fun W => by
    change _ = (F.shiftRawMap ht s).eval W + (F.shiftRawMap ht t).eval W
    rw [shiftRawMap_eval, shiftRawMap_eval, shiftRawMap_eval, act_add]

variable {F} {G : LexMod (widthChart E J) C}

theorem Hom.naturality_shiftRawMap (f : F.Hom G) (s : MarkVal) :
    (f.shift ht).comp (F.shiftRawMap ht s) = (G.shiftRawMap ht s).comp f :=
  Hom.eval_ext fun _ => by
    rw [comp_eval, comp_eval, shift_eval, shiftRawMap_eval, shiftRawMap_eval, naturality_act]

theorem Hom.naturality_shiftMap (f : F.Hom G) {s : MarkVal} (hs : s ∈ marks E T) :
    (f.shift ht).comp (F.shiftMap ht hs) = (G.shiftMap ht hs).comp f := by
  rw [← shiftRawMap_eq, ← shiftRawMap_eq, naturality_shiftRawMap]

end LexMod

/-! ## Pencil sequences for raw widths -/

variable {U V : Width} {s t : MarkVal} {C : Stage}
variable [EncodeAPI] [stage.GradeAPI]

theorem realized_widthLine_add (E : Geo) (hw : RawWidth true W) (hu : RawWidth true U)
    (iw : W.In J) (iu : U.In J) :
    realized (widthLine E J (W+U) - widthLine E J W) = marks E U := by
  have h : HasWidth (widthLine E J (W+U) - widthLine E J W) (W+U-W) :=
    (HasWidth.line E (hw.add hu) (iw.add iu)).sub (.line E hw iw)
  rw [add_sub_cancel_left] at h
  exact h.realized_eq

theorem ses_rawPencil
    (hw : RawWidth true W) (hu : RawWidth true U) (hv : RawWidth true V)
    (iw : W.In J) (iu : U.In J) (iv : V.In J)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    let L := widthLine E J
    VB.SES ((decodeHom (L W) (L (W+U)) s).prod (decodeHom (L W) (L (W+V)) t))
      ((decodeHom (L (W+U)) (L (W+U+V)) (-t)).coprod (decodeHom (L (W+V)) (L (W+U+V)) s)) := by
  refine ses_decodeHom ?_ ?_ ?_ ?_ hn
  · rwa [realized_widthLine_add E hw hu iw iu]
  · rwa [realized_widthLine_add E hw hv iw iv]
  · rwa [realized_widthLine_add E (hw.add hu) hv (iw.add iu) iv]
  · rwa [add_right_comm W U V, realized_widthLine_add E (hw.add hv) hu (iw.add iv) iu]

variable (F : LexMod (widthChart E J) C)

theorem LexMod.lExact_rawPencil
    (hw : RawWidth true W) (hu : RawWidth true U) (hv : RawWidth true V)
    (iw : W.In J) (iu : U.In J) (iv : V.In J)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    ((F.rawAct W (W+U) s).prod (F.rawAct W (W+V) t)).LExact
      ((F.rawAct (W+U) (W+U+V) (-t)).desc (F.rawAct (W+V) (W+U+V) s)) :=
  F.hom_prod_ses (ses_rawPencil hw hu hv iw iu iv hs ht hn)

theorem LexMod.short_rawPencil (hac : F.Acyclic (widthLine E J W).vb)
    (hw : RawWidth true W) (hu : RawWidth true U) (hv : RawWidth true V)
    (iw : W.In J) (iu : U.In J) (iv : V.In J)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    ((F.rawAct W (W+U) s).prod (F.rawAct W (W+V) t)).Short
      ((F.rawAct (W+U) (W+U+V) (-t)).desc (F.rawAct (W+V) (W+U+V) s)) :=
  hac.hom_prod_ses (ses_rawPencil hw hu hv iw iu iv hs ht hn)

end OAI.NumberTheory.BSD
