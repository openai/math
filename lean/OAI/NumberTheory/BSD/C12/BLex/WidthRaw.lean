module

public import OAI.NumberTheory.BSD.C12.BLex.WidthMove
public import OAI.NumberTheory.BSD.C12.BLex.Scalars
public import OAI.NumberTheory.BSD.C06.Lex.WidthRaw
import OAI.NumberTheory.BSD.C06.Lex.WidthLinear

/-!
# Linearity and raw widths

Mirrors `WidthLinear`, `WidthRaw` of LexMod.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AC AG
open RankCircuits.EC (Geo)

/-! ## Linearity -/

section
variable {C : AC} [C.Tensor]

theorem isLinear_of_cogen [LexCogenAPI]
    {K : Type} [CommRing K] {s : C.KLin K}
    {S : LexChart} [Over K S.X] {F : BLex S C}
    {ι : Type*} (U : ι → S.Obj) (hc : LexMod.Cogen U)
    (h : ∀ i a, F.map (U i) (U i) (a • (U i).vb.id) = s.map (F.obj (U i)) a) :
    F.IsLinear s :=
  LexMod.isLinear_of_cogen U hc fun i a => congrArg Bundle.Hom.obj (h i a)

variable {E : Geo} {I J : Scope} {s : C.KLin Kalg}
variable {F : BLex (widthChart E J) C}

theorem IsLinear.act_smul (h : F.IsLinear s) (U V : Width) (a : Kalg) (t : MarkVal) :
    F.act U V (a • t) = s.act a (F.act U V t) :=
  Bundle.Hom.ext (h.over.act_smul U V a t)

theorem IsLinear.rawAct_smul (h : F.IsLinear s) (U V : Width) (a : Kalg) (t : MarkVal) :
    F.rawAct U V (a • t) = s.act a (F.rawAct U V t) :=
  Bundle.Hom.ext (h.over.rawAct_smul U V a t)

section
variable [EncodeAPI]

omit [C.Tensor] in
theorem scalarInt_eval (F : BLex (widthChart E J) C) (a : Kalg) (W : Width) :
    (F.scalarInt Kalg a).eval W = F.act W W (a • 1) :=
  Bundle.Hom.ext (F.over.scalarInt_eval a W)

theorem IsLinear.act_scalar (h : F.IsLinear s) (W : Width) (a : Kalg) :
    F.act W W (a • 1) = s.map (F.eval W) a :=
  Bundle.Hom.ext (h.over.act_scalar W a)

theorem IsLinear.rawAct_scalar (h : F.IsLinear s) (W : Width) (a : Kalg) :
    F.rawAct W W (a • 1) = s.map (F.rawEval W) a :=
  Bundle.Hom.ext (h.over.rawAct_scalar W a)

variable [LexCogenAPI]

theorem isLinear_of_probes {ι : Type*} (w : ι → Width)
    (hc : LexMod.Cogen (fun i => widthTag E J (w i)))
    (h : ∀ i a, F.act (w i) (w i) (a • 1) = s.map (F.eval (w i)) a) :
    F.IsLinear s :=
  LexMod.isLinear_of_probes w hc fun i a => congrArg Bundle.Hom.obj (h i a)

variable [stage.GradeAPI] [stage.SetupAPI] {D : Set Width}

theorem isLinear_of_grid (hd : IsGrid J D)
    (h : ∀ W ∈ D, ∀ a, F.act W W (a • 1) = s.map (F.eval W) a) :
    F.IsLinear s :=
  LexMod.isLinear_of_grid hd fun W hw a => congrArg Bundle.Hom.obj (h W hw a)

end

variable [stage.GradeAPI]

theorem IsLinear.change (h : F.IsLinear s) (c : WidthAffine I J) :
    (F.change c).IsLinear s :=
  h.over.change c

theorem IsLinear.shift (h : F.IsLinear s) {T : Width} (ht : GoodWidthIn J T) :
    (F.shift ht).IsLinear s :=
  h.over.shift ht

theorem IsLinear.subst (h : F.IsLinear s) {A : Width} (ha : RoundSubst A) (hs : A.On I J) :
    (F.subst ha hs).IsLinear s :=
  h.over.subst ha hs

theorem IsLinear.shrink (h : F.IsLinear s) (hs : I ⊆ J) :
    (F.shrink hs).IsLinear s :=
  h.over.shrink hs

variable (F)

omit [C.Tensor] in
theorem scalarInt_change (c : WidthAffine I J) (a : Kalg) :
    (F.change c).scalarInt Kalg a = (F.scalarInt Kalg a).change c :=
  Hom.ext (F.over.scalarInt_change c a)

omit [C.Tensor] in
theorem change_act_scalar [EncodeAPI] (c : WidthAffine I J) (W : Width) (a : Kalg) :
    (F.change c).act W W (a • 1) = F.act (c.wt W) (c.wt W) (a • 1) :=
  Bundle.Hom.ext (F.over.change_act_scalar c W a)

end

/-! ## Comparison to pull and twist -/

variable {E : Geo} {I J : Scope} {W T : Width}
variable {φ : AG.Hom (widthChart E J).X (widthChart E I).X}

section

variable [stage.GradeAPI] {C : AC} (F : BLex (widthChart E J) C)

section pull

variable (c : WidthAffine I J) (h : c.T = 0) (hp : φ = c.sub E)

def pullChangeIso :
    (F.pull (widthChart E I) φ).Iso (F.change c) :=
  F.preIso (c.prePullIso h hp)

@[simp] theorem pullChangeIso_over : (F.pullChangeIso c h hp).over = F.over.pullChangeIso c h hp := rfl
@[simp] theorem pullChangeIso_gen : (F.pullChangeIso c h hp).gen = F.gen.pullChangeIso c h hp := rfl

theorem pullChangeIso_eval (W : Width) :
    (F.pullChangeIso c h hp).eval W =
      F.mapIso (.ofVB ((tagLine E I W).pull φ).vb) (.ofTag (c.wt W))
        (c.rel_pull h hp W).iso.vb :=
  Bundle.Iso.ext (F.over.pullChangeIso_eval c h hp W)

theorem pullChangeIso_eval_hom [EncodeAPI] (W : Width) :
    ((F.pullChangeIso c h hp).eval W).hom =
      F.map (.ofVB ((tagLine E I W).pull φ).vb) (.ofTag (c.wt W))
        (decodeHom ((tagLine E I W).pull φ) (tagLine E J (c.wt W)) 1) :=
  Bundle.Hom.ext (F.over.pullChangeIso_eval_hom c h hp W)

end pull

def pullSubstIso {A : Width} (ha : RoundSubst A) (hs : A.On I J) :
    (F.pull (widthChart E I) (stage.sub E Kalg.I true J true I A)).Iso (F.subst ha hs) :=
  F.pullChangeIso (.linear ha hs) rfl rfl

@[simp] theorem pullSubstIso_over {A : Width} (ha : RoundSubst A) (hs : A.On I J) :
    (F.pullSubstIso ha hs).over = F.over.pullSubstIso ha hs := rfl
@[simp] theorem pullSubstIso_gen {A : Width} (ha : RoundSubst A) (hs : A.On I J) :
    (F.pullSubstIso ha hs).gen = F.gen.pullSubstIso ha hs := rfl

def pullShrinkIso (hs : I ⊆ J) :
    (F.pull (widthChart E I) (stage.resize E Kalg true J I)).Iso (F.shrink hs) :=
  F.pullChangeIso (.incl hs) rfl (WidthAffine.sub_incl E hs).symm

@[simp] theorem pullShrinkIso_over (hs : I ⊆ J) :
    (F.pullShrinkIso hs).over = F.over.pullShrinkIso hs := rfl
@[simp] theorem pullShrinkIso_gen (hs : I ⊆ J) :
    (F.pullShrinkIso hs).gen = F.gen.pullShrinkIso hs := rfl

theorem pullShrinkIso_eval_hom [EncodeAPI] (hs : I ⊆ J) (W : Width) :
    let M := (tagLine E I W).pull (stage.resize E Kalg true J I)
    ((F.pullShrinkIso hs).eval W).hom =
      F.map (.ofVB M.vb) (.ofTag (pullW (projW I) W))
        (decodeHom M (tagLine E J (pullW (projW I) W)) 1) :=
  Bundle.Hom.ext (F.over.pullShrinkIso_eval_hom hs W)

variable (ht : GoodWidthIn J T)

def twistShiftIso : (F.twist (widthLine E J T)).Iso (F.shift ht) :=
  F.preIso (WidthAffine.preShiftIso E ht)

@[simp] theorem twistShiftIso_over : (F.twistShiftIso ht).over = F.over.twistShiftIso ht := rfl
@[simp] theorem twistShiftIso_gen : (F.twistShiftIso ht).gen = F.gen.twistShiftIso ht := rfl

theorem twistShiftIso_eval (W : Width) :
    (F.twistShiftIso ht).eval W =
      F.mapIso (.ofVB ((tagLine E J W).vb.twist (widthLine E J T))) (.ofTag (W+T))
        ((VB.isoLineTwist _ _).trans (WidthAffine.rel_shift E ht W).iso.vb) :=
  Bundle.Iso.ext (F.over.twistShiftIso_eval ht W)

def shiftRawMap (s : MarkVal) : F.Hom (F.shift ht) :=
  F.preMap (WidthAffine.preShiftMap E ht s)

@[simp] theorem shiftRawMap_over (s : MarkVal) :
    (F.shiftRawMap ht s).over = F.over.shiftRawMap ht s := rfl
@[simp] theorem shiftRawMap_gen (s : MarkVal) : (F.shiftRawMap ht s).gen = F.gen.shiftRawMap ht s := rfl

theorem shiftRawMap_app (s : MarkVal) (U : (widthChart E J).Obj) :
    (F.shiftRawMap ht s).app U =
      ((F.twistShiftIso ht).app U).hom.comp
        (F.map U (.ofVB _) ((decode_section (widthLine E J T) s).act U.vb)) :=
  Bundle.Hom.ext (F.over.shiftRawMap_app ht s U)

variable [EncodeAPI]

theorem shiftRawMap_eval (s : MarkVal) (W : Width) :
    (F.shiftRawMap ht s).eval W = F.act W (W+T) s :=
  Bundle.Hom.ext (F.over.shiftRawMap_eval ht s W)

variable [stage.SetupAPI] [LexCogenAPI]

theorem shiftRawMap_eq {s : MarkVal} (hs : s ∈ marks E T) :
    F.shiftRawMap ht s = F.shiftMap ht hs :=
  Hom.ext (F.over.shiftRawMap_eq ht hs)

theorem shiftRawMap_project (s : MarkVal) :
    F.shiftRawMap ht (MarkLift.project (marks E T) s) = F.shiftRawMap ht s :=
  Hom.ext (F.over.shiftRawMap_project ht s)

theorem shiftRawMap_zero : F.shiftRawMap ht 0 = 0 :=
  Hom.ext (F.over.shiftRawMap_zero ht)

theorem shiftRawMap_add (s t : MarkVal) :
    F.shiftRawMap ht (s+t) = F.shiftRawMap ht s + F.shiftRawMap ht t :=
  Hom.ext (F.over.shiftRawMap_add ht s t)

variable {F} {G : BLex (widthChart E J) C}

theorem Hom.naturality_shiftRawMap (f : F.Hom G) (s : MarkVal) :
    (f.shift ht).comp (F.shiftRawMap ht s) = (G.shiftRawMap ht s).comp f :=
  Hom.ext (f.over.naturality_shiftRawMap ht s)

theorem Hom.naturality_shiftMap (f : F.Hom G) {s : MarkVal} (hs : s ∈ marks E T) :
    (f.shift ht).comp (F.shiftMap ht hs) = (G.shiftMap ht hs).comp f :=
  Hom.ext (f.over.naturality_shiftMap ht hs)

end

/-! ## Pencil sequences for raw widths -/

variable {U V : Width} {s t : MarkVal} {C : AC}
variable [EncodeAPI] [stage.GradeAPI]

variable (F : BLex (widthChart E J) C)

theorem lExact_rawPencil
    (hw : RawWidth true W) (hu : RawWidth true U) (hv : RawWidth true V)
    (iw : W.In J) (iu : U.In J) (iv : V.In J)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    ((F.rawAct W (W+U) s).prod (F.rawAct W (W+V) t)).obj.LExact
      ((F.rawAct (W+U) (W+U+V) (-t)).desc (F.rawAct (W+V) (W+U+V) s)).obj :=
  F.over.lExact_rawPencil hw hu hv iw iu iv hs ht hn

theorem short_rawPencil (hac : F.Acyclic (widthLine E J W).vb)
    (hw : RawWidth true W) (hu : RawWidth true U) (hv : RawWidth true V)
    (iw : W.In J) (iu : U.In J) (iv : V.In J)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    ((F.rawAct W (W+U) s).prod (F.rawAct W (W+V) t)).obj.Short
      ((F.rawAct (W+U) (W+U+V) (-t)).desc (F.rawAct (W+V) (W+U+V) s)).obj :=
  F.over.short_rawPencil hac hw hu hv iw iu iv hs ht hn

end OAI.NumberTheory.BSD.BLex
