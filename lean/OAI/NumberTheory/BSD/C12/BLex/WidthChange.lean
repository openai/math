module

public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C12.BLex.Pre
public import OAI.NumberTheory.BSD.C03.Coprod
public import OAI.NumberTheory.BSD.C06.Lex.WidthChange

/-!
# Marker action and affine width change at bundle level

Mirrors `OAI.NumberTheory.BSD.C06.Lex.WidthAct`, `OAI.NumberTheory.BSD.C06.Lex.WidthChange`.

* Marker action composition.
* `F.evalCongr` (same rounding), `F.evalZero` (zero to base).
* NoBase pencils.
* `F.change`, `F.shift`, `F.subst`, `F.shrink`. Strict on tags.
* `F.change_act`, `F.shift_act`, etc.
-/

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG
open AC

section markers

variable {E : Geo} {J : Scope} {U V W : Width} {s t : MarkVal}

variable {C : AC} (F : BLex (widthChart E J) C)

section

variable [EncodeAPI]

theorem act_encodeHom (f : (tagLine E J U).vb ⟶ᵥ (tagLine E J V).vb) :
    F.act U V (encodeHom (tagLine E J U) (tagLine E J V) f) =
      F.map (.ofTag U) (.ofTag V) f :=
  Bundle.Hom.ext (F.over.act_encodeHom f)

theorem act_project (U V : Width) (s : MarkVal) :
    F.act U V (MarkLift.project (tagMarks E J U V) s) = F.act U V s :=
  Bundle.Hom.ext (F.over.act_project U V s)

@[simp] theorem act_one (W : Width) : F.act W W 1 = (F.eval W).id :=
  Bundle.Hom.ext (F.over.act_one W)

theorem act_mul_tag (ht : t ∈ tagMarks E J V W) (hs : s ∈ tagMarks E J U V) :
    F.act U W (t * s) = (F.act V W t).comp (F.act U V s) :=
  Bundle.Hom.ext (F.over.act_mul_tag ht hs)

theorem rawAct_encodeHom (f : (widthLine E J U).vb ⟶ᵥ (widthLine E J V).vb) :
    F.rawAct U V (encodeHom (widthLine E J U) (widthLine E J V) f) = F.hom f :=
  Bundle.Hom.ext (F.over.rawAct_encodeHom f)

theorem rawAct_project (U V : Width) (s : MarkVal) :
    F.rawAct U V (MarkLift.project (realized (widthLine E J V - widthLine E J U)) s) =
      F.rawAct U V s :=
  Bundle.Hom.ext (F.over.rawAct_project U V s)

@[simp] theorem rawAct_one (W : Width) : F.rawAct W W 1 = (F.rawEval W).id :=
  Bundle.Hom.ext (F.over.rawAct_one W)

theorem rawAct_mul_realized
    (ht : t ∈ realized (widthLine E J W - widthLine E J V))
    (hs : s ∈ realized (widthLine E J V - widthLine E J U)) :
    F.rawAct U W (t * s) = (F.rawAct V W t).comp (F.rawAct U V s) :=
  Bundle.Hom.ext (F.over.rawAct_mul_realized ht hs)

variable [stage.GradeAPI]

theorem act_mul_diff (hu : GoodWidthIn J (V-U)) (hv : GoodWidthIn J (W-V))
    (ht : t ∈ marks E (W-V)) (hs : s ∈ marks E (V-U)) :
    F.act U W (t * s) = (F.act V W t).comp (F.act U V s) :=
  Bundle.Hom.ext (F.over.act_mul_diff hu hv ht hs)

theorem act_mul (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (hw : GoodWidthIn J W)
    (ht : t ∈ marks E (W-V)) (hs : s ∈ marks E (V-U)) :
    F.act U W (t * s) = (F.act V W t).comp (F.act U V s) :=
  Bundle.Hom.ext (F.over.act_mul hu hv hw ht hs)

theorem act_mul_add (W : Width) (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (ht : t ∈ marks E V) (hs : s ∈ marks E U) :
    F.act W (W+U+V) (t * s) = (F.act (W+U) (W+U+V) t).comp (F.act W (W+U) s) :=
  Bundle.Hom.ext (F.over.act_mul_add W hu hv ht hs)

theorem rawAct_mul (hu : RawWidth true U) (hv : RawWidth true V) (hw : RawWidth true W)
    (iu : U.In J) (iv : V.In J) (iw : W.In J)
    (ht : t ∈ marks E (W-V)) (hs : s ∈ marks E (V-U)) :
    F.rawAct U W (t * s) = (F.rawAct V W t).comp (F.rawAct U V s) :=
  Bundle.Hom.ext (F.over.rawAct_mul hu hv hw iu iv iw ht hs)

end

/-! ## Equal-width isomorphisms -/

section

variable [EncodeAPI]

theorem act_one_comp (U : Width) (h : roundWidth J V = roundWidth J W) (s : MarkVal) :
    (F.act V W 1).comp (F.act U V s) = F.act U W s :=
  Bundle.Hom.ext (F.over.act_one_comp U h s)

theorem act_comp_one (W : Width) (h : roundWidth J U = roundWidth J V) (s : MarkVal) :
    (F.act V W s).comp (F.act U V 1) = F.act U W s :=
  Bundle.Hom.ext (F.over.act_comp_one W h s)

end

def evalCongr (h : roundWidth J U = roundWidth J V) : F.eval U ≅ᵦ F.eval V :=
  F.mapIso _ _ (LexMod.rel_tag h).iso.vb

@[simp] theorem evalCongr_obj (h : roundWidth J U = roundWidth J V) :
    (F.evalCongr h).obj = F.over.evalCongr h := rfl
@[simp] theorem evalCongr_fiber (h : roundWidth J U = roundWidth J V) :
    (F.evalCongr h).fiber = F.gen.evalCongr h := rfl

section

variable [EncodeAPI]

theorem evalCongr_hom (h : roundWidth J U = roundWidth J V) :
    (F.evalCongr h).hom = F.act U V 1 :=
  Bundle.Hom.ext (F.over.evalCongr_hom h)

theorem evalCongr_symm_hom (h : roundWidth J U = roundWidth J V) :
    (F.evalCongr h).symm.hom = F.act V U 1 :=
  Bundle.Hom.ext (F.over.evalCongr_symm_hom h)

@[simp] theorem evalCongr_symm (h : roundWidth J U = roundWidth J V) :
    (F.evalCongr h).symm = F.evalCongr h.symm :=
  Bundle.Iso.ext (F.over.evalCongr_symm h)

@[simp] theorem evalCongr_refl (W : Width) :
    F.evalCongr (U := W) rfl = .refl _ :=
  Bundle.Iso.ext (F.over.evalCongr_refl W)

@[simp] theorem evalCongr_trans (h : roundWidth J U = roundWidth J V)
    (g : roundWidth J V = roundWidth J W) :
    (F.evalCongr h).trans (F.evalCongr g) = F.evalCongr (h.trans g) :=
  Bundle.Iso.ext (F.over.evalCongr_trans h g)

@[simp] theorem evalCongr_act (U : Width) (h : roundWidth J V = roundWidth J W)
    (s : MarkVal) :
    (F.evalCongr h).hom ∘ᵦ F.act U V s = F.act U W s :=
  Bundle.Hom.ext (Obj.Hom.ext (F.over.evalCongr_act U h s))

@[simp] theorem act_evalCongr (W : Width) (h : roundWidth J U = roundWidth J V)
    (s : MarkVal) :
    F.act V W s ∘ᵦ (F.evalCongr h).hom = F.act U W s :=
  Bundle.Hom.ext (Obj.Hom.ext (F.over.act_evalCongr W h s))

end

theorem Hom.eval_evalCongr {F G : BLex (widthChart E J) C}
    (t : F.Hom G) (h : roundWidth J U = roundWidth J V) :
    t.eval V ∘ᵦ (F.evalCongr h).hom = (G.evalCongr h).hom ∘ᵦ t.eval U :=
  t.naturality _ _ _

section

variable [stage.GradeAPI]

def evalZero : F.eval 0 ≅ᵦ F.base :=
  F.mapIso _ _ (LexMod.rel_tag_zero E J).iso.vb

@[simp] theorem evalZero_obj : F.evalZero.obj = F.over.evalZero := rfl
@[simp] theorem evalZero_fiber : F.evalZero.fiber = F.gen.evalZero := rfl

theorem evalZero_hom [EncodeAPI] : F.evalZero.hom =
    F.map (.ofTag 0) (.ofVB (Line.vb 0)) (decodeHom (tagLine E J 0) 0 1) := by
  rw [evalZero, mapIso_hom, stage.Rel.iso_vb_hom]

theorem evalZero_symm_hom [EncodeAPI] : F.evalZero.symm.hom =
    F.map (.ofVB (Line.vb 0)) (.ofTag 0) (decodeHom 0 (tagLine E J 0) 1) := by
  rw [evalZero, mapIso_symm_hom, stage.Rel.iso_vb_inv]

theorem isAcyclic_zero_iff : F.IsAcyclic 0 ↔ F.Acyclic (Line.vb 0) :=
  F.acyclic_iff (LexMod.rel_tag_zero ..).iso.vb

variable {F} {G : BLex (widthChart E J) C}

theorem Hom.base_evalZero (t : F.Hom G) :
    t.base ∘ᵦ F.evalZero.hom = G.evalZero.hom ∘ᵦ t.eval 0 :=
  t.naturality _ _ _

theorem Hom.eval_evalZero_symm (t : F.Hom G) :
    t.eval 0 ∘ᵦ F.evalZero.symm.hom = G.evalZero.symm.hom ∘ᵦ t.base :=
  Bundle.Hom.ext (Obj.Hom.ext t.over.eval_evalZero_symm)

end

/-! ## Basepoint-free pencils -/

/-- Exact basic step. -/
abbrev StepShort (W : Width) (i : Axis) : Prop :=
  ((F.act W (W + 2 • i.sq) (markZ E i ^ 2)).prod
    (F.act W (W + 2 • i.sq) (markX E i))).obj.Short
    ((F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (-markX E i)).desc
      (F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (markZ E i ^ 2))).obj

variable [EncodeAPI]

theorem lExact_tag {X : Width} (hs : s ∈ tagMarks E J W U)
    (ht : t ∈ tagMarks E J W V) (hu : t ∈ tagMarks E J U X)
    (hv : s ∈ tagMarks E J V X) (hn : NoBase s t) :
    ((F.act W U s).prod (F.act W V t)).obj.LExact ((F.act U X (-t)).desc (F.act V X s)).obj :=
  F.over.lExact_tag hs ht hu hv hn

theorem short_tag {X : Width} (hac : F.IsAcyclic W) (hs : s ∈ tagMarks E J W U)
    (ht : t ∈ tagMarks E J W V) (hu : t ∈ tagMarks E J U X)
    (hv : s ∈ tagMarks E J V X) (hn : NoBase s t) :
    ((F.act W U s).prod (F.act W V t)).obj.Short ((F.act U X (-t)).desc (F.act V X s)).obj :=
  F.over.short_tag hac hs ht hu hv hn

variable [stage.GradeAPI]

theorem lExact_pencil (W : Width)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    ((F.act W (W+U) s).prod (F.act W (W+V) t)).obj.LExact
      ((F.act (W+U) (W+U+V) (-t)).desc (F.act (W+V) (W+U+V) s)).obj :=
  F.over.lExact_pencil W hu hv hs ht hn

theorem short_pencil (hac : F.IsAcyclic W)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    ((F.act W (W+U) s).prod (F.act W (W+V) t)).obj.Short
      ((F.act (W+U) (W+U+V) (-t)).desc (F.act (W+V) (W+U+V) s)).obj :=
  F.over.short_pencil hac hu hv hs ht hn

theorem Good.short_pencil {F} (h : @Good E J C F W)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    ((F.act W (W+U) s).prod (F.act W (W+V) t)).obj.Short
      ((F.act (W+U) (W+U+V) (-t)).desc (F.act (W+V) (W+U+V) s)).obj :=
  F.short_pencil h.isAcyclic hu hv hs ht hn

variable [MarkAPI] {i : Axis}

theorem lExact_step (W : Width) (hi : i ∈ J) :
    ((F.act W (W + 2 • i.sq) (markZ E i ^ 2)).prod
      (F.act W (W + 2 • i.sq) (markX E i))).obj.LExact
      ((F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (-markX E i)).desc
        (F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (markZ E i ^ 2))).obj :=
  F.over.lExact_step W hi

theorem short_step (hac : F.IsAcyclic W) (hi : i ∈ J) :
    ((F.act W (W + 2 • i.sq) (markZ E i ^ 2)).prod
      (F.act W (W + 2 • i.sq) (markX E i))).obj.Short
      ((F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (-markX E i)).desc
        (F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (markZ E i ^ 2))).obj :=
  F.over.short_step hac hi

theorem Good.short_step {F} (h : @Good E J C F W) (hi : i ∈ J) :
    ((F.act W (W + 2 • i.sq) (markZ E i ^ 2)).prod
      (F.act W (W + 2 • i.sq) (markX E i))).obj.Short
      ((F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (-markX E i)).desc
        (F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (markZ E i ^ 2))).obj :=
  F.short_step h.isAcyclic hi

end markers

/-! ## Affine change -/

variable {E : Geo} {I J : Scope} {A T U V W : Width}

variable {C : AC} [stage.GradeAPI] (F : BLex (widthChart E J) C)
variable (c : WidthAffine I J)

@[implicit_reducible] def change : BLex (widthChart E I) C :=
  F.pre (c.pre E)

@[acproj] theorem change_over : (F.change c).over = F.over.change c := rfl
@[acproj] theorem change_gen : (F.change c).gen = F.gen.change c := rfl

abbrev shift (ht : GoodWidthIn J T) :=
  F.change (.shift ht)

abbrev subst (ha : RoundSubst A) (hs : A.On I J) :=
  F.change (.linear ha hs)

abbrev shrink (h : I ⊆ J) :=
  F.change (.incl h)

theorem change_eq_pre : F.change c = F.pre (c.pre E) := rfl

theorem change_eval (W : Width) :
    (F.change c).eval W = F.eval (c.wt W) := rfl

theorem change_on (M : VB (stage E Kalg true I)) :
    (F.change c).on M = F.on ((M.pull (c.sub E)).twist (c.line E)) := rfl

theorem change_hom {M N : VB (stage E Kalg true I)} (f : M ⟶ᵥ N) :
    (F.change c).hom f = F.hom ((f.pull (c.sub E)).twist (c.line E)) := rfl

theorem shift_eval (ht : GoodWidthIn J T) (W : Width) :
    (F.shift ht).eval W = F.eval (W+T) := rfl

theorem subst_eval (ha : RoundSubst A) (hs : A.On I J) (W : Width) :
    (F.subst ha hs).eval W = F.eval (pullW A W) := rfl

theorem shrink_eval (h : I ⊆ J) (W : Width) :
    (F.shrink h).eval W = F.eval (pullW (projW I) W) := rfl

section

variable [EncodeAPI] {s : MarkVal}

theorem change_act_tag (hs : s ∈ tagMarks E I U V) :
    (F.change c).act U V s = F.act (c.wt U) (c.wt V) (pullM c.A s) :=
  Bundle.Hom.ext (F.over.change_act_tag c hs)

theorem change_act (hu : GoodWidthIn I U) (hv : GoodWidthIn I V)
    (hs : s ∈ marks E (V-U)) :
    (F.change c).act U V s = F.act (c.wt U) (c.wt V) (pullM c.A s) :=
  Bundle.Hom.ext (F.over.change_act c hu hv hs)

theorem change_act_of_proj (h : c.A = projW I) (U V : Width) (s : MarkVal) :
    (F.change c).act U V s = F.act (c.wt U) (c.wt V) s :=
  Bundle.Hom.ext (F.over.change_act_of_proj c h U V s)

theorem change_act_project (U V : Width) (s : MarkVal) :
    (F.change c).act U V s =
      F.act (c.wt U) (c.wt V) (pullM c.A (MarkLift.project (tagMarks E I U V) s)) :=
  Bundle.Hom.ext (F.over.change_act_project c U V s)

theorem subst_act (ha : RoundSubst A) (hd : A.On I J)
    (hu : GoodWidthIn I U) (hv : GoodWidthIn I V) (hs : s ∈ marks E (V-U)) :
    (F.subst ha hd).act U V s = F.act (pullW A U) (pullW A V) (pullM A s) :=
  Bundle.Hom.ext (F.over.subst_act ha hd hu hv hs)

theorem shift_act (ht : GoodWidthIn J T) (U V : Width) (s : MarkVal) :
    (F.shift ht).act U V s = F.act (U+T) (V+T) s :=
  Bundle.Hom.ext (F.over.shift_act ht U V s)

theorem shrink_act (h : I ⊆ J) (U V : Width) (s : MarkVal) :
    (F.shrink h).act U V s = F.act (pullW (projW I) U) (pullW (projW I) V) s :=
  Bundle.Hom.ext (F.over.shrink_act h U V s)

end

/-! ## Shrinking -/

section

variable (h : I ⊆ J)

def shrinkEval (hw : GoodWidthIn I W) : (F.shrink h).eval W ≅ᵦ F.eval W :=
  F.evalCongr (U := pullW (projW I) W) (congrArg _ hw.2.pullW_proj)

@[simp] theorem shrinkEval_obj (hw : GoodWidthIn I W) :
    (F.shrinkEval h hw).obj = F.over.shrinkEval h hw := rfl
@[simp] theorem shrinkEval_fiber (hw : GoodWidthIn I W) :
    (F.shrinkEval h hw).fiber = F.gen.shrinkEval h hw := rfl

theorem shrinkEval_eq (hw : GoodWidthIn I W) :
    F.shrinkEval h hw =
      F.evalCongr (U := pullW (projW I) W) (congrArg _ hw.2.pullW_proj) := rfl

theorem shrinkEval_act [EncodeAPI] (hu : GoodWidthIn I U) (hv : GoodWidthIn I V)
    (s : MarkVal) :
    (F.shrinkEval h hv).hom ∘ᵦ (F.shrink h).act U V s = F.act U V s ∘ᵦ (F.shrinkEval h hu).hom :=
  Bundle.Hom.ext (Obj.Hom.ext (F.over.shrinkEval_act h hu hv s))

end

/-! ## Transformations -/

variable {F} {G : BLex (widthChart E J) C}

namespace Hom

def change (e : F.Hom G) : (F.change c).Hom (G.change c) :=
  e.pre (c.pre E)

@[simp] theorem change_over (e : F.Hom G) : (e.change c).over = e.over.change c := rfl
@[simp] theorem change_gen (e : F.Hom G) : (e.change c).gen = e.gen.change c := rfl

abbrev shift (ht : GoodWidthIn J T) (e : F.Hom G) :
    (F.shift ht).Hom (G.shift ht) :=
  e.change (.shift ht)

abbrev subst (ha : RoundSubst A) (hs : A.On I J) (e : F.Hom G) :
    (F.subst ha hs).Hom (G.subst ha hs) :=
  e.change (.linear ha hs)

abbrev shrink (h : I ⊆ J) (e : F.Hom G) :
    (F.shrink h).Hom (G.shrink h) :=
  e.change (.incl h)

theorem change_eval (e : F.Hom G) (W : Width) :
    (e.change c).eval W = e.eval (c.wt W) := rfl

theorem shift_eval (ht : GoodWidthIn J T) (e : F.Hom G) (W : Width) :
    (e.shift ht).eval W = e.eval (W+T) := rfl

end Hom

namespace Iso

def change (e : F.Iso G) : (F.change c).Iso (G.change c) :=
  e.pre (c.pre E)

@[simp] theorem change_over (e : F.Iso G) : (e.change c).over = e.over.change c := rfl
@[simp] theorem change_gen (e : F.Iso G) : (e.change c).gen = e.gen.change c := rfl

abbrev shift (ht : GoodWidthIn J T) (e : F.Iso G) :
    (F.shift ht).Iso (G.shift ht) :=
  e.change (.shift ht)

abbrev subst (ha : RoundSubst A) (hs : A.On I J) (e : F.Iso G) :
    (F.subst ha hs).Iso (G.subst ha hs) :=
  e.change (.linear ha hs)

abbrev shrink (h : I ⊆ J) (e : F.Iso G) :
    (F.shrink h).Iso (G.shrink h) :=
  e.change (.incl h)

theorem change_eval (e : F.Iso G) (W : Width) :
    (e.change c).eval W = e.eval (c.wt W) := rfl

theorem shift_eval (ht : GoodWidthIn J T) (e : F.Iso G) (W : Width) :
    (e.shift ht).eval W = e.eval (W+T) := rfl

end Iso

theorem Hom.eval_shrinkEval (e : F.Hom G) (h : I ⊆ J)
    (hw : GoodWidthIn I W) :
    e.eval W ∘ᵦ (F.shrinkEval h hw).hom = (G.shrinkEval h hw).hom ∘ᵦ (e.shrink h).eval W :=
  Bundle.Hom.ext (Obj.Hom.ext (e.over.eval_shrinkEval h hw))

/-! ## Acyclicity -/

theorem Exact.change (h : F.Exact) : (F.change c).Exact :=
  LexMod.Exact.change c h.over

theorem IsAcyclic.change (h : F.IsAcyclic (c.wt W)) :
    (F.change c).IsAcyclic W :=
  LexMod.IsAcyclic.change c h.over

theorem good_change (F : BLex (widthChart E J) C) (c : WidthAffine I J)
    (hw : GoodWidthIn I W)
    (hac : ∀ U, DiagonalWidthIn I U → F.IsAcyclic (c.wt (W + U))) :
    (F.change c).Good W :=
  LexMod.good_change F.over c hw hac

theorem Good.change_diag (hw : GoodWidthIn I W) (h : F.Good (c.wt W))
    (m : ∀ U, DiagonalWidthIn I U → DiagonalWidthIn J (pullW c.A U)) :
    (F.change c).Good W :=
  LexMod.Good.change_diag c hw h.over m

open scoped ComplexOrder in
theorem GoodPD.change (h : F.GoodPD)
    (m : ∀ W, GoodWidthIn I W → W.PD I → (c.wt W).PD J) :
    (F.change c).GoodPD :=
  LexMod.GoodPD.change c h.over m

theorem Exact.shift (ht : GoodWidthIn J T) (h : F.Exact) : (F.shift ht).Exact :=
  LexMod.Exact.shift ht h.over

theorem IsAcyclic.shift (ht : GoodWidthIn J T) (h : F.IsAcyclic (W + T)) :
    (F.shift ht).IsAcyclic W :=
  LexMod.IsAcyclic.shift ht h.over

theorem Good.shift (ht : GoodWidthIn J T) (h : F.Good (W + T)) :
    (F.shift ht).Good W :=
  LexMod.Good.shift ht h.over

theorem HasGood.shift (ht : GoodWidthIn J T) (h : F.HasGood) :
    (F.shift ht).HasGood :=
  LexMod.HasGood.shift ht h.over

theorem Exact.shrink (hs : I ⊆ J) (h : F.Exact) :
    (F.shrink hs).Exact :=
  LexMod.Exact.shrink hs h.over

theorem IsAcyclic.shrink (hs : I ⊆ J) (hw : GoodWidthIn I W) (h : F.IsAcyclic W) :
    (F.shrink hs).IsAcyclic W :=
  LexMod.IsAcyclic.shrink hs hw h.over

theorem Good.shrink (hs : I ⊆ J) (hw : GoodWidthIn I W) (h : F.Good W) :
    (F.shrink hs).Good W :=
  LexMod.Good.shrink hs hw h.over

end OAI.NumberTheory.BSD.BLex
