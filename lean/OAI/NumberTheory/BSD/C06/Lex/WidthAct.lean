module

public import OAI.NumberTheory.BSD.AG.Widths.Add
public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.AG.Marks.HomBridge
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C06.Lex.Biprod

/-!
# Marker action and pencils

* `tagMarks E J U V`: marker sections with source tag U and target tag V.
  For valid difference V-U, these are `marks E (V-U)`.
* `F.act_one`, `F.act_mul`, `F.act_mul_diff`, `F.act_mul_add`,
  `F.act_mul_tag`, `F.act_encodeHom`, `F.act_project`, etc.
  Some `rawAct` analogues.
* `F.evalCongr` isomorphism for tags with same rounding.
* `F.evalZero` isomorphism at tag 0 to `F.base`.
* NoBase pencils: `F.lExact_pencil`, `F.short_pencil`,
  `Good.short_pencil`. Basic step variants. Unequal increments allowed.
  Column (s,t), row (-t,s).
-/

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG


variable {E : Geo} {J : Scope} {U V W : Width} {s t : MarkVal}

/-- Markers encoding all morphisms from tag U to tag V. -/
abbrev tagMarks (E : Geo) (J : Scope) (U V : Width) :=
  realized (tagLine E J V - tagLine E J U)

theorem hasWidth_tagLine (E : Geo) (J : Scope) (W : Width) :
    HasWidth (tagLine E J W) (roundWidth J W) :=
  .good E (good_roundWidth ..)

theorem GoodWidthIn.hasWidth_tag (h : GoodWidthIn J W) (E : Geo) :
    HasWidth (tagLine E J W) W := by
  rw [h.tagLine_eq]
  exact .good E h

theorem encodeHom_mem_tag (f : (tagLine E J U).vb ⟶ᵥ (tagLine E J V).vb) :
    encodeHom (tagLine E J U) (tagLine E J V) f ∈ tagMarks E J U V :=
  encodeHom_mem f

theorem one_mem_tagMarks (E : Geo) (J : Scope) (W : Width) :
    1 ∈ tagMarks E J W W := by
  rw [← encodeHom_id (tagLine E J W)]
  exact encodeHom_mem _

theorem mul_mem_tagMarks (ht : t ∈ tagMarks E J V W) (hs : s ∈ tagMarks E J U V) :
    t * s ∈ tagMarks E J U W := by
  rw [← encodeHom_decodeHom ht, ← encodeHom_decodeHom hs, ← encodeHom_comp]
  exact encodeHom_mem _

theorem roundWidth_sub_of_valid (h : GoodWidthIn J (V-U)) :
    roundWidth J V - roundWidth J U = V-U :=
  sub_eq_iff_eq_add'.mpr (by rw [← roundWidth_add U h, add_sub_cancel])

section

variable [EncodeAPI] [stage.GradeAPI]

theorem tagMarks_round (E : Geo) (J : Scope) (U V : Width) :
    tagMarks E J U V = marks E (roundWidth J V - roundWidth J U) :=
  realized_good_sub E (good_roundWidth ..) (good_roundWidth ..)

theorem tagMarks_diff (E : Geo) (h : GoodWidthIn J (V-U)) :
    tagMarks E J U V = marks E (V-U) := by
  rw [tagMarks_round, roundWidth_sub_of_valid h]

theorem tagMarks_eq (E : Geo) (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) :
    tagMarks E J U V = marks E (V-U) :=
  tagMarks_diff E (hv.sub hu)

theorem tagMarks_add (E : Geo) (W : Width) (h : GoodWidthIn J U) :
    tagMarks E J W (W+U) = marks E U := by
  rw [tagMarks_round, roundWidth_add _ h, add_sub_cancel_left]

theorem GoodWidthIn.mem_tagMarks (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E (V-U)) :
    s ∈ tagMarks E J U V := by
  rwa [tagMarks_eq E hu hv]

theorem GoodWidthIn.mem_tagMarks_add (h : GoodWidthIn J U) (W : Width) (hs : s ∈ marks E U) :
    s ∈ tagMarks E J W (W+U) := by
  rwa [tagMarks_add E W h]

theorem encodeHom_tag_mem (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (f : (tagLine E J U).vb ⟶ᵥ (tagLine E J V).vb) :
    encodeHom (tagLine E J U) (tagLine E J V) f ∈ marks E (V-U) := by
  rw [← tagMarks_eq E hu hv]
  exact encodeHom_mem f

end

namespace LexMod

variable {C : Stage} (F : LexMod (widthChart E J) C)

section

variable [EncodeAPI]

theorem act_encodeHom (f : (tagLine E J U).vb ⟶ᵥ (tagLine E J V).vb) :
    F.act U V (encodeHom (tagLine E J U) (tagLine E J V) f) =
      F.map (.ofTag U) (.ofTag V) f := by
  rw [act, decodeHom_encodeHom]

theorem act_project (U V : Width) (s : MarkVal) :
    F.act U V (MarkLift.project (tagMarks E J U V) s) = F.act U V s := by
  rw [tagMarks, ← encodeHom_decodeHom_project, act_encodeHom]
  rfl

@[simp] theorem act_one (W : Width) : F.act W W 1 = (F.eval W).id := by
  rw [act, decodeHom_one, map_id]

theorem act_mul_tag (ht : t ∈ tagMarks E J V W) (hs : s ∈ tagMarks E J U V) :
    F.act U W (t * s) = (F.act V W t).comp (F.act U V s) := by
  rw [act, decodeHom_mul ht hs]
  exact F.map_comp (.ofTag U) (.ofTag V) (.ofTag W) _ _

theorem rawAct_encodeHom (f : (widthLine E J U).vb ⟶ᵥ (widthLine E J V).vb) :
    F.rawAct U V (encodeHom (widthLine E J U) (widthLine E J V) f) = F.hom f := by
  rw [rawAct, decodeHom_encodeHom]

theorem rawAct_project (U V : Width) (s : MarkVal) :
    F.rawAct U V (MarkLift.project (realized (widthLine E J V - widthLine E J U)) s) =
      F.rawAct U V s := by
  rw [← encodeHom_decodeHom_project, rawAct_encodeHom]
  rfl

@[simp] theorem rawAct_one (W : Width) : F.rawAct W W 1 = (F.rawEval W).id := by
  rw [rawAct, decodeHom_one, hom_id]

theorem rawAct_mul_realized
    (ht : t ∈ realized (widthLine E J W - widthLine E J V))
    (hs : s ∈ realized (widthLine E J V - widthLine E J U)) :
    F.rawAct U W (t * s) = (F.rawAct V W t).comp (F.rawAct U V s) := by
  rw [rawAct, decodeHom_mul ht hs]
  exact F.hom_comp _ _

variable [stage.GradeAPI]

theorem act_mul_diff (hu : GoodWidthIn J (V-U)) (hv : GoodWidthIn J (W-V))
    (ht : t ∈ marks E (W-V)) (hs : s ∈ marks E (V-U)) :
    F.act U W (t * s) = (F.act V W t).comp (F.act U V s) :=
  F.act_mul_tag (by rwa [tagMarks_diff E hv]) (by rwa [tagMarks_diff E hu])

theorem act_mul_diff_apply (hu : GoodWidthIn J (V-U)) (hv : GoodWidthIn J (W-V))
    (ht : t ∈ marks E (W-V)) (hs : s ∈ marks E (V-U)) (x : F.eval U) :
    F.act U W (t * s) x = F.act V W t (F.act U V s x) := by
  rw [F.act_mul_diff hu hv ht hs]
  rfl

theorem act_mul (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (hw : GoodWidthIn J W)
    (ht : t ∈ marks E (W-V)) (hs : s ∈ marks E (V-U)) :
    F.act U W (t * s) = (F.act V W t).comp (F.act U V s) :=
  F.act_mul_diff (hv.sub hu) (hw.sub hv) ht hs

theorem act_mul_apply (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (hw : GoodWidthIn J W)
    (ht : t ∈ marks E (W-V)) (hs : s ∈ marks E (V-U)) (x : F.eval U) :
    F.act U W (t * s) x = F.act V W t (F.act U V s x) := by
  rw [F.act_mul hu hv hw ht hs]
  rfl

theorem act_mul_add (W : Width) (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (ht : t ∈ marks E V) (hs : s ∈ marks E U) :
    F.act W (W+U+V) (t * s) = (F.act (W+U) (W+U+V) t).comp (F.act W (W+U) s) :=
  F.act_mul_tag (hv.mem_tagMarks_add _ ht) (hu.mem_tagMarks_add _ hs)

theorem act_mul_add_apply (W : Width) (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (ht : t ∈ marks E V) (hs : s ∈ marks E U) (x : F.eval W) :
    F.act W (W+U+V) (t * s) x = F.act (W+U) (W+U+V) t (F.act W (W+U) s x) := by
  rw [F.act_mul_add W hu hv ht hs]
  rfl

theorem rawAct_mul (hu : RawWidth true U) (hv : RawWidth true V) (hw : RawWidth true W)
    (iu : U.In J) (iv : V.In J) (iw : W.In J)
    (ht : t ∈ marks E (W-V)) (hs : s ∈ marks E (V-U)) :
    F.rawAct U W (t * s) = (F.rawAct V W t).comp (F.rawAct U V s) :=
  F.rawAct_mul_realized
    ((HasWidth.line E hw iw).sub (.line E hv iv) |>.mem_realized ht)
    ((HasWidth.line E hv iv).sub (.line E hu iu) |>.mem_realized hs)

end

/-! ## Equal-width isomorphisms -/

section

variable [EncodeAPI]

omit [EncodeAPI] in
theorem rel_tag (h : roundWidth J U = roundWidth J V) :
    stage.Rel (tagLine E J U) (tagLine E J V) :=
  .of_eq (congrArg (widthLine E J) h)

theorem act_one_comp (U : Width) (h : roundWidth J V = roundWidth J W) (s : MarkVal) :
    (F.act V W 1).comp (F.act U V s) = F.act U W s := by
  unfold act
  rw [← F.map_comp, decodeHom_one_comp (rel_tag h)]

theorem act_comp_one (W : Width) (h : roundWidth J U = roundWidth J V) (s : MarkVal) :
    (F.act V W s).comp (F.act U V 1) = F.act U W s := by
  unfold act
  rw [← F.map_comp, decodeHom_comp_one (rel_tag h)]

end

def evalCongr (h : roundWidth J U = roundWidth J V) : F.eval U ≅ₒ F.eval V :=
  F.mapIso _ _ (rel_tag h).iso.vb

section

variable [EncodeAPI]

theorem evalCongr_hom (h : roundWidth J U = roundWidth J V) :
    (F.evalCongr h).hom = F.act U V 1 := by
  rw [evalCongr, mapIso_hom, stage.Rel.iso_vb_hom, act]

theorem evalCongr_apply (h : roundWidth J U = roundWidth J V) (x : F.eval U) :
    F.evalCongr h x = F.act U V 1 x := by
  rw [← F.evalCongr_hom h]
  rfl

theorem evalCongr_symm_hom (h : roundWidth J U = roundWidth J V) :
    (F.evalCongr h).symm.hom = F.act V U 1 := by
  rw [evalCongr, mapIso_symm_hom, stage.Rel.iso_vb_inv, act]

omit [EncodeAPI] in
private theorem iso_ext {A B : C.Obj} {e e' : A ≅ₒ B} (h : e.hom = e'.hom) : e = e' :=
  Obj.Iso.ext fun x => DFunLike.congr_fun h x

@[simp] theorem evalCongr_symm (h : roundWidth J U = roundWidth J V) :
    (F.evalCongr h).symm = F.evalCongr h.symm :=
  iso_ext ((F.evalCongr_symm_hom h).trans (F.evalCongr_hom h.symm).symm)

@[simp] theorem evalCongr_refl (W : Width) :
    F.evalCongr (U := W) rfl = .refl _ :=
  iso_ext ((F.evalCongr_hom rfl).trans (F.act_one W))

@[simp] theorem evalCongr_trans (h : roundWidth J U = roundWidth J V)
    (g : roundWidth J V = roundWidth J W) :
    (F.evalCongr h).trans (F.evalCongr g) = F.evalCongr (h.trans g) := by
  apply iso_ext
  change (F.evalCongr g).hom.comp (F.evalCongr h).hom = _
  rw [evalCongr_hom, evalCongr_hom, evalCongr_hom,
    F.act_one_comp _ g]

@[simp] theorem evalCongr_act (U : Width) (h : roundWidth J V = roundWidth J W)
    (s : MarkVal) (x : F.eval U) :
    F.evalCongr h (F.act U V s x) = F.act U W s x := by
  rw [evalCongr_apply, ← Obj.Hom.comp_apply, F.act_one_comp _ h]

@[simp] theorem act_evalCongr (W : Width) (h : roundWidth J U = roundWidth J V)
    (s : MarkVal) (x : F.eval U) :
    F.act V W s (F.evalCongr h x) = F.act U W s x := by
  rw [evalCongr_apply, ← Obj.Hom.comp_apply, F.act_comp_one _ h]

end

theorem Hom.eval_evalCongr {F G : LexMod (widthChart E J) C}
    (t : F.Hom G) (h : roundWidth J U = roundWidth J V) (x : F.eval U) :
    t.eval V (F.evalCongr h x) = G.evalCongr h (t.eval U x) :=
  t.naturality_apply _ _ _ _

section

variable [stage.GradeAPI]

theorem rel_tag_zero (E : Geo) (J : Scope) : stage.Rel (tagLine E J 0) 0 :=
  (GoodWidthIn.zero.hasWidth_tag E).related .zero

/-- Isomorphism between the zero width evaluation and the base object. -/
def evalZero : F.eval 0 ≅ₒ F.base :=
  F.mapIso _ _ (rel_tag_zero E J).iso.vb

theorem evalZero_hom [EncodeAPI] : F.evalZero.hom =
    F.map (.ofTag 0) (.ofVB (Line.vb 0)) (decodeHom (tagLine E J 0) 0 1) := by
  rw [evalZero, mapIso_hom, stage.Rel.iso_vb_hom]

theorem evalZero_symm_hom [EncodeAPI] : F.evalZero.symm.hom =
    F.map (.ofVB (Line.vb 0)) (.ofTag 0) (decodeHom 0 (tagLine E J 0) 1) := by
  rw [evalZero, mapIso_symm_hom, stage.Rel.iso_vb_inv]

theorem isAcyclic_zero_iff : F.IsAcyclic 0 ↔ F.Acyclic (Line.vb 0) :=
  F.acyclic_iff (rel_tag_zero ..).iso.vb

variable {F} {G : LexMod (widthChart E J) C}

theorem Hom.base_evalZero (t : F.Hom G) (x : F.eval 0) :
    t.base (F.evalZero x) = G.evalZero (t.eval 0 x) :=
  t.naturality_apply _ _ _ _

theorem Hom.eval_evalZero_symm (t : F.Hom G) (x : F.base) :
    t.eval 0 (F.evalZero.symm x) = G.evalZero.symm (t.base x) := by
  apply G.evalZero.injective
  rw [← Hom.base_evalZero, Obj.Iso.apply_symm_apply, Obj.Iso.apply_symm_apply]

theorem Iso.base_evalZero (e : F.Iso G) (x : F.eval 0) :
    e.base (F.evalZero x) = G.evalZero (e.eval 0 x) :=
  e.hom.base_evalZero x

end

/-! ## Basepoint-free pencils -/

/-- Exact basic step. -/
abbrev StepShort (W : Width) (i : Axis) : Prop :=
  ((F.act W (W + 2 • i.sq) (markZ E i ^ 2)).prod
    (F.act W (W + 2 • i.sq) (markX E i))).Short
    ((F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (-markX E i)).desc
      (F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (markZ E i ^ 2)))

variable [EncodeAPI]

theorem lExact_tag {X : Width} (hs : s ∈ tagMarks E J W U)
    (ht : t ∈ tagMarks E J W V) (hu : t ∈ tagMarks E J U X)
    (hv : s ∈ tagMarks E J V X) (hn : NoBase s t) :
    ((F.act W U s).prod (F.act W V t)).LExact ((F.act U X (-t)).desc (F.act V X s)) :=
  F.map_prod_ses (.ofTag W) (.ofTag U) (.ofTag V) (.ofTag X)
    (ses_decodeHom hs ht hu hv hn)

theorem short_tag {X : Width} (hac : F.IsAcyclic W) (hs : s ∈ tagMarks E J W U)
    (ht : t ∈ tagMarks E J W V) (hu : t ∈ tagMarks E J U X)
    (hv : s ∈ tagMarks E J V X) (hn : NoBase s t) :
    ((F.act W U s).prod (F.act W V t)).Short ((F.act U X (-t)).desc (F.act V X s)) :=
  Acyclic.map_prod_ses (F := F) (.ofTag W) (.ofTag U) (.ofTag V) (.ofTag X)
    (ses_decodeHom hs ht hu hv hn) hac

variable [stage.GradeAPI]

theorem lExact_pencil (W : Width)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    ((F.act W (W+U) s).prod (F.act W (W+V) t)).LExact
      ((F.act (W+U) (W+U+V) (-t)).desc (F.act (W+V) (W+U+V) s)) :=
  F.lExact_tag
    (hu.mem_tagMarks_add _ hs) (hv.mem_tagMarks_add _ ht)
    (hv.mem_tagMarks_add _ ht)
    (by rw [add_right_comm W U]; exact hu.mem_tagMarks_add _ hs) hn

theorem short_pencil (hac : F.IsAcyclic W)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    ((F.act W (W+U) s).prod (F.act W (W+V) t)).Short
      ((F.act (W+U) (W+U+V) (-t)).desc (F.act (W+V) (W+U+V) s)) :=
  F.short_tag hac
    (hu.mem_tagMarks_add _ hs) (hv.mem_tagMarks_add _ ht)
    (hv.mem_tagMarks_add _ ht)
    (by rw [add_right_comm W U]; exact hu.mem_tagMarks_add _ hs) hn

theorem Good.short_pencil {F} (h : @Good E J C F W)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E U) (ht : t ∈ marks E V) (hn : NoBase s t) :
    ((F.act W (W+U) s).prod (F.act W (W+V) t)).Short
      ((F.act (W+U) (W+U+V) (-t)).desc (F.act (W+V) (W+U+V) s)) :=
  F.short_pencil h.isAcyclic hu hv hs ht hn

variable [MarkAPI] {i : Axis}

theorem lExact_step (W : Width) (hi : i ∈ J) :
    ((F.act W (W + 2 • i.sq) (markZ E i ^ 2)).prod
      (F.act W (W + 2 • i.sq) (markX E i))).LExact
      ((F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (-markX E i)).desc
        (F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (markZ E i ^ 2))) :=
  F.lExact_pencil W (.step hi) (.step hi) (pow_mem_sections (markZ_mem ..) _)
    (markX_mem ..) ((markZX_noBase E i).pow_left _)

theorem short_step (hac : F.IsAcyclic W) (hi : i ∈ J) :
    ((F.act W (W + 2 • i.sq) (markZ E i ^ 2)).prod
      (F.act W (W + 2 • i.sq) (markX E i))).Short
      ((F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (-markX E i)).desc
        (F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (markZ E i ^ 2))) :=
  F.short_pencil hac (.step hi) (.step hi) (pow_mem_sections (markZ_mem ..) _)
    (markX_mem ..) ((markZX_noBase E i).pow_left _)

theorem Good.short_step {F} (h : @Good E J C F W) (hi : i ∈ J) :
    ((F.act W (W + 2 • i.sq) (markZ E i ^ 2)).prod
      (F.act W (W + 2 • i.sq) (markX E i))).Short
      ((F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (-markX E i)).desc
        (F.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (markZ E i ^ 2))) :=
  F.short_step h.isAcyclic hi

end LexMod
end OAI.NumberTheory.BSD
