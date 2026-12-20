module
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.Cat.ExactIso

/-!
# Grid realization and step criterion

* `tagStep`, `encodeHom_tagStepS`, `encodeHom_tagStepT` bridge the
  setup pencils to markers.
* `F.isAcyclic_of_grid`, `F.good_iff_step`, etc.
* `LexMod.GridData`, `.Laws` (on D), `.Realization` (on D),
  `.StepLex`, `.StepShort`; `.realize` (when D a grid).
-/

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG
open scoped ComplexOrder

variable {E : Geo} {J : Scope}

section

theorem encodeHom_act {t : Bool} (L : Line (stage E Kalg t J))
    {M : Line (stage E Kalg t J)} {s : Val (stage E Kalg t J)} (hs : M.Section s) :
    encodeHom L (L+M)
      ((VB.isoLineTwist L M).hom.comp (hs.act L.vb)) = encode M s := by
  rw [encodeHom_apply, add_sub_cancel_left]
  change encode M ((hs.act L.vb).mat () ()) = _
  rw [Line.Section.act_mat, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

theorem encodeHom_act_rel [EncodeAPI] {t : Bool} {L M N : Line (stage E Kalg t J)}
    {s : Val (stage E Kalg t J)} (hs : M.Section s) (h : stage.Rel (L+M) N) :
    encodeHom L N
      (((VB.isoLineTwist L M).trans h.iso.vb).hom.comp (hs.act L.vb)) = encode M s := by
  change encodeHom L N (h.iso.vb.hom.comp
    ((VB.isoLineTwist L M).hom.comp (hs.act L.vb))) = _
  rw [encodeHom_comp, encodeHom_act, stage.Rel.iso_vb_hom,
    encodeHom_decodeHom_one h, one_mul]

def tagStep [stage.GradeAPI] (E : Geo) (W : Width) (i : ↥J) :
    (tagLine E J W).vb.twist ((widthSetup E J).d i) ≃ᵥ
      (tagLine E J (W + 2 • i.val.sq)).vb :=
  (VB.isoLineTwist _ _).trans (rel_tag_step E W i).iso.vb

variable [EncodeAPI] [Curve.CoordAPI] [Curve.ThetaAPI]

theorem encode_widthSetup_s (E : Geo) (i : ↥J) :
    encode ((widthSetup E J).d i) ((widthSetup E J).pen i).s = markZ E i ^ 2 := by
  rw [widthSetup, stage.setup_pen_s, stage.setup_d, encode_pow, encode_markZ E true i.property]

theorem encode_widthSetup_t (E : Geo) (i : ↥J) :
    encode ((widthSetup E J).d i) ((widthSetup E J).pen i).t = markX E i := by
  rw [widthSetup, stage.setup_pen_t, stage.setup_d, encode_markX E true i.property]

variable [stage.GradeAPI]

theorem encodeHom_tagStepS (E : Geo) (W : Width) (i : ↥J) :
    encodeHom (tagLine E J W) (tagLine E J (W + 2 • i.val.sq))
      (((widthSetup E J).pen i).stepS (tagStep E W i)) = markZ E i ^ 2 := by
  rw [Line.Pencil.stepS, tagStep, encodeHom_act_rel, encode_widthSetup_s]

theorem encodeHom_tagStepT (E : Geo) (W : Width) (i : ↥J) :
    encodeHom (tagLine E J W) (tagLine E J (W + 2 • i.val.sq))
      (((widthSetup E J).pen i).stepT (tagStep E W i)) = markX E i := by
  rw [Line.Pencil.stepT, tagStep, encodeHom_act_rel, encode_widthSetup_t]

end

variable {C : Stage} {D : Set Width} {U V W : Width} {s t : MarkVal} {i : Axis}

abbrev IsGrid.next (h : IsGrid J D) (W : D) (i : ↥J) : D :=
  ⟨W.val + 2 • i.val.sq, h.step W.property i.property⟩

namespace LexMod

variable (F : LexMod (widthChart E J) C)

section

variable [EncodeAPI] [stage.GradeAPI] [Curve.CoordAPI] [Curve.ThetaAPI]

theorem map_tagStepS (W : Width) (i : ↥J) :
    F.map (.ofTag W) (.ofTag (W + 2 • i.val.sq))
      (((widthSetup E J).pen i).stepS (tagStep E W i)) =
        F.act W (W + 2 • i.val.sq) (markZ E i ^ 2) := by
  rw [← encodeHom_tagStepS E W, act_encodeHom]

theorem map_tagStepT (W : Width) (i : ↥J) :
    F.map (.ofTag W) (.ofTag (W + 2 • i.val.sq))
      (((widthSetup E J).pen i).stepT (tagStep E W i)) =
        F.act W (W + 2 • i.val.sq) (markX E i) := by
  rw [← encodeHom_tagStepT E W, act_encodeHom]

theorem restrict_pencilCol (hd : IsGrid J D) (W : D) (i : ↥J) :
    (F.restrict (tagProbes E J D)).pencilCol ((widthSetup E J).pen i)
        W (hd.next W i) (tagStep E W i) =
      (F.act W (W + 2 • i.val.sq) (markZ E i ^ 2)).prod
        (F.act W (W + 2 • i.val.sq) (markX E i)) := by
  rw [← map_tagStepS, ← map_tagStepT]
  rfl

theorem restrict_pencilRow (hd : IsGrid J D) (W : D) (i : ↥J) :
    (F.restrict (tagProbes E J D)).pencilRow ((widthSetup E J).pen i)
        W (hd.next W i) (tagStep E W i) =
      (F.act W (W + 2 • i.val.sq) (-markX E i)).desc
        (F.act W (W + 2 • i.val.sq) (markZ E i ^ 2)) := by
  rw [act_neg, ← map_tagStepS, ← map_tagStepT]
  rfl

theorem pencilFull_iff_step (hd : IsGrid J D) :
    (F.restrict (tagProbes E J D)).PencilFull (widthSetup E J) ↔
      ∀ W ∈ D, ∀ i ∈ J, F.StepShort W i := by
  suffices ((F.restrict _).PencilFull _ ↔ ∀ W : D, ∀ i : ↥J, F.StepShort W i) by
    simpa only [Subtype.forall] using this
  constructor
  · intro h W i
    let V := hd.next W i
    have hs := h.short i W V (hd.next V i) (tagStep E W i) (tagStep E V i)
    rw [F.restrict_pencilCol hd, F.restrict_pencilRow hd] at hs
    exact hs
  · intro h W i
    refine ⟨hd.next W i, hd.next (hd.next W i) i, tagStep E W i, tagStep E (hd.next W i) i, ?_⟩
    rw [restrict_pencilCol, restrict_pencilRow]
    exact h W i

variable [stage.SetupAPI] [LexSiteAPI]

theorem isAcyclic_iff_step (hd : IsGrid J D) :
    (∀ W ∈ D, F.IsAcyclic W) ↔ ∀ W ∈ D, ∀ i ∈ J, F.StepShort W i := by
  rw [← F.pencilFull_iff_step hd,
    F.pencilFull_iff _ (hd.site_tagLine E) (fun _ => .refl _),
    Subtype.forall]

theorem isAcyclic_of_grid (hd : IsGrid J D)
    (h : ∀ W ∈ D, ∀ i ∈ J, F.StepShort W i) (hw : W ∈ D) :
    F.IsAcyclic W :=
  (F.isAcyclic_iff_step hd).mpr h W hw

theorem exact_of_grid_short (hd : IsGrid J D)
    (back : ∀ W ∈ D, ∀ i ∈ J, W - 2 • i.sq ∈ D)
    (h : ∀ W ∈ D, ∀ i ∈ J, F.StepShort W i) :
    F.Exact :=
  F.exact_of_grid hd back ((F.isAcyclic_iff_step hd).mpr h)

theorem exact_iff_step :
    F.Exact ↔ ∀ W, GoodWidthIn J W → ∀ i ∈ J, F.StepShort W i :=
  Iff.trans ⟨fun h _ _ => h _, F.exact_of_width⟩ (F.isAcyclic_iff_step (.all J))

theorem exact_of_step
    (h : ∀ W, GoodWidthIn J W → ∀ i ∈ J, F.StepShort W i) :
    F.Exact :=
  F.exact_iff_step.mpr h

theorem good_iff_step (hw : GoodWidthIn J W) :
    F.Good W ↔
      ∀ D, DiagonalWidthIn J D → ∀ i ∈ J, F.StepShort (W+D) i := by
  have aux (P : Width → Prop) :
      (∀ V ∈ {V | DiagonalWidthIn J (V-W)}, P V) ↔
      ∀ D, DiagonalWidthIn J D → P (W+D) :=
    ⟨fun h _ hd => h _ (by simpa), fun h V hv => by simpa using h (V-W) hv⟩
  have h := F.isAcyclic_iff_step (.diagonal_add hw)
  rw [aux, aux] at h
  exact Iff.trans ⟨fun g _ => g.acyclic_add, fun ha => ⟨hw, ha _⟩⟩ h

theorem good_of_step (hw : GoodWidthIn J W)
    (h : ∀ D, DiagonalWidthIn J D → ∀ i ∈ J, F.StepShort (W+D) i) :
    F.Good W :=
  (F.good_iff_step hw).mpr h

variable [stage.PDDAPI]

theorem goodPD_iff_step :
    F.GoodPD ↔
      ∀ W, DiagonalWidthIn J W → W.PD J → ∀ i ∈ J, F.StepShort W i := by
  refine Iff.trans
    ⟨fun g _ hw hp => (g _ hw.valid hp).isAcyclic, F.goodPD_of_diagonal⟩ ?_
  simpa only [Set.mem_ofPred_eq, and_imp] using F.isAcyclic_iff_step (.pd_diagonal J)

theorem goodPD_of_step
    (h : ∀ W, DiagonalWidthIn J W → W.PD J → ∀ i ∈ J, F.StepShort W i) :
    F.GoodPD :=
  F.goodPD_iff_step.mpr h

end

/-! ## Grid data -/

structure GridData (C : Stage) where
  obj : Width → C.Obj
  act (U V : Width) : MarkVal → (obj U ⟶ₒ obj V)

abbrev gridData : GridData C where
  obj := F.eval
  act := F.act

namespace GridData

variable (T : GridData C)

/-- Laws on a set of widths. -/
structure Laws (E : Geo) (D : Set Width) : Prop where
  act_add : ∀ {U V s t}, U ∈ D → V ∈ D → s ∈ marks E (V-U) → t ∈ marks E (V-U) →
    T.act U V (s+t) = T.act U V s + T.act U V t
  act_one : ∀ {U}, U ∈ D → T.act U U 1 = (T.obj U).id
  act_mul : ∀ {U V W t s}, U ∈ D → V ∈ D → W ∈ D →
    t ∈ marks E (W-V) → s ∈ marks E (V-U) →
    T.act U W (t*s) = (T.act V W t).comp (T.act U V s)

abbrev stepCol (E : Geo) (W : Width) (i : Axis) :
    T.obj W ⟶ₒ T.obj (W + 2 • i.sq) ×ₒ T.obj (W + 2 • i.sq) :=
  (T.act W (W + 2 • i.sq) (markZ E i ^ 2)).prod
    (T.act W (W + 2 • i.sq) (markX E i))

/-- Second arrow for step from W. -/
abbrev stepRow (E : Geo) (W : Width) (i : Axis) :
    T.obj (W + 2 • i.sq) ×ₒ T.obj (W + 2 • i.sq) ⟶ₒ T.obj (W + 2 • i.sq + 2 • i.sq) :=
  (T.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (-markX E i)).desc
    (T.act (W + 2 • i.sq) (W + 2 • i.sq + 2 • i.sq) (markZ E i ^ 2))

abbrev StepLex (E : Geo) (W : Width) (i : Axis) : Prop :=
  (T.stepCol E W i).LExact (T.stepRow E W i)

abbrev StepShort (E : Geo) (W : Width) (i : Axis) : Prop :=
  (T.stepCol E W i).Short (T.stepRow E W i)

/-- Realization by a LexMod. -/
structure Realization (D : Set Width) (F : LexMod (widthChart E J) C) where
  eval (W : Width) : W ∈ D → (F.eval W ≅ₒ T.obj W)
  naturality : ∀ {U V s} (hu : U ∈ D) (hv : V ∈ D), s ∈ marks E (V-U) →
    (eval V hv).hom.comp (F.act U V s) = (T.act U V s).comp (eval U hu).hom

section

variable [EncodeAPI] [stage.GradeAPI]
variable (hd : IsGrid J D) (hl : T.Laws E D)

def secData : SecData (fun W : D => (tagLine E J W).vb) C where
  obj W := T.obj W
  map U V f := T.act U V (encodeHom (tagLine E J U) (tagLine E J V) f)
  map_id U := by rw [encodeHom_id, hl.act_one U.property]
  map_comp U V W g f := by
    rw [encodeHom_comp]
    exact hl.act_mul U.property V.property W.property
      (encodeHom_tag_mem (hd.valid V.property) (hd.valid W.property) g)
      (encodeHom_tag_mem (hd.valid U.property) (hd.valid V.property) f)
  map_add U V f g := by
    rw [_root_.map_add]
    exact hl.act_add U.property V.property
      (encodeHom_tag_mem (hd.valid U.property) (hd.valid V.property) f)
      (encodeHom_tag_mem (hd.valid U.property) (hd.valid V.property) g)

theorem secData_map (U V : D) (f : (tagLine E J U).vb ⟶ᵥ (tagLine E J V).vb) :
    (T.secData hd hl).map U V f =
      T.act U V (encodeHom (tagLine E J U) (tagLine E J V) f) :=
  rfl

def ofIso (e : (F.restrict (tagProbes E J D)).Iso (T.secData hd hl)) :
    T.Realization D F where
  eval _ hw := e.app ⟨_,hw⟩
  naturality {U V s} hu hv hs := by
    have hm := (hd.valid hu).mem_tagMarks (hd.valid hv) hs
    have he := e.naturality ⟨U,hu⟩ ⟨V,hv⟩
      (decodeHom (tagLine E J U) (tagLine E J V) s)
    rw [secData_map, encodeHom_decodeHom hm] at he
    exact he

variable [Curve.CoordAPI] [Curve.ThetaAPI]

theorem secData_pencilCol (W : D) (i : ↥J) :
    (T.secData hd hl).pencilCol ((widthSetup E J).pen i)
      W (hd.next W i) (tagStep E W i) = T.stepCol E W i := by
  rw [SecData.pencilCol, secData_map, secData_map,
    encodeHom_tagStepS, encodeHom_tagStepT]
  rfl

theorem secData_pencilRow (W : D) (i : ↥J) :
    (T.secData hd hl).pencilRow ((widthSetup E J).pen i)
      (hd.next W i) (hd.next (hd.next W i) i) (tagStep E (hd.next W i) i) =
        T.stepRow E W i := by
  rw [SecData.pencilRow, ← SecData.map_neg, secData_map, secData_map,
    _root_.map_neg, encodeHom_tagStepS, encodeHom_tagStepT]
  rfl

theorem secData_pencilLex (he : ∀ W ∈ D, ∀ i ∈ J, T.StepLex E W i) :
    (T.secData hd hl).PencilLex (widthSetup E J) := by
  intro W i
  refine ⟨hd.next W i, hd.next (hd.next W i) i, tagStep E W i, tagStep E (hd.next W i) i, ?_⟩
  rw [secData_pencilCol, secData_pencilRow]
  exact he W W.property i i.property

variable [LexSiteAPI] [stage.SetupAPI]

include hd hl in
theorem realize (he : ∀ W ∈ D, ∀ i ∈ J, T.StepLex E W i) :
    ∃ F : LexMod (widthChart E J) C, Nonempty (T.Realization D F) := by
  obtain ⟨F,⟨e⟩⟩ := exists_of_pencilLex (tagProbes E J D)
    (hd.site_tagLine E) (fun _ => .refl _) (T.secData_pencilLex hd hl he)
  exact ⟨F, ⟨T.ofIso F hd hl e⟩⟩

end

variable {F T}

theorem Laws.mono {D' : Set Width} (h : T.Laws E D) (hs : D' ⊆ D) :
    T.Laws E D' where
  act_add hu hv := h.act_add (hs hu) (hs hv)
  act_one hu := h.act_one (hs hu)
  act_mul hu hv hw := h.act_mul (hs hu) (hs hv) (hs hw)

theorem Laws.act_zero (h : T.Laws E D) (hu : U ∈ D) (hv : V ∈ D) :
    T.act U V 0 = 0 := by
  simpa using h.act_add hu hv ((marks E _).zero_mem) ((marks E _).zero_mem)

theorem Laws.act_neg (h : T.Laws E D) (hu : U ∈ D) (hv : V ∈ D) (hs : s ∈ marks E (V-U)) :
    T.act U V (-s) = - T.act U V s :=
  eq_neg_of_add_eq_zero_left (by
    rw [← h.act_add hu hv ((marks E _).neg_mem hs) hs, neg_add_cancel, h.act_zero hu hv])

theorem StepShort.lex (h : T.StepShort E W i) : T.StepLex E W i :=
  ⟨h.1, h.2.1⟩

namespace Realization

variable (r : T.Realization D F)

def restrict {D' : Set Width} (h : D' ⊆ D) : T.Realization D' F where
  eval _ hw := r.eval _ (h hw)
  naturality hu hv := r.naturality (h hu) (h hv)

theorem eval_act (hu : U ∈ D) (hv : V ∈ D) (hs : s ∈ marks E (V-U)) (x : F.eval U) :
    r.eval V hv (F.act U V s x) = T.act U V s (r.eval U hu x) :=
  DFunLike.congr_fun (r.naturality hu hv hs) x

theorem symm_act (hu : U ∈ D) (hv : V ∈ D) (hs : s ∈ marks E (V-U)) (x : T.obj U) :
    (r.eval V hv).symm (T.act U V s x) = F.act U V s ((r.eval U hu).symm x) := by
  apply (r.eval V hv).injective
  rw [Obj.Iso.apply_symm_apply, r.eval_act hu hv hs, Obj.Iso.apply_symm_apply]

theorem naturality_symm (hu : U ∈ D) (hv : V ∈ D) (hs : s ∈ marks E (V-U)) :
    (r.eval V hv).symm.hom.comp (T.act U V s) = (F.act U V s).comp (r.eval U hu).symm.hom :=
  Obj.Hom.ext (r.symm_act hu hv hs)

section

variable [MarkAPI]

private theorem zmem (E : Geo) (W : Width) (i : Axis) :
    markZ E i ^ 2 ∈ marks E (W + 2 • i.sq - W) := by
  rw [add_sub_cancel_left]
  exact pow_mem_sections (markZ_mem ..) _

private theorem xmem (E : Geo) (W : Width) (i : Axis) :
    markX E i ∈ marks E (W + 2 • i.sq - W) := by
  rw [add_sub_cancel_left]
  exact markX_mem ..

variable (hd : IsGrid J D) (hw : W ∈ D) (hi : i ∈ J)

theorem naturality_stepCol :
    let e := r.eval _ (hd.step hw hi)
    (e.prod e).hom.comp (F.gridData.stepCol E W i) =
      (T.stepCol E W i).comp (r.eval W hw).hom :=
  Obj.Hom.ext fun _ =>
    Prod.ext (r.eval_act hw (hd.step hw hi) (zmem ..) _) (r.eval_act hw (hd.step hw hi) (xmem ..) _)

theorem naturality_stepRow :
    let e := r.eval _ (hd.step hw hi)
    (r.eval _ (hd.step (hd.step hw hi) hi)).hom.comp (F.gridData.stepRow E W i) =
      (T.stepRow E W i).comp (e.prod e).hom := by
  intro e
  apply Obj.Hom.ext; intro x
  let V := W + 2 • i.sq
  have hv : V ∈ D := hd.step hw hi
  have hx := hd.step hv hi
  change r.eval _ hx
    (F.act V _ (-markX E i) x.1 + F.act V _ (markZ E i ^ 2) x.2) = _
  rw [_root_.map_add, r.eval_act hv hx ((marks E _).neg_mem (xmem ..)), r.eval_act hv hx (zmem ..)]
  rfl

include r hd hw hi

theorem stepShort_iff : T.StepShort E W i ↔ F.StepShort W i :=
  (Obj.Hom.short_iff_of_iso _ _ _
    (r.naturality_stepCol hd hw hi) (r.naturality_stepRow hd hw hi)).symm

theorem stepRow_surjective_iff :
    Function.Surjective (T.stepRow E W i) ↔
      Function.Surjective (F.gridData.stepRow E W i) :=
  (Obj.Hom.surjective_iff_of_iso _ _ (r.naturality_stepRow hd hw hi)).symm

theorem stepLex [EncodeAPI] [stage.GradeAPI] : T.StepLex E W i :=
  (F.lExact_step W hi).transport _ _ _
    (r.naturality_stepCol hd hw hi) (r.naturality_stepRow hd hw hi)

end

variable [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI]
variable (hd : IsGrid J D)

section
variable [LexSiteAPI] [Curve.ThetaAPI] [Curve.CoordAPI] [MarkAPI]

include r hd

theorem isAcyclic_iff :
    (∀ W ∈ D, F.IsAcyclic W) ↔ ∀ W ∈ D, ∀ i ∈ J, T.StepShort E W i := by
  rw [F.isAcyclic_iff_step hd]
  exact forall₂_congr fun _ hw => forall₂_congr fun _ hi => (r.stepShort_iff hd hw hi).symm

theorem isAcyclic (he : ∀ W ∈ D, ∀ i ∈ J, T.StepShort E W i) (hw : W ∈ D) :
    F.IsAcyclic W :=
  (r.isAcyclic_iff hd).mpr he W hw

end

variable [LexCogenAPI] {G : LexMod (widthChart E J) C}
variable (s : T.Realization D G)

def iso : F.Iso G :=
  Iso.ofGrid hd (fun W hw => (r.eval W hw).trans (s.eval W hw).symm)
    fun _ hu _ hv _ hm => Obj.Hom.ext fun _ =>
      (congrArg (s.eval _ hv).symm (r.eval_act hu hv hm _)).trans (s.symm_act hu hv hm _)

theorem iso_eval (hw : W ∈ D) :
    (r.iso hd s).eval W = (r.eval W hw).trans (s.eval W hw).symm :=
  Iso.ofGrid_eval _ _ _ hw

end Realization
end GridData

theorem gridData_laws [EncodeAPI] [stage.GradeAPI] (hd : IsGrid J D) :
    F.gridData.Laws E D where
  act_add _ _ _ _ := F.act_add ..
  act_one _ := F.act_one ..
  act_mul hu hv hw := F.act_mul (hd.valid hu) (hd.valid hv) (hd.valid hw)

def gridDataRealization (D : Set Width) : F.gridData.Realization D F where
  eval _ _ := .refl _
  naturality _ _ _ := rfl

end LexMod
end OAI.NumberTheory.BSD
