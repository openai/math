module

public import OAI.NumberTheory.BSD.C06.Lex.WidthAct
public import OAI.NumberTheory.BSD.C06.Lex.WidthAffine
public import OAI.NumberTheory.BSD.C06.Lex.Pre
public import OAI.NumberTheory.BSD.AG.VB.Twist
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.Stage.SubCoord

/-!
# Width change

Affine width changes as chart precompositions. Strict action on tags.
Requires `[stage.GradeAPI]`.

* `WidthAffine.sub`, `.line` for the geometry, `.bare`, `.pre` for
  naive and retagged precompositions.
* `F.change c`, `F.subst`, `F.shift`, `F.shrink`. Also transformations.
* `F.change_act`, `F.change_act_tag`, `F.shift_act` (even off-domain),
  `F.shrink_act` (even off-domain), `F.shrinkEval`.
* Acyclicity and exactness preservation (more in other files).
-/

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG

variable {E : Geo} {I J : Scope} {A T U V W : Width}

namespace WidthAffine
variable (c : WidthAffine I J)

/-- Morphism substituting J points for I points. -/
abbrev sub (E : Geo) : AG.Hom (stage E Kalg true J) (stage E Kalg true I) :=
  stage.sub E Kalg.I true J true I c.A

abbrev line (E : Geo) := widthLine E J c.T

abbrev bare (E : Geo) : LexChart.Pre (widthChart E I) (widthChart E J) :=
  (LexChart.Pre.twist _ (c.line E)).comp (.pull _ _ (c.sub E))

@[implicit_reducible] def preObj (E : Geo) :
    (widthChart E I).Obj → (widthChart E J).Obj
  | .ofVB M => .ofVB ((M.pull (c.sub E)).twist (c.line E))
  | .ofTag W => .ofTag (c.wt W)

abbrev bareLine (E : Geo) (W : Width) :=
  (tagLine E I W).pull (c.sub E) + c.line E

def bareLineIso (E : Geo) (W : Width) :
    ((c.bare E).obj (.ofTag W)).vb ≃ᵥ (c.bareLine E W).vb :=
  VB.isoLineTwist ((tagLine E I W).pull (c.sub E)) (c.line E)

variable [stage.GradeAPI]

theorem hasWidth_bareLine (E : Geo) (W : Width) :
    HasWidth (c.bareLine E W) (roundWidth J (c.wt W)) := by
  rw [c.round]
  exact ((hasWidth_tagLine E I W).pull c.subst.toAGSubst c.shape.2
    (good_roundWidth _ _).1.pullOK).add (.good E c.valid)

theorem rel_tag (E : Geo) (W : Width) :
    stage.Rel (c.bareLine E W) (tagLine E J (c.wt W)) :=
  (c.hasWidth_bareLine E W).related (hasWidth_tagLine ..)

def preObjIso (E : Geo) :
    ∀ X, ((c.bare E).obj X).vb ≃ᵥ (c.preObj E X).vb
  | .ofVB _ => .refl _
  | .ofTag W => (c.bareLineIso E W).trans (c.rel_tag E W).iso.vb

/-- Affine substitution as chart precomposition. -/
@[implicit_reducible] def pre (E : Geo) : LexChart.Pre (widthChart E I) (widthChart E J) :=
  (c.bare E).modify (c.preObj E) (c.preObjIso E)

theorem pre_obj_tag (E : Geo) (W : Width) :
    (c.pre E).obj (.ofTag W) = .ofTag (c.wt W) := rfl

theorem pre_obj_vb (E : Geo) (M : VB (stage E Kalg true I)) :
    (c.pre E).obj (.ofVB M) = .ofVB ((M.pull (c.sub E)).twist (c.line E)) := rfl

theorem pre_map_vb {M N : VB (stage E Kalg true I)} (f : M ⟶ᵥ N) :
    (c.pre E).map (.ofVB M) (.ofVB N) f = (f.pull (c.sub E)).twist (c.line E) := rfl

def preIso (E : Geo) : (c.bare E).Iso (c.pre E) :=
  (c.bare E).modifyIso _ _

theorem preIso_app (E : Geo) (X : (widthChart E I).Obj) :
    (c.preIso E).app X = c.preObjIso E X := rfl

theorem preIso_app_vb (E : Geo) (M : VB (stage E Kalg true I)) :
    (c.preIso E).app (.ofVB M) = .refl _ := rfl

theorem preIso_app_tag (E : Geo) (W : Width) :
    (c.preIso E).app (.ofTag W) =
      (c.bareLineIso E W).trans (c.rel_tag E W).iso.vb := rfl

theorem isLinear_pre (E : Geo) : (c.pre E).IsLinear Kalg :=
  have h : (c.bare E).IsLinear Kalg := by
    apply LexChart.Pre.IsLinear.comp
    · exact LexChart.Pre.isLinear_twist _
    · exact LexChart.Pre.isLinear_pull stage.sub_isOver
  h.modify _ _

omit [stage.GradeAPI] in
private theorem encodeHom_twist {L M : Line (stage E Kalg true J)}
    (f : L.vb ⟶ᵥ M.vb) (N : Line (stage E Kalg true J)) :
    encodeHom (L+N) (M+N)
      ((VB.isoLineTwist M N).hom.comp ((f.twist N).comp (VB.isoLineTwist L N).inv)) =
      encodeHom L M f := by
  rw [encodeHom_apply, encodeHom_apply, add_sub_add_right_eq_sub]
  rfl

variable [EncodeAPI]

theorem preIso_hom_tag (E : Geo) (W : Width) :
    ((c.preIso E).app (.ofTag W)).hom =
      (decodeHom (c.bareLine E W) (tagLine E J (c.wt W)) 1).comp
        (c.bareLineIso E W).hom := by
  rw [← (c.rel_tag E W).iso_vb_hom]
  rfl

theorem preIso_inv_tag (E : Geo) (W : Width) :
    ((c.preIso E).app (.ofTag W)).inv =
      (c.bareLineIso E W).inv.comp
        (decodeHom (tagLine E J (c.wt W)) (c.bareLine E W) 1) := by
  rw [← (c.rel_tag E W).iso_vb_inv]
  rfl

omit [stage.GradeAPI] in
theorem encodePull_sub (E : Geo) : EncodePull (c.sub E) c.A :=
  .sub E I c.subst.toAGSubst c.shape.2

omit [stage.GradeAPI] in
theorem encodeHom_bare (f : (tagLine E I U).vb ⟶ᵥ (tagLine E I V).vb) :
    encodeHom (c.bareLine E U) (c.bareLine E V)
      ((c.bareLineIso E V).hom.comp
        (((c.bare E).map (.ofTag U) (.ofTag V) f).comp (c.bareLineIso E U).inv)) =
      pullM c.A (encodeHom (tagLine E I U) (tagLine E I V) f) :=
  (encodeHom_twist
      (L := (tagLine E I U).pull (c.sub E))
      (M := (tagLine E I V).pull (c.sub E))
      (f.pull (c.sub E)) (c.line E)).trans ((c.encodePull_sub E).encodeHom_pull f)

theorem encodeHom_pre (f : (tagLine E I U).vb ⟶ᵥ (tagLine E I V).vb) :
    encodeHom (tagLine E J (c.wt U)) (tagLine E J (c.wt V))
      ((c.pre E).map (.ofTag U) (.ofTag V) f) =
      pullM c.A (encodeHom (tagLine E I U) (tagLine E I V) f) := by
  change encodeHom _ _ (((c.preIso E).app (.ofTag V)).hom.comp
    (((c.bare E).map (.ofTag U) (.ofTag V) f).comp ((c.preIso E).app (.ofTag U)).inv)) = _
  rw [preIso_hom_tag, preIso_inv_tag]
  change encodeHom _ _ ((decodeHom (c.bareLine E V) (tagLine E J (c.wt V)) 1).comp
    (((c.bareLineIso E V).hom.comp
      (((c.bare E).map (.ofTag U) (.ofTag V) f).comp (c.bareLineIso E U).inv)).comp
      (decodeHom (tagLine E J (c.wt U)) (c.bareLine E U) 1))) = _
  rw [encodeHom_comp, encodeHom_comp, encodeHom_bare,
    encodeHom_decodeHom_one (c.rel_tag E V),
    encodeHom_decodeHom_one (c.rel_tag E U).symm, one_mul, mul_one]

theorem pre_decodeHom {s : MarkVal} (hs : s ∈ tagMarks E I U V) :
    (c.pre E).map (.ofTag U) (.ofTag V) (decodeHom (tagLine E I U) (tagLine E I V) s) =
      decodeHom (tagLine E J (c.wt U)) (tagLine E J (c.wt V)) (pullM c.A s) := by
  symm
  exact decodeHom_eq_of_encodeHom_eq (by rw [encodeHom_pre, encodeHom_decodeHom hs])

theorem pullM_mem_tag {s : MarkVal} (hs : s ∈ tagMarks E I U V) :
    pullM c.A s ∈ tagMarks E J (c.wt U) (c.wt V) := by
  rw [← encodeHom_decodeHom hs, ← c.encodeHom_pre]
  exact encodeHom_mem _

theorem tagMarks_of_proj (h : c.A = projW I) (E : Geo) (U V : Width) :
    tagMarks E J (c.wt U) (c.wt V) = tagMarks E I U V := by
  rw [tagMarks_round, tagMarks_round, c.round, c.round, add_sub_add_right_eq_sub,
    h, (good_roundWidth _ _).2.pullW_proj, (good_roundWidth _ _).2.pullW_proj]

theorem pre_decodeHom_of_proj (h : c.A = projW I) (E : Geo) (U V : Width) (s : MarkVal) :
    (c.pre E).map (.ofTag U) (.ofTag V) (decodeHom (tagLine E I U) (tagLine E I V) s) =
      decodeHom (tagLine E J (c.wt U)) (tagLine E J (c.wt V)) s := by
  apply encodeHom_injective (tagLine E J (c.wt U)) (tagLine E J (c.wt V))
  rw [encodeHom_pre, h, (encodeHom_in _).pullM_proj,
    encodeHom_decodeHom_project, encodeHom_decodeHom_project]
  exact congrArg (fun L => MarkLift.project L s) (c.tagMarks_of_proj h E U V).symm

end WidthAffine

namespace LexMod

variable {C : Stage} [stage.GradeAPI] (F : LexMod (widthChart E J) C)
variable (c : WidthAffine I J)

@[implicit_reducible] def change : LexMod (widthChart E I) C :=
  F.pre (c.pre E)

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
  F.map_congr (.ofTag (c.wt U)) (.ofTag (c.wt V)) (c.pre_decodeHom hs)

theorem change_act (hu : GoodWidthIn I U) (hv : GoodWidthIn I V)
    (hs : s ∈ marks E (V-U)) :
    (F.change c).act U V s = F.act (c.wt U) (c.wt V) (pullM c.A s) :=
  F.change_act_tag c (hu.mem_tagMarks hv hs)

theorem change_act_of_proj (h : c.A = projW I) (U V : Width) (s : MarkVal) :
    (F.change c).act U V s = F.act (c.wt U) (c.wt V) s :=
  F.map_congr (.ofTag (c.wt U)) (.ofTag (c.wt V)) (c.pre_decodeHom_of_proj h E U V s)

theorem change_act_project (U V : Width) (s : MarkVal) :
    (F.change c).act U V s =
      F.act (c.wt U) (c.wt V) (pullM c.A (MarkLift.project (tagMarks E I U V) s)) := by
  nth_rw 1 [← (F.change c).act_project U V s]
  apply F.change_act_tag c
  rw [tagMarks, ← encodeHom_decodeHom_project]
  exact encodeHom_mem _

theorem subst_act (ha : RoundSubst A) (hd : A.On I J)
    (hu : GoodWidthIn I U) (hv : GoodWidthIn I V) (hs : s ∈ marks E (V-U)) :
    (F.subst ha hd).act U V s = F.act (pullW A U) (pullW A V) (pullM A s) :=
  F.change_act (.linear ha hd) hu hv hs

theorem shift_act (ht : GoodWidthIn J T) (U V : Width) (s : MarkVal) :
    (F.shift ht).act U V s = F.act (U+T) (V+T) s :=
  F.change_act_of_proj (.shift ht) rfl U V s

theorem shrink_act (h : I ⊆ J) (U V : Width) (s : MarkVal) :
    (F.shrink h).act U V s = F.act (pullW (projW I) U) (pullW (projW I) V) s :=
  F.change_act_of_proj (.incl h) rfl U V s

end

/-! ## Shrinking -/

section

variable (h : I ⊆ J)

def shrinkEval (hw : GoodWidthIn I W) :
    (F.shrink h).eval W ≅ₒ F.eval W :=
  F.evalCongr (U := pullW (projW I) W) (congrArg _ hw.2.pullW_proj)

theorem shrinkEval_eq (hw : GoodWidthIn I W) :
    F.shrinkEval h hw =
      F.evalCongr (U := pullW (projW I) W) (congrArg _ hw.2.pullW_proj) := rfl

theorem shrinkEval_act [EncodeAPI] (hu : GoodWidthIn I U) (hv : GoodWidthIn I V)
    (s : MarkVal) (x : (F.shrink h).eval U) :
    F.shrinkEval h hv ((F.shrink h).act U V s x) =
      F.act U V s (F.shrinkEval h hu x) := by
  rw [shrinkEval_eq, shrinkEval_eq, shrink_act]
  rw [evalCongr_act, act_evalCongr]

end

/-! ## Transformations -/

variable {F} {G : LexMod (widthChart E J) C}

namespace Hom

def change (e : F.Hom G) : (F.change c).Hom (G.change c) :=
  e.pre (c.pre E)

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
    (hw : GoodWidthIn I W) (x : (F.shrink h).eval W) :
    e.eval W (F.shrinkEval h hw x) =
      G.shrinkEval h hw ((e.shrink h).eval W x) :=
  e.eval_evalCongr (U := pullW (projW I) W) (congrArg _ hw.2.pullW_proj) x

/-! ## Acyclicity -/

theorem Exact.change (h : F.Exact) : (F.change c).Exact :=
  h.pre _

theorem IsAcyclic.change (h : F.IsAcyclic (c.wt W)) :
    (F.change c).IsAcyclic W :=
  Acyclic.pre (q := c.pre E) (.ofTag W) h

theorem good_change (F : LexMod (widthChart E J) C) (c : WidthAffine I J)
    (hw : GoodWidthIn I W)
    (hac : ∀ U, DiagonalWidthIn I U → F.IsAcyclic (c.wt (W + U))) :
    (F.change c).Good W where
  valid := hw
  acyclic_add d := (hac _ d).change c

theorem Good.change_diag (hw : GoodWidthIn I W) (h : F.Good (c.wt W))
    (m : ∀ U, DiagonalWidthIn I U → DiagonalWidthIn J (pullW c.A U)) :
    (F.change c).Good W := by
  apply F.good_change c hw
  intro U hu
  rw [c.wt_add hw hu.valid]
  exact h.acyclic_add (m U hu)

open scoped ComplexOrder in
theorem GoodPD.change (h : F.GoodPD)
    (m : ∀ W, GoodWidthIn I W → W.PD I → (c.wt W).PD J) :
    (F.change c).GoodPD :=
  fun _ hw hp => F.good_change c hw fun _ hd =>
    (h _ (c.wt_valid (hw.add hd.valid))
      (m _ (hw.add hd.valid) (hp.add_psd hd.2 (FMat.nonneg_iff.mp hd.nonneg)))).isAcyclic

theorem Exact.shift (ht : GoodWidthIn J T) (h : F.Exact) : (F.shift ht).Exact :=
  h.change _

theorem IsAcyclic.shift (ht : GoodWidthIn J T) (h : F.IsAcyclic (W + T)) :
    (F.shift ht).IsAcyclic W :=
  IsAcyclic.change (.shift ht) h

theorem Good.shift (ht : GoodWidthIn J T) (h : F.Good (W + T)) :
    (F.shift ht).Good W :=
  Good.change_diag (.shift ht) (by simpa using h.valid.sub ht) h (fun _ d => d.pull_proj _)

theorem HasGood.shift (ht : GoodWidthIn J T) (h : F.HasGood) :
    (F.shift ht).HasGood :=
  let ⟨W, hw⟩ := h
  (Good.shift (W := W - T) ht (by simpa)).hasGood

theorem Exact.shrink (hs : I ⊆ J) (h : F.Exact) :
    (F.shrink hs).Exact :=
  h.change _

theorem IsAcyclic.shrink (hs : I ⊆ J) (hw : GoodWidthIn I W) (h : F.IsAcyclic W) :
    (F.shrink hs).IsAcyclic W := by
  apply IsAcyclic.change (.incl hs)
  rwa [WidthAffine.incl_wt, hw.2.pullW_proj]

theorem Good.shrink (hs : I ⊆ J) (hw : GoodWidthIn I W) (h : F.Good W) :
    (F.shrink hs).Good W where
  valid := hw
  acyclic_add d := (h.acyclic_add (d.mono hs)).shrink hs (hw.add d.valid)

end LexMod
end OAI.NumberTheory.BSD
