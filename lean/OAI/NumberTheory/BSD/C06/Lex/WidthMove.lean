module

public import OAI.NumberTheory.BSD.C06.Lex.WidthChange
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Affine changes: transformations, positivity

* `F.ChangeGood c W` predicate: goodness at c(W+D) for nonnegative
  diagonal D. Implies `(F.change c).Good W`. Propagates by PDD
  increments to W.
* `F.changeIdIso`, `F.changeTransIso`, `F.changeIso`.
* `F.changeMap`, `F.shiftMap`.
* Reflection of exactness, goodness etc. by invertible changes
  (particularly shifts).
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

variable {E : Geo} {C : Stage}
variable {I J K : Scope} {U V W T : Width}

theorem WidthAffine.positive_tag [stage.GradeAPI] (c : WidthAffine I J)
    {D : Set Width} {D' : Set Width}
    (h : (tagLine E I W).vb.Positive (fun V : D => tagLine E I V))
    (m : ∀ V ∈ D, c.wt V ∈ D') :
    (tagLine E J (c.wt W)).vb.Positive (fun V : D' => tagLine E J V) := by
  apply VB.Positive.iso _ (c.rel_tag E W).iso.vb
  apply VB.Positive.add_right
    (L := fun V : D => (tagLine E I V).pull (c.sub E))
  · exact h.pull _ (fun _ => .line _)
  · intro V
    exact VB.Positive.of_line_iso ⟨_, m _ V.property⟩ (c.rel_tag E V).iso

namespace LexMod

structure ChangeGood (F : LexMod (widthChart E J) C)
    (c : WidthAffine I J) (W : Width) : Prop where
  valid : GoodWidthIn I W
  good_add : ∀ {D}, DiagonalWidthIn I D → F.Good (c.wt (W+D))

section

variable {F : LexMod (widthChart E J) C} {c : WidthAffine I J}

theorem ChangeGood.good (h : F.ChangeGood c W) : F.Good (c.wt W) := by
  simpa using h.good_add .zero

theorem ChangeGood.change_good [stage.GradeAPI] (h : F.ChangeGood c W) :
    (F.change c).Good W :=
  F.good_change c h.valid (fun _ d => (h.good_add d).isAcyclic)

theorem ChangeGood.add_diag (h : F.ChangeGood c W) (d : DiagonalWidthIn I U) :
    F.ChangeGood c (W+U) where
  valid := h.valid.add d.valid
  good_add d' := by rw [add_assoc]; exact h.good_add (d.add d')

theorem ChangeGood.hasGood (h : F.ChangeGood c W) : F.HasGood := h.good.hasGood

theorem ChangeGood.grid (h : F.ChangeGood c W) : IsGrid I {W | F.ChangeGood c W} where
  nonempty := ⟨W, h⟩
  valid _ hv := ChangeGood.valid hv
  step _ _ hv hi := ChangeGood.add_diag hv (.step hi)

theorem Iso.changeGood {G : LexMod (widthChart E J) C} (e : F.Iso G)
    (h : F.ChangeGood c W) :
    G.ChangeGood c W :=
  ⟨h.valid, fun d => e.good (h.good_add d)⟩

variable (c)

theorem Exact.changeGood (h : F.Exact) (hw : GoodWidthIn I W) : F.ChangeGood c W :=
  ⟨hw, fun d => h.good (c.wt_valid (hw.add d.valid))⟩

theorem Good.changeGood_diag (hw : GoodWidthIn I W) (h : F.Good (c.wt W))
    (m : ∀ U, DiagonalWidthIn I U → DiagonalWidthIn J (pullW c.A U)) :
    F.ChangeGood c W where
  valid := hw
  good_add d := by
    rw [c.wt_add hw d.valid]
    exact h.add_diag (m _ d)

theorem Good.changeGood_shift (ht : GoodWidthIn J T) (h : F.Good (W+T)) :
    F.ChangeGood (.shift ht) W :=
  Good.changeGood_diag _ (by simpa using h.valid.sub ht) h (fun _ d => d.pull_proj _)

theorem Good.changeGood_id (h : F.Good W) : F.ChangeGood (.id J) W :=
  ⟨h.valid, h.add_diag⟩

theorem Good.changeGood_shrink (hs : I ⊆ J) (hw : GoodWidthIn I W) (h : F.Good W) :
    F.ChangeGood (.incl hs) W :=
  Good.changeGood_diag _ hw (by rwa [WidthAffine.incl_wt, hw.2.pullW_proj])
    (fun _ d => (d.pull_proj _).mono hs)

theorem GoodPD.changeGood (h : F.GoodPD) (hw : GoodWidthIn I W)
    (hp : (c.wt W).PD J) :
    F.ChangeGood c W where
  valid := hw
  good_add {D} d := by
    apply h _ (c.wt_valid (hw.add d.valid))
    rw [c.wt_add hw d.valid]
    exact hp.add_psd (c.pull_valid d.valid).2 ((FMat.nonneg_iff.mp d.nonneg).conj c.A)

variable [stage.GradeAPI] [LexSiteAPI]

theorem good_of_positive_image
    (hw : GoodWidthIn I W)
    (hp : (tagLine E I W).vb.Positive (fun U : {U // F.Good (c.wt U)} => tagLine E I U)) :
    F.Good (c.wt W) where
  valid := c.wt_valid hw
  acyclic_add {_} d :=
    F.acyclic_positive (fun U => U.property) ((c.plus d.valid).positive_tag
      (D := {U | F.Good (c.wt U)}) (D' := {V | F.IsAcyclic V})
      hp (fun _ h => Good.acyclic_add h d))

variable [stage.PDDAPI]

theorem Good.changeGood_of_pdd (hw : GoodWidthIn I W) (h : F.Good V)
    (hp : PDD J (c.wt W - V)) :
    F.ChangeGood c W where
  valid := hw
  good_add d := by
    apply h.of_pdd (c.wt_valid (hw.add d.valid))
    rw [c.wt_add hw d.valid, add_sub_right_comm]
    exact hp.add_nonneg (FMat.conj_nonneg d.nonneg _)

variable {c}

theorem ChangeGood.of_pdd (h : F.ChangeGood c W)
    (hv : GoodWidthIn I V) (hp : PDD I (V-W)) :
    F.ChangeGood c V where
  valid := hv
  good_add {D} d := by
    have hp' : PDD I (V+D-W) := by
      rw [add_sub_right_comm]
      exact hp.add_nonneg d.nonneg
    apply good_of_positive_image c (hv.add d.valid)
    exact positive_tagLine_of_pdd (D := {U | F.Good (c.wt U)}) E h.valid (hv.add d.valid)
      hp' (fun _ d' => h.good_add d')

theorem ChangeGood.of_pd (h : F.ChangeGood c W)
    (hv : GoodWidthIn I V) (hp : (V-W).PD I) :
    F.ChangeGood c V :=
  h.of_pdd hv hp.pdd

theorem ChangeGood.add_pdd (h : F.ChangeGood c W)
    (hv : GoodWidthIn I V) (hp : PDD I V) :
    F.ChangeGood c (W+V) :=
  h.of_pdd (h.valid.add hv) (by rwa [add_sub_cancel_left])

theorem ChangeGood.add_pd (h : F.ChangeGood c W)
    (hv : GoodWidthIn I V) (hp : V.PD I) :
    F.ChangeGood c (W+V) :=
  h.add_pdd hv hp.pdd

end

/-! ## Coherence isomorphisms -/

section
variable {F G H : LexMod (widthChart E J) C}

theorem Hom.comp_eval (g : G.Hom H) (f : F.Hom G) (W : Width) :
    (g.comp f).eval W = (g.eval W).comp (f.eval W) := rfl

theorem Iso.trans_eval (f : F.Iso G) (g : G.Iso H) (W : Width) :
    (f.trans g).eval W = (f.eval W).trans (g.eval W) := rfl

theorem Iso.hom_eval (e : F.Iso G) (W : Width) : e.hom.eval W = (e.eval W).hom := rfl

theorem Iso.symm_eval (e : F.Iso G) (W : Width) : e.symm.eval W = (e.eval W).symm := rfl

end

variable [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]
variable (F : LexMod (widthChart E J) C)

def changeIdIso : (F.change (.id J)).Iso F :=
  Iso.ofTags (fun W => .refl (F.eval W)) fun U V s _ => by
    rw [F.change_act_of_proj _ rfl]
    rfl

theorem changeIdIso_eval (W : Width) :
    F.changeIdIso.eval W = .refl (F.eval W) := by
  rw [changeIdIso, Iso.ofTags_eval]

def changeTransIso (c : WidthAffine K I) (d : WidthAffine I J) :
    ((F.change d).change c).Iso (F.change (c.trans d)) :=
  Iso.ofTags (fun W => .refl (F.eval (d.wt (c.wt W)))) fun U V s hs => by
    rw [change_act_tag _ _ hs, F.change_act_tag d (c.pullM_mem_tag hs),
      F.change_act_tag _ hs, pullM_pullM c.subst.toRatBlock d.subst.toRatBlock]
    rfl

theorem changeTransIso_eval (c : WidthAffine K I) (d : WidthAffine I J) (W : Width) :
    (F.changeTransIso c d).eval W = .refl (F.eval (d.wt (c.wt W))) := by
  rw [changeTransIso, Iso.ofTags_eval]

section

variable {c d : WidthAffine I J} (ha : c.A = d.A)


omit [stage.SetupAPI] [LexCogenAPI] in
include ha in
theorem natural_act (s : MarkVal) (U V : Width) (t : MarkVal)
    (ht : t ∈ tagMarks E I U V)
    (hu : s ∈ tagMarks E J (c.wt U) (d.wt U)) (hv : s ∈ tagMarks E J (c.wt V) (d.wt V)) :
    (F.act (c.wt V) (d.wt V) s).comp ((F.change c).act U V t) =
      ((F.change d).act U V t).comp (F.act (c.wt U) (d.wt U) s) := by
  rw [F.change_act_tag _ ht, F.change_act_tag _ ht,
    ← F.act_mul_tag hv (c.pullM_mem_tag ht),
    ← F.act_mul_tag (d.pullM_mem_tag ht) hu, ha, mul_comm]

omit [stage.SetupAPI] [LexCogenAPI] in
include ha in
theorem tagMarks_change (E : Geo) (W : Width) :
    tagMarks E J (c.wt W) (d.wt W) = marks E (d.T - c.T) := by
  rw [tagMarks_round, c.round, d.round, ha, add_sub_add_left_eq_sub]

def changeMap {s : MarkVal} (hs : s ∈ marks E (d.T - c.T)) :
    (F.change c).Hom (F.change d) :=
  Hom.ofTags (fun W => F.act (c.wt W) (d.wt W) s) fun _ _ _ ht =>
    F.natural_act ha _ _ _ _ ht
      (by rwa [tagMarks_change ha]) (by rwa [tagMarks_change ha])

theorem changeMap_eval {s : MarkVal} (hs : s ∈ marks E (d.T - c.T)) (W : Width) :
    (F.changeMap ha hs).eval W = F.act (c.wt W) (d.wt W) s := by
  rw [changeMap, Hom.ofTags_eval]

omit [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI] [EncodeAPI] in
include ha in
theorem round_change (ht : c.T = d.T) (W : Width) :
    roundWidth J (c.wt W) = roundWidth J (d.wt W) := by
  rw [c.round, d.round, ha, ht]

def changeIso (ht : c.T = d.T) : (F.change c).Iso (F.change d) :=
  Iso.ofTags (fun W => F.evalCongr (round_change ha ht W)) fun U V _ hs => by
    rw [F.change_act_tag _ hs, F.change_act_tag _ hs, evalCongr_hom, evalCongr_hom,
      F.act_one_comp _ (round_change ha ht V), F.act_comp_one _ (round_change ha ht U), ha]

theorem changeIso_eval (ht : c.T = d.T) (W : Width) :
    (F.changeIso ha ht).eval W = F.evalCongr (round_change ha ht W) := by
  rw [changeIso, Iso.ofTags_eval]

end

def shiftMap (ht : GoodWidthIn J T) {s : MarkVal} (hs : s ∈ marks E T) :
    F.Hom (F.shift ht) :=
  (F.changeMap (c := .id J) (d := .shift ht) (s := s) rfl (by simpa)).comp F.changeIdIso.symm.hom

theorem shiftMap_eval (ht : GoodWidthIn J T) {s : MarkVal} (hs : s ∈ marks E T) (W : Width) :
    (F.shiftMap ht hs).eval W = F.act W (W+T) s := by
  rw [shiftMap, Hom.comp_eval, changeMap_eval, Iso.hom_eval, Iso.symm_eval, changeIdIso_eval]
  ext x
  have h := (Obj.Iso.refl (F.eval W)).apply_symm_apply x
  exact congrArg (F.act W (W+T) s) h

/-! ## Reflection -/

section

-- c : I → J and d : J → I; apply F.change c then .change d.
variable (c : WidthAffine I J) (d : WidthAffine J I)
variable (ha : d.A * c.A = projW J) (ht : pullW c.A d.T + c.T = 0)

def changeCancelIso : ((F.change c).change d).Iso F :=
  (F.changeTransIso d c).trans
    ((F.changeIso (c := d.trans c) (d := .id J) ha ht).trans F.changeIdIso)

include ha ht

theorem exact_change_iff : (F.change c).Exact ↔ F.Exact :=
  ⟨fun h => (F.changeCancelIso c d ha ht).exact (h.change d), fun h => h.change c⟩

theorem isAcyclic_of_change {W : Width} (h : (F.change c).IsAcyclic (d.wt W)) :
    F.IsAcyclic W :=
  (F.changeCancelIso c d ha ht).acyclic (h.change d)

theorem good_of_change {W : Width} (hw : GoodWidthIn J W)
    (h : (F.change c).Good (d.wt W))
    (m : ∀ U, DiagonalWidthIn J U → DiagonalWidthIn I (pullW d.A U)) :
    F.Good W :=
  (F.changeCancelIso c d ha ht).good (h.change_diag d hw m)

end

section

variable (ht : GoodWidthIn J T)

def shiftCancelIso : ((F.shift ht).shift ht.neg).Iso F :=
  F.changeCancelIso (.shift ht) (.shift ht.neg)
    (FMat.proj_mul_self J) (by
      rw [WidthAffine.shift_A, WidthAffine.shift_T, WidthAffine.shift_T,
        ht.neg.2.pullW_proj, neg_add_cancel])

theorem shift_exact_iff : (F.shift ht).Exact ↔ F.Exact :=
  ⟨fun h => (F.shiftCancelIso ht).exact (h.shift ht.neg), Exact.shift ht⟩

theorem shift_isAcyclic_iff (W : Width) :
    (F.shift ht).IsAcyclic W ↔ F.IsAcyclic (W+T) :=
  ⟨fun h => (F.shiftCancelIso ht).acyclic
    (IsAcyclic.shift (W := W+T) ht.neg (by simpa)), IsAcyclic.shift ht⟩

theorem shift_good_iff (W : Width) :
    (F.shift ht).Good W ↔ F.Good (W+T) :=
  ⟨fun h => (F.shiftCancelIso ht).good (Good.shift ht.neg (by simpa)), Good.shift ht⟩

theorem shift_hasGood_iff :
    (F.shift ht).HasGood ↔ F.HasGood :=
  ⟨fun h => (F.shiftCancelIso ht).hasGood (h.shift ht.neg), HasGood.shift ht⟩

end

end LexMod
end OAI.NumberTheory.BSD
