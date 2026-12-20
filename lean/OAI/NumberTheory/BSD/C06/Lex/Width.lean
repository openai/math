module

public import OAI.NumberTheory.BSD.C06.Lex.Basic
public import OAI.NumberTheory.BSD.C06.Lex.Round
public import OAI.NumberTheory.BSD.C06.Lex.Grid
public import OAI.NumberTheory.BSD.AG.Marks.Hom
public import OAI.NumberTheory.BSD.AG.Marks.I
public import OAI.NumberTheory.BSD.AG.Grade.Defs
import OAI.NumberTheory.BSD.AG.Widths.Add

-- For performance of `Module Kalg` synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG
open scoped ComplexOrder

/-- The line of a width on the stage. No rounding here. -/
abbrev widthLine (E : Geo) (J : Scope) (W : Width) :=
  stage.line E Kalg.I true J W

/-- Underlying tag line. -/
abbrev tagLine (E : Geo) (J : Scope) (W : Width) :=
  widthLine E J (roundWidth J W)

theorem GoodWidthIn.tagLine_eq {E : Geo} {J : Scope} {W : Width} (h : GoodWidthIn J W) :
    tagLine E J W = widthLine E J W :=
  congrArg (widthLine E J) h.roundWidth_eq

/-- Chart with width tags. -/
abbrev widthChart (E : Geo) (J : Scope) : LexChart where
  X := stage E Kalg true J
  tag := Width
  vb W := (tagLine E J W).vb

/-- Width tag. -/
abbrev widthTag (E : Geo) (J : Scope) (W : Width) : (widthChart E J).Obj := .ofTag W

namespace LexMod

variable {E : Geo} {J : Scope} {C D : Stage} (F : LexMod (widthChart E J) C)
variable {U V W : Width}

/-- Evaluation at the tag W. -/
abbrev eval (W : Width) : C.Obj := F.obj (.ofTag W)

/-- Evaluation at actual width line. -/
abbrev rawEval (W : Width) : C.Obj := F.sec (widthLine E J W)

/-- Action of markers. -/
def act (U V : Width) (s : MarkVal) : F.eval U ⟶ₒ F.eval V :=
  F.map (.ofTag U) (.ofTag V) (decodeHom (tagLine E J U) (tagLine E J V) s)

def rawAct (U V : Width) (s : MarkVal) : F.rawEval U ⟶ₒ F.rawEval V :=
  F.hom (decodeHom (widthLine E J U) (widthLine E J V) s)

@[simp] theorem act_add (U V : Width) (s t : MarkVal) :
    F.act U V (s + t) = F.act U V s + F.act U V t := by
  unfold act
  rw [_root_.map_add, map_add]

@[simp] theorem act_zero (U V : Width) : F.act U V 0 = 0 := by
  unfold act
  rw [_root_.map_zero, map_zero]

def actAddHom (U V : Width) : MarkVal →+ (F.eval U ⟶ₒ F.eval V) :=
  ⟨⟨F.act U V, F.act_zero ..⟩, F.act_add U V⟩

@[simp] theorem actAddHom_apply (U V : Width) (s : MarkVal) :
    F.actAddHom U V s = F.act U V s := rfl

@[simp] theorem act_neg (U V : Width) (s : MarkVal) :
    F.act U V (-s) = - F.act U V s :=
  (F.actAddHom U V).map_neg _

@[simp] theorem act_sub (U V : Width) (s t : MarkVal) :
    F.act U V (s - t) = F.act U V s - F.act U V t :=
  (F.actAddHom U V).map_sub _ _

@[simp] theorem act_sum {ι : Type*} (U V : Width) (u : Finset ι) (s : ι → MarkVal) :
    F.act U V (∑ i ∈ u, s i) = ∑ i ∈ u, F.act U V (s i) :=
  _root_.map_sum (F.actAddHom U V) _ _

@[simp] theorem rawAct_add (U V : Width) (s t : MarkVal) :
    F.rawAct U V (s + t) = F.rawAct U V s + F.rawAct U V t := by
  unfold rawAct
  rw [_root_.map_add, hom_add]

@[simp] theorem rawAct_zero (U V : Width) : F.rawAct U V 0 = 0 := by
  unfold rawAct
  rw [_root_.map_zero, hom_zero]

def rawActAddHom (U V : Width) : MarkVal →+ (F.rawEval U ⟶ₒ F.rawEval V) :=
  ⟨⟨F.rawAct U V, F.rawAct_zero ..⟩, F.rawAct_add U V⟩

@[simp] theorem rawActAddHom_apply (U V : Width) (s : MarkVal) :
    F.rawActAddHom U V s = F.rawAct U V s := rfl

@[simp] theorem rawAct_neg (U V : Width) (s : MarkVal) :
    F.rawAct U V (-s) = - F.rawAct U V s :=
  (F.rawActAddHom U V).map_neg _

@[simp] theorem rawAct_sub (U V : Width) (s t : MarkVal) :
    F.rawAct U V (s - t) = F.rawAct U V s - F.rawAct U V t :=
  (F.rawActAddHom U V).map_sub _ _

@[simp] theorem rawAct_sum {ι : Type*} (U V : Width) (u : Finset ι) (s : ι → MarkVal) :
    F.rawAct U V (∑ i ∈ u, s i) = ∑ i ∈ u, F.rawAct U V (s i) :=
  _root_.map_sum (F.rawActAddHom U V) _ _

def evalIsoOfEq (e : roundWidth J U = V) : F.eval U ≅ₒ F.rawEval V := by
  subst V
  exact F.toVB (.ofTag U)

theorem evalIsoOfEq_act {U' V' : Width} (e : roundWidth J U = U') (d : roundWidth J V = V')
    (s : MarkVal) (x : F.eval U) :
    F.evalIsoOfEq d (F.act U V s x) = F.rawAct U' V' s (F.evalIsoOfEq e x) := by
  subst U' V'
  exact F.toVB_map _ _ _ _

def evalIso (h : GoodWidthIn J W) : F.eval W ≅ₒ F.rawEval W :=
  F.evalIsoOfEq h.roundWidth_eq

theorem evalIso_act (h : GoodWidthIn J U) (g : GoodWidthIn J V) (s : MarkVal) (x : F.eval U) :
    F.evalIso g (F.act U V s x) = F.rawAct U V s (F.evalIso h x) :=
  F.evalIsoOfEq_act _ _ s x

theorem evalIso_symm_rawAct (h : GoodWidthIn J U) (g : GoodWidthIn J V)
    (s : MarkVal) (x : F.rawEval U) :
    (F.evalIso g).symm (F.rawAct U V s x) = F.act U V s ((F.evalIso h).symm x) := by
  apply (F.evalIso g).injective
  rw [Obj.Iso.apply_symm_apply, F.evalIso_act h, Obj.Iso.apply_symm_apply]

section naturality

variable {F} {G : LexMod (widthChart E J) C}

namespace Hom

abbrev eval (t : F.Hom G) (W : Width) : F.eval W ⟶ₒ G.eval W := t.app _

abbrev rawEval (t : F.Hom G) (W : Width) : F.rawEval W ⟶ₒ G.rawEval W := t.on _

theorem naturality_act (t : F.Hom G) (U V : Width) (s : MarkVal) :
    (t.eval V).comp (F.act U V s) = (G.act U V s).comp (t.eval U) :=
  t.naturality _ _ _

theorem eval_act (t : F.Hom G) (U V : Width) (s : MarkVal) (x : F.eval U) :
    t.eval V (F.act U V s x) = G.act U V s (t.eval U x) :=
  t.naturality_apply _ _ _ _

theorem rawEval_rawAct (t : F.Hom G) (U V : Width) (s : MarkVal) (x : F.rawEval U) :
    t.rawEval V (F.rawAct U V s x) = G.rawAct U V s (t.rawEval U x) :=
  t.naturality_hom_apply _ _

theorem rawEval_evalIsoOfEq (t : F.Hom G) (e : roundWidth J U = V) (x : F.eval U) :
    t.rawEval V (F.evalIsoOfEq e x) = G.evalIsoOfEq e (t.eval U x) := by
  subst V
  exact t.on_toVB (.ofTag U) x

theorem rawEval_evalIso (t : F.Hom G) (h : GoodWidthIn J W) (x : F.eval W) :
    t.rawEval W (F.evalIso h x) = G.evalIso h (t.eval W x) :=
  t.rawEval_evalIsoOfEq _ _

theorem eval_evalIso_symm (t : F.Hom G) (h : GoodWidthIn J W) (x : F.rawEval W) :
    t.eval W ((F.evalIso h).symm x) = (G.evalIso h).symm (t.rawEval W x) := by
  apply (G.evalIso h).injective
  rw [Obj.Iso.apply_symm_apply, ← rawEval_evalIso, Obj.Iso.apply_symm_apply]

end Hom

namespace Iso

abbrev eval (t : F.Iso G) (W : Width) : F.eval W ≅ₒ G.eval W := t.app _

abbrev rawEval (t : F.Iso G) (W : Width) : F.rawEval W ≅ₒ G.rawEval W := t.on _

theorem naturality_act (t : F.Iso G) (U V : Width) (s : MarkVal) :
    (t.eval V).hom.comp (F.act U V s) = (G.act U V s).comp (t.eval U).hom :=
  t.naturality _ _ _

theorem eval_act (t : F.Iso G) (U V : Width) (s : MarkVal) (x : F.eval U) :
    t.eval V (F.act U V s x) = G.act U V s (t.eval U x) :=
  t.naturality_apply _ _ _ _

theorem rawEval_rawAct (t : F.Iso G) (U V : Width) (s : MarkVal) (x : F.rawEval U) :
    t.rawEval V (F.rawAct U V s x) = G.rawAct U V s (t.rawEval U x) :=
  t.naturality_hom_apply _ _

theorem rawEval_evalIsoOfEq (t : F.Iso G) (e : roundWidth J U = V) (x : F.eval U) :
    t.rawEval V (F.evalIsoOfEq e x) = G.evalIsoOfEq e (t.eval U x) := by
  subst V
  exact t.hom.on_toVB (.ofTag U) x

theorem rawEval_evalIso (t : F.Iso G) (h : GoodWidthIn J W) (x : F.eval W) :
    t.rawEval W (F.evalIso h x) = G.evalIso h (t.eval W x) :=
  t.rawEval_evalIsoOfEq _ _

theorem eval_evalIso_symm (t : F.Iso G) (h : GoodWidthIn J W) (x : F.rawEval W) :
    t.eval W ((F.evalIso h).symm x) = (G.evalIso h).symm (t.rawEval W x) := by
  apply (G.evalIso h).injective
  rw [Obj.Iso.apply_symm_apply, ← rawEval_evalIso, Obj.Iso.apply_symm_apply]

end Iso

end naturality

/-- Acyclic at the tag. -/
abbrev IsAcyclic (W : Width) : Prop :=
  F.Acyclic (tagLine E J W).vb

theorem isAcyclic_iff (h : GoodWidthIn J W) :
    F.IsAcyclic W ↔ F.Acyclic (widthLine E J W).vb := by
  rw [IsAcyclic, h.tagLine_eq]

structure Good (W : Width) : Prop where
  valid : GoodWidthIn J W
  acyclic_add : ∀ {U}, DiagonalWidthIn J U → F.IsAcyclic (W + U)

def HasGood := ∃ W, F.Good W

def GoodPD := ∀ W : Width, GoodWidthIn J W → W.PD J → F.Good W

variable {F} {G : LexMod (widthChart E J) C}

theorem Good.hasGood (h : F.Good W) : F.HasGood := ⟨_, h⟩

theorem Good.isAcyclic (h : F.Good W) : F.IsAcyclic W := by
  simpa using h.acyclic_add .zero

theorem Good.acyclic (h : F.Good W) : F.Acyclic (widthLine E J W).vb :=
  (F.isAcyclic_iff h.valid).mp h.isAcyclic

theorem Good.add_diag (h : F.Good W) (d : DiagonalWidthIn J V) :
    F.Good (W + V) where
  valid := h.valid.add d.valid
  acyclic_add d' := by rw [add_assoc]; exact h.acyclic_add (d.add d')

theorem Good.step (h : F.Good W) {i : Axis} (hi : i ∈ J) : F.Good (W + 2 • i.sq) :=
  h.add_diag (.step hi)

theorem HasGood.isGrid (h : F.HasGood) : IsGrid J {W | F.Good W} where
  nonempty := h
  valid _ hw := Good.valid hw
  step _ _ hw hi := Good.step hw hi

theorem Exact.good (h : F.Exact) (hw : GoodWidthIn J W) : F.Good W :=
  ⟨hw, fun _ => h _⟩

theorem Exact.goodPD (h : F.Exact) : F.GoodPD :=
  fun _ hw _ => h.good hw

theorem GoodPD.good (h : F.GoodPD) (hw : GoodWidth W) (hp : W.PD J) :
    F.Good W :=
  h W ⟨hw, hp.supp⟩ hp

theorem GoodPD.hasGood (h : F.GoodPD) : F.HasGood := by
  obtain ⟨W, hw, hp⟩ := (IsGrid.pd J).nonempty
  exact (h W hw hp).hasGood

theorem Exact.hasGood (h : F.Exact) : F.HasGood :=
  h.goodPD.hasGood

theorem Good.of_surjective (t : F.Hom G) (ht : ∀ A, Function.Surjective (t.on A))
    (h : F.Good W) : G.Good W :=
  ⟨h.valid, fun d => (h.acyclic_add d).of_surjective t ht⟩

theorem Good.retract_functor (i : F.Hom G) (p : G.Hom F) (e : p.comp i = F.id)
    (h : G.Good W) : F.Good W :=
  ⟨h.valid, fun d => (h.acyclic_add d).retract_functor i p e⟩

namespace Iso

theorem good (e : F.Iso G) (h : F.Good W) : G.Good W :=
  h.of_surjective e.hom (fun A => (e.on A).surjective)

theorem hasGood (e : F.Iso G) : F.HasGood → G.HasGood :=
  fun ⟨_, h⟩ => (e.good h).hasGood

theorem goodPD (e : F.Iso G) (h : F.GoodPD) : G.GoodPD :=
  fun W hw hp => e.good (h W hw hp)

theorem good_iff (e : F.Iso G) : F.Good W ↔ G.Good W :=
  ⟨e.good, e.symm.good⟩

theorem hasGood_iff (e : F.Iso G) : F.HasGood ↔ G.HasGood :=
  ⟨e.hasGood, e.symm.hasGood⟩

theorem goodPD_iff (e : F.Iso G) : F.GoodPD ↔ G.GoodPD :=
  ⟨e.goodPD, e.symm.goodPD⟩

end Iso

end LexMod
end OAI.NumberTheory.BSD
