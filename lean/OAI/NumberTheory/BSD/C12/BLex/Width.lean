module

public import OAI.NumberTheory.BSD.C12.BLex.Basic
public import OAI.NumberTheory.BSD.C06.Lex.Width

/-!
# Bundle-valued width sections

Analogues of the API in `OAI.NumberTheory.BSD.C06.Lex.Width`, projecting strictly to
the `over` and `gen` operations there.

* Width `eval` (tag with rounding), `rawEval` (line).
* Marker action `act`, `rawAct`.
* Comparison `evalIso` for valid widths.
* Over predicates `IsAcyclic`, `Good`, `GoodPD`, `HasGood`.
-/

-- For performance of `Module Kalg` synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG
open scoped ComplexOrder

variable {E : Geo} {J : Scope} {A : AC} (F : BLex (widthChart E J) A)
variable {U V W : Width}

/-- Evaluation at the tag W. -/
abbrev eval (W : Width) : A.Bundle :=
  F.obj (.ofTag W)

theorem eval_obj (W : Width) : (F.eval W).obj = F.over.eval W := rfl
theorem eval_fiber (W : Width) : (F.eval W).fiber = F.gen.eval W := rfl

/-- Evaluation at actual width line. -/
abbrev rawEval (W : Width) : A.Bundle :=
  F.sec (widthLine E J W)

theorem rawEval_obj (W : Width) : (F.rawEval W).obj = F.over.rawEval W := rfl
theorem rawEval_fiber (W : Width) : (F.rawEval W).fiber = F.gen.rawEval W := rfl

/-- Action of markers. -/
def act (U V : Width) (s : MarkVal) : F.eval U ⟶ᵦ F.eval V :=
  F.map (.ofTag U) (.ofTag V) (decodeHom (tagLine E J U) (tagLine E J V) s)

@[simp] theorem act_obj (U V : Width) (s : MarkVal) : (F.act U V s).obj = F.over.act U V s := rfl
@[simp] theorem act_fiber (U V : Width) (s : MarkVal) : (F.act U V s).fiber = F.gen.act U V s := rfl

def rawAct (U V : Width) (s : MarkVal) : F.rawEval U ⟶ᵦ F.rawEval V :=
  F.hom (decodeHom (widthLine E J U) (widthLine E J V) s)

@[simp] theorem rawAct_obj (U V : Width) (s : MarkVal) :
    (F.rawAct U V s).obj = F.over.rawAct U V s := rfl
@[simp] theorem rawAct_fiber (U V : Width) (s : MarkVal) :
    (F.rawAct U V s).fiber = F.gen.rawAct U V s := rfl

@[simp] theorem act_add (U V : Width) (s t : MarkVal) :
    F.act U V (s + t) = F.act U V s + F.act U V t := by
  unfold act
  rw [_root_.map_add, map_add]

@[simp] theorem act_zero (U V : Width) : F.act U V 0 = 0 := by
  unfold act
  rw [_root_.map_zero, map_zero]

def actAddHom (U V : Width) : MarkVal →+ (F.eval U ⟶ᵦ F.eval V) :=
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

def rawActAddHom (U V : Width) : MarkVal →+ (F.rawEval U ⟶ᵦ F.rawEval V) :=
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

def evalIsoOfEq (e : roundWidth J U = V) : F.eval U ≅ᵦ F.rawEval V where
  obj := F.over.evalIsoOfEq e
  fiber := F.gen.evalIsoOfEq e
  comm := by subst V; exact (F.toVB (.ofTag U)).comm

@[simp] theorem evalIsoOfEq_obj (e : roundWidth J U = V) :
    (F.evalIsoOfEq e).obj = F.over.evalIsoOfEq e := rfl
@[simp] theorem evalIsoOfEq_fiber (e : roundWidth J U = V) :
    (F.evalIsoOfEq e).fiber = F.gen.evalIsoOfEq e := rfl

def evalIso (h : GoodWidthIn J W) : F.eval W ≅ᵦ F.rawEval W :=
  F.evalIsoOfEq h.roundWidth_eq

@[simp] theorem evalIso_obj (h : GoodWidthIn J W) : (F.evalIso h).obj = F.over.evalIso h := rfl
@[simp] theorem evalIso_fiber (h : GoodWidthIn J W) : (F.evalIso h).fiber = F.gen.evalIso h := rfl

theorem evalIsoOfEq_act {U' V' : Width} (e : roundWidth J U = U') (d : roundWidth J V = V')
    (s : MarkVal) :
    (F.evalIsoOfEq d).hom ∘ᵦ F.act U V s = F.rawAct U' V' s ∘ᵦ (F.evalIsoOfEq e).hom :=
  AC.Bundle.Hom.ext (Obj.Hom.ext (F.over.evalIsoOfEq_act e d s))

theorem evalIso_act (h : GoodWidthIn J U) (g : GoodWidthIn J V) (s : MarkVal) :
    (F.evalIso g).hom ∘ᵦ F.act U V s = F.rawAct U V s ∘ᵦ (F.evalIso h).hom :=
  F.evalIsoOfEq_act _ _ s

theorem evalIso_symm_rawAct (h : GoodWidthIn J U) (g : GoodWidthIn J V) (s : MarkVal) :
    (F.evalIso g).symm.hom ∘ᵦ F.rawAct U V s = F.act U V s ∘ᵦ (F.evalIso h).symm.hom :=
  AC.Bundle.Hom.ext (Obj.Hom.ext (F.over.evalIso_symm_rawAct h g s))

section naturality
variable {F} {G : BLex (widthChart E J) A}

namespace Hom
variable (t : F.Hom G)

abbrev eval (W : Width) : F.eval W ⟶ᵦ G.eval W :=
  t.app _

theorem eval_obj (W : Width) : (t.eval W).obj = t.over.eval W := rfl
theorem eval_fiber (W : Width) : (t.eval W).fiber = t.gen.eval W := rfl

abbrev rawEval (W : Width) : F.rawEval W ⟶ᵦ G.rawEval W :=
  t.on _

theorem rawEval_obj (W : Width) : (t.rawEval W).obj = t.over.rawEval W := rfl
theorem rawEval_fiber (W : Width) : (t.rawEval W).fiber = t.gen.rawEval W := rfl

theorem naturality_act (U V : Width) (s : MarkVal) :
    t.eval V ∘ᵦ F.act U V s = G.act U V s ∘ᵦ t.eval U :=
  t.naturality _ _ _

theorem naturality_rawAct (U V : Width) (s : MarkVal) :
    t.rawEval V ∘ᵦ F.rawAct U V s = G.rawAct U V s ∘ᵦ t.rawEval U :=
  t.naturality _ _ _

theorem rawEval_evalIsoOfEq (e : roundWidth J U = V) :
    t.rawEval V ∘ᵦ (F.evalIsoOfEq e).hom = (G.evalIsoOfEq e).hom ∘ᵦ t.eval U :=
  AC.Bundle.Hom.ext (Obj.Hom.ext (t.over.rawEval_evalIsoOfEq e))

theorem rawEval_evalIso (h : GoodWidthIn J W) :
    t.rawEval W ∘ᵦ (F.evalIso h).hom = (G.evalIso h).hom ∘ᵦ t.eval W :=
  t.rawEval_evalIsoOfEq _

theorem eval_evalIso_symm (h : GoodWidthIn J W) :
    t.eval W ∘ᵦ (F.evalIso h).symm.hom = (G.evalIso h).symm.hom ∘ᵦ t.rawEval W :=
  AC.Bundle.Hom.ext (Obj.Hom.ext (t.over.eval_evalIso_symm h))

end Hom

namespace Iso
variable (t : F.Iso G)

abbrev eval (W : Width) : F.eval W ≅ᵦ G.eval W :=
  t.app _

theorem eval_obj (W : Width) : (t.eval W).obj = t.over.eval W := rfl
theorem eval_fiber (W : Width) : (t.eval W).fiber = t.gen.eval W := rfl

abbrev rawEval (W : Width) : F.rawEval W ≅ᵦ G.rawEval W :=
  t.on _

theorem rawEval_obj (W : Width) : (t.rawEval W).obj = t.over.rawEval W := rfl
theorem rawEval_fiber (W : Width) : (t.rawEval W).fiber = t.gen.rawEval W := rfl

theorem naturality_act (U V : Width) (s : MarkVal) :
    (t.eval V).hom ∘ᵦ F.act U V s = G.act U V s ∘ᵦ (t.eval U).hom :=
  t.naturality _ _ _

theorem naturality_rawAct (U V : Width) (s : MarkVal) :
    (t.rawEval V).hom ∘ᵦ F.rawAct U V s = G.rawAct U V s ∘ᵦ (t.rawEval U).hom :=
  t.naturality _ _ _

theorem rawEval_evalIsoOfEq (e : roundWidth J U = V) :
    (t.rawEval V).hom ∘ᵦ (F.evalIsoOfEq e).hom = (G.evalIsoOfEq e).hom ∘ᵦ (t.eval U).hom :=
  AC.Bundle.Hom.ext (Obj.Hom.ext (t.over.rawEval_evalIsoOfEq e))

theorem rawEval_evalIso (h : GoodWidthIn J W) :
    (t.rawEval W).hom ∘ᵦ (F.evalIso h).hom = (G.evalIso h).hom ∘ᵦ (t.eval W).hom :=
  t.rawEval_evalIsoOfEq _

theorem eval_evalIso_symm (h : GoodWidthIn J W) :
    (t.eval W).hom ∘ᵦ (F.evalIso h).symm.hom = (G.evalIso h).symm.hom ∘ᵦ (t.rawEval W).hom :=
  AC.Bundle.Hom.ext (Obj.Hom.ext (t.over.eval_evalIso_symm h))

end Iso

end naturality

section good

abbrev IsAcyclic (W : Width) : Prop := F.over.IsAcyclic W

abbrev Good (W : Width) : Prop := F.over.Good W

def HasGood : Prop := ∃ W, F.Good W

def GoodPD : Prop := ∀ W, GoodWidthIn J W → W.PD J → F.Good W

theorem isAcyclic_iff (h : GoodWidthIn J W) :
    F.IsAcyclic W ↔ F.Acyclic (widthLine E J W).vb :=
  F.over.isAcyclic_iff h

variable {F} {G : BLex (widthChart E J) A}

theorem IsAcyclic.over (h : F.IsAcyclic W) : F.over.IsAcyclic W := h

theorem Good.over (h : F.Good W) : F.over.Good W := h

theorem HasGood.over (h : F.HasGood) : F.over.HasGood := h

theorem GoodPD.over (h : F.GoodPD) : F.over.GoodPD := h

theorem IsAcyclic.acyclic (h : F.IsAcyclic W) : F.Acyclic (tagLine E J W).vb := h

theorem Good.valid (h : F.Good W) : GoodWidthIn J W := h.over.valid

theorem Good.acyclic_add (h : F.Good W) {U} (hu : DiagonalWidthIn J U) :
    F.IsAcyclic (W + U) := h.over.acyclic_add hu

theorem IsAcyclic.gen (h : F.IsAcyclic W) : F.gen.IsAcyclic W := h.acyclic.gen

theorem Good.gen (h : F.Good W) : F.gen.Good W :=
  ⟨h.valid, fun hu => (h.acyclic_add hu).gen⟩

theorem HasGood.gen (h : F.HasGood) : F.gen.HasGood :=
  let ⟨w, hw⟩ := h
  ⟨w, Good.gen hw⟩

theorem GoodPD.gen (h : F.GoodPD) : F.gen.GoodPD :=
  fun w hw hp => Good.gen (h w hw hp)

theorem Good.hasGood (h : F.Good W) : F.HasGood :=
  h.over.hasGood

theorem Good.isAcyclic (h : F.Good W) : F.IsAcyclic W :=
  h.over.isAcyclic

theorem Good.acyclic (h : F.Good W) : F.Acyclic (widthLine E J W).vb :=
  h.over.acyclic

theorem Good.add_diag (h : F.Good W) (d : DiagonalWidthIn J V) :
    F.Good (W + V) :=
  h.over.add_diag d

theorem Good.step (h : F.Good W) {i : Axis} (hi : i ∈ J) : F.Good (W + 2 • i.sq) :=
  h.over.step hi

theorem HasGood.isGrid (h : F.HasGood) : IsGrid J {W | F.Good W} :=
  h.over.isGrid

theorem Exact.good (h : F.Exact) (hw : GoodWidthIn J W) : F.Good W :=
  h.over.good hw

theorem Exact.goodPD (h : F.Exact) : F.GoodPD :=
  h.over.goodPD

theorem GoodPD.good (h : F.GoodPD) (hw : GoodWidth W) (hp : W.PD J) :
    F.Good W :=
  h.over.good hw hp

theorem GoodPD.hasGood (h : F.GoodPD) : F.HasGood :=
  h.over.hasGood

theorem Exact.hasGood (h : F.Exact) : F.HasGood :=
  h.over.hasGood

theorem Good.of_surjective (t : F.Hom G) (ht : ∀ X, Function.Surjective (t.on X).obj)
    (h : F.Good W) : G.Good W :=
  h.over.of_surjective t.over ht

theorem Good.retract_functor (i : F.Hom G) (p : G.Hom F) (e : p.comp i = F.id)
    (h : G.Good W) : F.Good W :=
  h.over.retract_functor i.over p.over (congrArg Hom.over e)

namespace Iso

theorem good (e : F.Iso G) (h : F.Good W) : G.Good W :=
  e.over.good h

theorem hasGood (e : F.Iso G) : F.HasGood → G.HasGood :=
  e.over.hasGood

theorem goodPD (e : F.Iso G) (h : F.GoodPD) : G.GoodPD :=
  e.over.goodPD h

theorem good_iff (e : F.Iso G) : F.Good W ↔ G.Good W :=
  e.over.good_iff

theorem hasGood_iff (e : F.Iso G) : F.HasGood ↔ G.HasGood :=
  e.over.hasGood_iff

theorem goodPD_iff (e : F.Iso G) : F.GoodPD ↔ G.GoodPD :=
  e.over.goodPD_iff

end Iso

end good
end OAI.NumberTheory.BSD.BLex
