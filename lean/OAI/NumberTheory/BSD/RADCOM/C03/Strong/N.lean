module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Comp
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowTargetLinear
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Ext
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

/-!
# Strong map restricted to neutral bundles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong
open Sheet

variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Strong V)
variable [V.Metric]


abbrev nAux : W.N.Map V.N :=
  (F.c.comp W.NIncl).narrowTarget fun A => F.neutral A.widen_property

/-- Restriction of the coherent functor. -/
def n : W.N.Map V.N := F.nAux

instance : F.n.Total := by unfold n; infer_instance
instance : F.n.PP := by unfold n; infer_instance
instance : F.n.Reflects := inferInstanceAs F.nAux.Reflects
instance : F.n.StrictAdd := by unfold n; infer_instance
instance : F.n.StrictSub := inferInstanceAs F.nAux.StrictSub
instance : F.n.StrictQuot := inferInstanceAs F.nAux.StrictQuot

instance {K : Type*} [Field K] [W.C.Linear K] [V.C.Linear K] [F.c.Linear K] :
    F.n.Linear K := by unfold n; infer_instance

section
variable [W.Metric] [W.TensorCompat] [V.TensorCompat]
instance : F.n.Sym := by unfold n; infer_instance
instance : F.n.Strict := inferInstanceAs F.nAux.Strict
end

@[simp] theorem widen_n_ob (a) : (F.n.ob a).widen = F.c.ob a.widen := rfl

theorem νη_ob (a) : V.νη.ob (F.n.ob a) = F.g.ob (W.νη.ob a) :=
  F.eta_ob _

@[simp] theorem widen_n_arr (a) : (F.n.arr a).widen = F.c.arr a.widen := rfl

theorem νη_arr (a) : V.νη.arr (F.n.arr a) = F.g.arr (W.νη.arr a) :=
  F.eta_arr _

@[simp] theorem widen_n_cut (a) : (F.n.cut a).widen = F.c.cut a.widen := rfl

theorem νη_cut (a) : V.νη.cut (F.n.cut a) = F.g.cut (W.νη.cut a) :=
  F.eta_cut _

theorem n_nCut {A X} (h : W.Clear A X) :
    F.n.cut (W.nCut A X) = V.nCut (F.c.ob A) (F.g.cut X) := by
  rw [← Cut.widen_inj, widen_n_cut, h.widen_nCut, (F.clear h).widen_nCut, F.cut_sat h.reg]

instance : F.n.LengthPreserving :=
  .of_rk fun A _ => by rw [← V.r_widen, widen_n_ob, F.r, W.r_widen]

theorem NIncl_comp_n : V.NIncl.comp F.n = F.c.comp W.NIncl := by
  apply Sheet.Map.ext_total; intros; rfl

theorem νη_comp_n : V.νη.comp F.n = F.g.comp W.νη := by
  apply Sheet.Map.ext_total; exact F.νη_arr

@[simp] theorem id_n_ob (a) : (id V).n.ob a = a := rfl
@[simp] theorem id_n_arr (a) : (id V).n.arr a = a := rfl
@[simp] theorem id_n_cut (a) : (id V).n.cut a = a := rfl

theorem id_n : (id V).n = V.N.idMap := by
  apply Sheet.Map.ext_total; intros; rfl

variable {U : Coh} [U.Strict] [W.Metric] (F' : U.Strong W)

@[simp] theorem comp_n_ob (a) : (F.comp F').n.ob a = F.n.ob (F'.n.ob a) := rfl
@[simp] theorem comp_n_arr (a) : (F.comp F').n.arr a = F.n.arr (F'.n.arr a) := rfl
@[simp] theorem comp_n_cut (a) : (F.comp F').n.cut a = F.n.cut (F'.n.cut a) := rfl

theorem comp_n : (F.comp F').n = F.n.comp F'.n := by
  apply Sheet.Map.ext_total; intros; rfl

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
