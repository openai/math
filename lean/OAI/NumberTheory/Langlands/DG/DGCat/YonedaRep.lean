module

public import OAI.NumberTheory.Langlands.DG.Left.Represents.Rep
public import OAI.NumberTheory.Langlands.DG.DGCat.Yoneda
import OAI.NumberTheory.Langlands.DG.YonedaLift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open _root_.CategoryTheory Vec _root_.OAI.NumberTheory.Langlands.DG.Left

variable (C : DGCat.{0}) {i j : C.Obj}

def yId (i : C.Obj) : ((C.y.obj i.op).ob i).H 0 := C.asExt (𝟙 i)

theorem y_id_action {n} (f : C.Ext i j n) :
    appH ((C.y.obj i.op).extMap f) (add_zero n) (C.yId i) = f := by
  change appH ((C.represented i).enh.extMap f) _ _ = _
  rw [Strict.enh_extMap]
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  change ((C.hom i j).π n _) = _
  exact Ext.mk_eq (C.comp_id _)

variable {C}

/-- Naturality determines a transformation out of the Yoneda module on vertices. -/
theorem y_eval {T : Enh C vec} (p : C.y.obj i.op ⟶ T) {n} (f : C.Ext i j n) :
    H n (atV p j) f = appH (T.extMap f) (add_zero n) (H 0 (atV p i) (C.yId i)) := by
  rw [← appH_pre, ← Obj.nat_ext, appH_post, y_id_action]

variable (C)

theorem y_rigid (p : C.y.obj i.op ⟶ C.y.obj i.op)
    (h : H 0 (atV p i) (C.yId i) = C.yId i) : IsIso p := by
  apply isIso_of_atV
  intro j
  have e : atV p j = 𝟙 _ := Vec.hom_ext (fun n => LinearMap.ext (fun x => by
    rw [y_eval p (j := j) x, h, y_id_action, H_id]
    rfl))
  rw [e]
  infer_instance

theorem y_rep (i : C.bar.Obj) : Represents i (C.y.obj (i : C.Obj).op) (C.yId i) := by
  refine Represents.of_weak ?_ (C.y_rigid (i := i))
  intro T x
  obtain ⟨x,rfl⟩ := hsur _ _ x
  refine ⟨(C ⇉ vec).π (YonedaLift.cycle T x), ?_⟩
  let f := T.h.map (𝟙 (i : C.Obj))
  calc
    _ = H 0 f ((T.ob i).π 0 x) := by
      change (T.ob i).π 0 _ = (T.ob i).π 0 _
      exact congrArg _ (Subtype.ext (YonedaLift.act_cycle T x i (C.id i)))
    _ = _ := by dsimp only [f]; rw [T.h.map_id,H_id]; rfl

theorem y_eval_extMap {n} (f : C.op.Ext i.op j.op n) :
    appH ((C.y.extMap f).atE i) (add_zero n) (C.yId i) = f := by
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  change (C.op.hom i.op j.op).π n _ = _
  exact Ext.mk_eq ((C.y_map f.1 i (C.op.id i.op)).trans (C.op.comp_id _))

theorem y_qff : C.y.QFF := by
  rintro ⟨i⟩ ⟨j⟩ n
  let g := fun p : (C ⇉ vec).Ext (C.y.obj i.op) (C.y.obj j.op) n =>
    (show C.op.Ext i.op j.op n from appH (p.atE i) (add_zero n) (C.yId i))
  have b : Function.Bijective g := (C.y_rep i).graded (C.y.obj j.op) n
  change Function.Bijective (C.y.extMap (X := i.op) (Y := j.op) (m := n))
  apply (b.of_comp_iff' _).mp
  have e : g ∘ C.y.extMap = _root_.id := funext (C.y_eval_extMap (i := i) (j := j))
  rw [e]
  exact Function.bijective_id

theorem J_qff : C.J.QFF := fun i j => C.op.y_qff i.op.op j.op.op

open Arity

theorem y_gen : CompactGen C.y.obj := by
  refine ⟨fun i => (C.y_rep i.unop).compact, ?_⟩
  intro T h
  exact Diag.isZero_of_ob (fun i => ((C.y_rep i).orth T).mp (h (i : C.Obj).op))

theorem J_gen : CompactGen C.J.obj :=
  ⟨fun i => C.op.y_gen.1 i.op.op, fun T h => C.op.y_gen.2 T (fun i => h i.unop.unop)⟩

end DGCat
end OAI.NumberTheory.Langlands.DG
