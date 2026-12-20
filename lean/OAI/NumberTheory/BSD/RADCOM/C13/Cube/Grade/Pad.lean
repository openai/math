module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Base
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointOps
import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Range

/-!
# Slices on the free variables at diagonal markers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

variable [EvalTheory]

namespace Scene

variable (s : Scene)

structure Pad where
  a : Fin s.d → ℚ
  w : Fin s.d → ℚ
  ha : ∀ i, s.ta < a i
  hw : ∀ i, s.tw < w i

instance : Nonempty s.Pad := by
  obtain ⟨a,ha⟩ := exists_gt s.ta
  obtain ⟨w,hw⟩ := exists_gt s.tw
  exact ⟨⟨fun _ => a, fun _ => w, fun _ => ha, fun _ => hw⟩⟩

theorem suppH : s.H.supp = s.m.refs :=
  s.reference.supp.trans (Finset.empty_union _)

theorem famH : s.H.Family :=
  ⟨s.reference.ex, s.reference.linear, s.reference.bun, by
    rw [s.suppH, s.reference.dom, mixedDom.empty_left]⟩

namespace Pad

variable {s} (p : s.Pad)

abbrev b := s.m.diag p.a p.w
abbrev y := yWidth p.a
abbrev rf := s.v.phase p.y
abbrev z := zObj s.M s.p p.w
abbrev A := s.A.slice {va} p.b
abbrev F := s.F.slice s.m.free p.b
abbrev yy := (s.V.pen s.B s.B.mass).slice {va} p.y

theorem y_dp : p.y.DP (Y s.d) :=
  yWidth_dp fun i => s.ta_pos.trans (p.ha i)

theorem ready : p.rf.Ready s.R :=
  s.axis.before.ready p.y_dp

theorem bunZ : s.D.Bundle p.z :=
  s.M.bundle (zWidth_ok s.ok.spread fun i => s.tw_pos.trans (p.hw i))

theorem mem (u) :
    p.b ∈ mixedDom s.m.markers u (s.m.tail s.ta s.tw) :=
  diag_mem s.ok.spread p.ha p.hw u

theorem va_sub : {va} ⊆ s.A.supp := by
  rw [s.panel.core.supp]
  exact Finset.subset_union_right

private theorem slice_family {V : Pen s.T s.D.C} {m u t} (h : Mixed V m u t)
    {b} (hb : b ∈ mixedDom m u t) : (V.slice u b).Family where
  toEx := h.ex.slice (by rw [h.supp]; exact Finset.subset_union_right) b
  toLinear := h.linear.slice u b
  bun := h.bun.slice ..
  dom := mixedDom.slice_free h.dom h.disjoint hb

theorem famA : p.A.Family :=
  slice_family s.panel.core (p.mem _)

theorem famF : p.F.Family :=
  slice_family s.panel.ambient.both (p.mem _)

theorem famYY : p.yy.Family := by
  have v := s.axis.vertical
  refine slice_family ⟨v.mixed .., v.bun ..⟩ ⟨p.y_dp.width.mono Finset.subset_union_left, ?_⟩
  rw [sub_zero]
  exact p.y_dp.pd

theorem joint : p.F.Joint p.A s.H := by
  have := s.panel.joint.slice_fst s.famH.toWidths va_sub p.b
  rw [s.suppH] at this
  exact this

theorem eqOn : p.A.EqOn (p.yy.tensR p.z) p.A.dom := by
  rw [p.famA.dom]
  exact s.panel.slice p.ha p.hw

abbrev L (f : Profile s.G) := s.o.pen p.rf s.B f s.B.mass
abbrev LR (f : Profile s.G) := (p.L f).prod s.H
abbrev zL (f : Profile s.G) := (p.L f).tensL p.z
abbrev zLR (f : Profile s.G) := (p.LR f).tensL p.z

variable {f : Profile s.G}

theorem old (hf : s.Test f) : p.rf.Test f := hf.old p.y_dp

theorem onLayer (hf : s.Test f) :
    Renew.OnLayer s.i.toMap va s.o.J p.rf (fun u => s.o.renew u p.rf)
      s.B f s.B.mass (p.L f) :=
  s.axis.renewal.valid.pen p.ready (p.old hf) hf.le _

theorem unary (hf : s.Test f) : Renew.Unary va (p.L f) :=
  (p.onLayer hf).unary

theorem suppL (hf : s.Test f) : (p.L f).supp = {va} :=
  (p.unary hf).supp

theorem famL (hf : s.Test f) : (p.L f).Family :=
  (p.unary hf).family

theorem suppLR (hf : s.Test f) : (p.LR f).supp = s.m.free := by
  rw [LR, Pen.prod_supp, p.suppL hf, s.suppH]
  rfl

theorem disj (hf : s.Test f) : Disjoint (p.L f).supp s.H.supp := by
  rw [p.suppL hf]
  exact p.joint.disjoint

variable [Pen.FamilyService]

theorem famLR (hf : s.Test f) : (p.LR f).Family :=
  (p.famL hf).prod s.famH (p.disj hf)

theorem fam_zL (hf : s.Test f) : (p.zL f).Family :=
  (p.famL hf).tensL p.bunZ

theorem fam_zLR (hf : s.Test f) : (p.zLR f).Family :=
  (p.famLR hf).tensL p.bunZ

theorem jointLR (hf : s.Test f) : (p.LR f).Joint (p.L f) s.H :=
  ((p.famL hf).product s.famH (p.disj hf)).toJoint

theorem joint_zLR (hf : s.Test f) : (p.zLR f).Joint (p.zL f) s.H :=
  (p.jointLR hf).tensL _

end Pad
end Scene

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
