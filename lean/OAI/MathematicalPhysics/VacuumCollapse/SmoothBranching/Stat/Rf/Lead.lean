module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead.LeadDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Paint

/-!
# Calculus for `Lead`

We still have the simplest top symbol rules as in
the standard pseudodifferential calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {P : Paint} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {b : Budget}

variable {m l : ℝ} {T U : Hy (FOp 3 I J)} {a d : Hy (MSym 3 I J)}

lemma cong_order (h : Lead P b m T a) (e : m = l) : Lead P b l T a := e ▸ h

lemma qt_left (h : Lead P b m T a) : Leading b m (qt 0 a) a := .qt_left h.sym

variable [P.Law]

lemma of_leading (h : Leading b m T a) : Lead P b m T a := ⟨h.sym, .of_std h.sub_qt⟩

lemma perturb (h : Lead P b m U a) (e : InkOp P b (m-1) (T-U)) : Lead P b m T a :=
  ⟨h.sym, by simpa only [sub_add_sub_cancel] using e.add h.sub_qt⟩

lemma congr_sym (h : Lead P b m T a) (e : Ev (a = d)) : Lead P b m T d :=
  perturb (.of_leading (h.qt_left.congr_sym e)) h.sub_qt

lemma cancel (h : Lead P b m T a) (g : Lead P b m U a) : InkOp P b (m-1) (T-U) := by
  simpa only [sub_sub_sub_cancel_right] using h.sub_qt.sub g.sub_qt

lemma add (h : Lead P b m T a) (g : Lead P b m U d) : Lead P b m (T+U) (a+d) :=
  perturb (.of_leading (h.qt_left.add g.qt_left))
    ((h.sub_qt.add g.sub_qt).congr (.of_forall (add_sub_add_comm ..).symm))

lemma ink (h : Lead P b m T a) : InkOp P b m T :=
  InkOp.of_sub (.of_std h.qt_left.std) (h.sub_qt.mono_order (sub_le_self _ zero_le_one))

lemma comp [QTAPI] {S : Hy (FOp 3 J K)} {c : Hy (MSym 3 J K)}
    (h : Lead P b m S c) (g : Lead P b l T a) :
    Lead P b (m+l) (S ∘ₗ T) (fun z => c z * a z) := by
  apply perturb (.of_leading (h.qt_left.comp g.qt_left))
  have p := (h.sub_qt.comp g.ink).cong_order (sub_add_eq_add_sub ..)
  have q := ((InkOp.of_std h.qt_left.std).comp g.sub_qt).cong_order (add_sub_assoc ..).symm
  simpa only [LinearMap.sub_comp, LinearMap.comp_sub, sub_add_sub_cancel] using p.add q

lemma mono_budget {b' : Budget} (h : Lead P b m T a) (e : b ≤ b') :
    Lead P b' m T a :=
  ⟨h.sym.mono_budget e, h.sub_qt.mono_budget e⟩

lemma congr (h : Lead P b m T a) (e : Ev (T = U)) :
    Lead P b m U a :=
  ⟨h.sym, h.sub_qt.congr (e.mono fun e => congrArg (· - qt 0 a) e)⟩

lemma smul {z : Hy ℂ} (h : Lead P b m T a) (hz : ‖z‖ ≲[b] 1) :
    Lead P b m (z • T) (z • a) :=
  perturb (.of_leading (h.qt_left.smul hz))
    ((h.sub_qt.smul hz).congr (.of_forall (smul_sub ..)))

lemma rsmul {z : Hy ℝ} (h : Lead P b m T a) (hz : z ≲[b] 1) :
    Lead P b m (z • T) (z • a) :=
  h.smul (z := Complex.ofReal z) (by simpa using hz.abs)

lemma neg (h : Lead P b m T a) : Lead P b m (-T) (-a) := by
  exact ((h.rsmul (.const (-1))).congr (.of_forall (neg_one_smul ℝ T))).congr_sym
    (.of_forall (neg_one_smul ℝ a))

lemma sub (h : Lead P b m T a) (g : Lead P b m U d) : Lead P b m (T-U) (a-d) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma comm [QTAPI] [DecidableEq I] [DecidableEq J] {eigen : Hy (PS 3 → ℂ)}
    {B : Hy (FOp 3 J J)} {C : Hy (FOp 3 I I)}
    (h : Lead P b m T a)
    (g : Leading b l B (fun z => eigen z • 1))
    (e : Leading b l C (fun z => eigen z • 1)) :
    InkOp P b (m+l-1) (B ∘ₗ T - T ∘ₗ C) := by
  apply (((Lead.of_leading g).comp h).cong_order (add_comm ..)).cancel
  refine (h.comp (.of_leading e)).congr_sym ?_
  exact .of_forall (funext fun _ => by rw [Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead
