module
public import OAI.NumberTheory.BSD.C12.Test.Read
import OAI.NumberTheory.BSD.C06.Poly.Change
import OAI.NumberTheory.BSD.C12.QBasis
import OAI.NumberTheory.BSD.AG.FMat.Vec
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.Widths.Restrict

/-! Covariance of readings for an affine change in the old widths. -/

public noncomputable section
namespace OAI.NumberTheory.BSD.EP

variable {s s' b : Scope} {f f' : Test → Poly} {g g' : QPair} {W V A : Width}


private lemma vec_congr {B : Width} {x : MarkRow} (hx : x.support ⊆ s)
    (h : ∀ i ∈ s, ∀ j, A i j = B i j) :
    A.vecMul x = B.vecMul x := by
  ext1 j
  rw [FMat.vecMul_apply, FMat.vecMul_apply]
  exact Finset.sum_congr rfl (fun i hi => by rw [h i (hx hi)])

theorem ReadsOn.of_pre (h : ReadsOn b s f W g) (hW : W.In s)
    (ha : RealSubst A) (hon : A.On s s') (hv : V.In s')
    (h' : ReadsOn b s' f' (pullW A (projectWidth W) + V) g')
    (eqn : ∀ t : Test, Disjoint (b ∪ s ∪ s') t.scope →
      f t = pre (A + projW t.scope) (shift V • f' t))
    {c d} {x y} (hx : RealRowIn s c x) (hy : RealRowIn s d y) :
    g x.toQ y.toQ =
      g' (MarkRow.toQ (A.vecMul x)) (MarkRow.toQ (A.vecMul y)) := by
  apply qb_re_ext
  intro k
  obtain ⟨t,dis,rfl,rfl,q⟩ := fresh c d (UQuat.mk _ (qb.norm_eq_one k)) (b ∪ s ∪ s')
  have db : Disjoint b t.scope := dis.mono_left
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have ds : Disjoint s t.scope := dis.mono_left
    (Finset.subset_union_right.trans Finset.subset_union_left)
  let B := A + projW t.scope
  have hr : (projW t.scope).Rows t.scope := (FMat.In.proj).1
  have hb : RealSubst B := ha.add_disjoint RealSubst.proj hon.1 hr ds
  have left : ∀ i ∈ s, ∀ j, B i j = A i j := fun i hi j => by
    rw [FMat.add_apply, hr (Finset.disjoint_left.mp ds hi), add_zero]
  have right : ∀ i ∈ t.scope, ∀ j, B i j = projW t.scope i j := fun i hi j => by
    rw [FMat.add_apply, hon.1 (Finset.disjoint_right.mp ds hi), zero_add]
  have fix : ∀ i ∈ t.scope, B.vecMul i.row = i.row :=
    fun i hi => (vec_congr (Axis.support_row_subset hi) right).trans
      (FMat.vecMul_proj (Axis.support_row_subset hi))
  rw [show qb k = _ from ((congrArg UQuat.val q).trans (UQuat.coe_mk ..)).symm]
  apply mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0)
  rw [h.spec t db hx hy, h'.spec t db (hx.vecMul ha hon.2) (hy.vecMul ha hon.2),
    hW.restrict_eq, (hon.2.pullW.add hv).restrict_eq, eqn t dis]
  have op : Op.subst B (t.op x y) = t.op (A.vecMul x) (A.vecMul y) := by
    rw [Test.op, Test.op, map_mul,
      Op.subst_e hb hx.1 (t.a.goodRow t.div_a).toRealRow,
      Op.subst_e hb (t.b.goodRow t.div_b).toRealRow hy.1,
      fix _ t.a_mem, fix _ t.b_mem, vec_congr hx.2 left, vec_congr hy.2 left]
  rw [smul_pre hb, op, pre_apply_of_agree hb ha hW left, pre_apply ha, smul_comm, shift_apply']

end OAI.NumberTheory.BSD.EP

namespace OAI.NumberTheory.BSD
namespace QPair

/-- Change-of-axes formula. The two forms are indexed by s and s'
respectively, but have entries only on the divided axes. Thus one can
in general only substitute at divided axes. -/
structure Fits (s s' : Scope) (A : Width) (g g' : QPair) : Prop where
  supp : g.On (s.filter fun i => i.div = true)
  supp' : g'.On (s'.filter fun i => i.div = true)
  row {c d} {x y} (hx : RealRowIn s c x) (hy : RealRowIn s d y) :
    g x.toQ y.toQ = g' (MarkRow.toQ (A.vecMul x)) (MarkRow.toQ (A.vecMul y))

variable {s s' : Scope} {A : Width} {g g' : QPair}

namespace Fits

theorem entry (h : Fits s s' A g g') {i j} (hi : i ∈ s) (hj : j ∈ s)
    (di : i.div = true) (dj : j.div = true) :
    g.entry i j = g' (MarkRow.toQ (A.rf i)) (MarkRow.toQ (A.rf j)) := by
  simpa only [Axis.toQ_row, Axis.row_vecMul, QPair.entry] using
    h.row (RealRowIn.axis hi rfl di) (RealRowIn.axis hj rfl dj)

theorem entry_relabel (h : Fits s s' A g g') {i j k l} (hi : i ∈ s) (hj : j ∈ s)
    (dk : i.div = k.div) (dl : j.div = l.div)
    (ak : A.rf i = k.row) (al : A.rf j = l.row) :
    g.entry i j = g'.entry k l := by
  by_cases di : i.div = true
  · by_cases dj : j.div = true
    · rw [h.entry hi hj di dj, ak, al, k.toQ_row, l.toQ_row, QPair.entry]
    · rw [h.supp.right (by simp [dj]), h.supp'.right (by simp [← dl, dj])]
  · rw [h.supp (by simp [di]), h.supp' (by simp [← dk, di])]

private theorem rf_proj {i} (hi : i ∈ s) : (projW s).rf i = i.row := by
  rw [← i.row_vecMul, FMat.vecMul_proj (Axis.support_row_subset hi)]

theorem entry_proj (h : Fits s s' (projW s) g g') {i j} (hi : i ∈ s) (hj : j ∈ s) :
    g.entry i j = g'.entry i j :=
  h.entry_relabel hi hj rfl rfl (rf_proj hi) (rf_proj hj)

theorem eq (h : Fits s s (projW s) g g') : g = g' :=
  h.supp.ext h.supp' fun _ hi _ hj =>
    h.entry_proj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1

theorem comp_entry (h : Fits s s' A g g') {i j}
    (hi : i ∈ s.filter fun i => i.div = true) (hj : j ∈ s.filter fun i => i.div = true) :
    g.entry i j = (g'.comp (QRow.map A)).entry i j := by
  rw [Finset.mem_filter] at hi hj
  rw [h.entry hi.1 hj.1 hi.2 hj.2, QPair.entry, QPair.comp_apply, QRow.map_qrow, QRow.map_qrow]

theorem qrow (h : Fits s s' A g g') {x y : QRow}
    (hx : x.support ⊆ s.filter fun i => i.div = true)
    (hy : y.support ⊆ s.filter fun i => i.div = true) :
    g x y = g' (QRow.map A x) (QRow.map A y) :=
  (ext_entry_on (fun _ hi _ hj => h.comp_entry hi hj) hx hy).trans (comp_apply ..)

theorem eq_comp (h : Fits s s' A g g') (hs : AllDiv s) (ha : A.Rows s) :
    g = g'.comp (QRow.map A) := by
  refine h.supp.ext ?_ (fun _ hi _ hj => h.comp_entry hi hj)
  intro i hi j
  have hi' : i ∉ s := fun hx => hi (Finset.mem_filter.mpr ⟨hx,hs hx⟩)
  have e : A.rf i = 0 := Finsupp.ext (fun _ => ha hi')
  rw [QPair.entry, comp_apply, QRow.map_qrow, e, MarkRow.toQ_zero, zero_left]

end Fits
end QPair
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.EP

variable {s s' : Scope} {f f' : Test → Poly} {g g' : QPair} {W V A : Width}

theorem ReadsOn.fits (h : ReadsOn s s f W g) (hW : W.In s)
    (ha : RealSubst A) (hon : A.On s s') (hv : V.In s')
    (h' : ReadsOn s' s' f' (pullW A (projectWidth W) + V) g')
    (eqn : ∀ t : Test, Disjoint s t.scope → Disjoint s' t.scope →
      f t = pre (A + projW t.scope) (shift V • f' t)) :
    QPair.Fits s s' A g g' :=
  ⟨h.supp, h'.supp, (h.mono Finset.subset_union_left).of_pre hW ha hon hv
    (h'.mono Finset.subset_union_right) (fun t d =>
      eqn t (d.mono_left (Finset.subset_union_right.trans Finset.subset_union_left))
        (d.mono_left Finset.subset_union_right))⟩

end OAI.NumberTheory.BSD.EP
