module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Semi

import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! # Change of curve, special rays -/

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Desk

open Eul
open scoped Quaternion RealInnerProductSpace

variable {T : Tower} {W : Coh} [T.Laws]
  [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB]
  [Pen.Laws] [Pen.FamilyService] [GramTheory]

variable {u : HMat ℕ} {c t : ℚ}
open QMat hiding mul_one one_mul

variable (y : Desk T W)

structure Travel where
  F : Pen T W.C
  diag : y.Diagonal F
  i : ℕ
  hi : i ∈ F.supp
  e : Edge
  hc : color i = color e.a
  disj : Disjoint F.supp e.supp

namespace Travel
variable {y} (l : y.Travel)

def E : Pen T W.C := y.Y.c {l.e}

def P : Pen T W.C := l.F.prod l.E

def D : HMat ℕ := (unitRow l.i - unitRow l.e.a).sq

lemma based : l.F.Based := l.diag.based

lemma E_sound : l.E.Sound W.Bundle :=
  ⟨y.good.tuned_bundle.fine (by simp), fun _ _ => (y.Y.neutral ..).bundle⟩

lemma E_supp : l.E.supp = l.e.supp := by
  simpa [E] using y.good.tuned_bundle.supp (S := {l.e}) (by simp)

lemma E_disjoint : Disjoint l.F.supp l.E.supp :=
  l.E_supp.symm ▸ l.disj

lemma joint : l.P.Joint l.F l.E :=
  (l.based.sound.product_bundle l.E_sound l.E_disjoint).toJoint

lemma sound : l.P.Sound W.Bundle :=
  l.based.sound.prod_bundle l.E_sound l.E_disjoint

lemma supp : l.P.supp = l.F.supp ∪ l.e.supp := by rw [l.joint.supp, l.E_supp]

lemma old : l.F.supp ⊆ l.P.supp := by rw [l.supp]; exact Finset.subset_union_left

lemma fresh : l.e.supp ⊆ l.P.supp := by rw [l.supp]; exact Finset.subset_union_right

lemma old_ray : (unitRow l.i).Ray (color l.e.a) := by rw [← l.hc]; exact .unitRow _

lemma step : l.D.Step := .sq (l.old_ray.sub (.unitRow _))

lemma step_on : l.D.On l.P.supp :=
  ((cols_unitRow (l.old l.hi)).sub (cols_unitRow (l.fresh l.e.a_mem))).sq

lemma step_width : l.D.Width l.P.supp := l.step.width l.step_on

abbrev axis (i : ℕ) : HMat ℕ := HMat.diagId {i}

lemma axis_width {S : Finset ℕ} {i : ℕ} (h : i ∈ S) : (axis i).Width S :=
  (HMat.Width.diagId _).mono (Finset.singleton_subset_iff.mpr h)

def base (u : HMat ℕ) (c : ℚ) : HMat ℕ :=
  u + c • (axis l.e.b - axis l.e.a)

def point (u : HMat ℕ) (c t : ℚ) : HMat ℕ :=
  l.base u c + t • l.D

lemma shift_point (u : HMat ℕ) (c t : ℚ) :
    l.point u c t + l.D = l.point u c (t+1) := by
  rw [point, point, add_smul, one_smul, add_assoc]

lemma width (hu : u ∈ l.F.dom) (c t : ℚ) : (l.point u c t).Width l.P.supp :=
  (((l.based.width hu).mono l.old).add
    (((axis_width (l.fresh l.e.b_mem)).sub (axis_width (l.fresh l.e.a_mem))).rat_smul _)).add
      (l.step_width.rat_smul _)

private def shrink (u : HMat ℕ) (d : ℚ) := u - d • axis l.i

private def test (c d : ℚ) := (d/2-c) • axis l.e.a + c • axis l.e.b

private lemma shrink_mem (hu : u ∈ l.F.dom) (d : ℚ) : l.shrink u d ∈ l.F.dom :=
  l.based.mem ((l.based.width hu).sub ((axis_width l.hi).rat_smul _))

private lemma test_mem (c) {d} (h : 0 < d) : l.test c d ∈ l.E.dom :=
  y.good.tuned_bundle.diag _ (by linarith)

private lemma le_point (u c) {d} (h : 0 < d) (le : d ≤ t) :
    l.shrink u d + l.test c d ≤ l.point u c t := by
  calc
    _ ≤ _ + (d/2) • ((2:ℚ) • unitRow l.i - unitRow l.e.a).sq :=
      le_add_of_nonneg_right (smul_nonneg (by positivity) (QMat.sq_nonneg _))
    _ = l.point u c d := by
      unfold shrink test point base D axis
      rw [sq_sub, sq_sub, sq_rat_smul, rat_smul_cross, sq_unitRow, sq_unitRow]
      module
    _ ≤ _ := add_le_add le_rfl (smul_le_smul_of_nonneg_right le l.step.nonneg)

lemma mem (hu : u ∈ l.F.dom) (c) (ht : 0 < t) : l.point u c t ∈ l.P.dom :=
  l.sound.upper (l.joint.mem (l.shrink_mem hu t) (l.test_mem c ht)) (l.width hu c t)
    (l.le_point u c ht le_rfl)

lemma D_point : l.D = l.point 0 0 1 := by simp [point, base]

lemma cofinal {v} (hv : HMat.On v l.P.supp) :
    ∃ u ∈ l.F.dom, ∃ c t, 0 < t ∧ v ≤ l.point u c t := by
  obtain ⟨c,hc⟩ := exists_rat_gt ‖v‖
  have cp : 0 < c := by exact_mod_cast lt_of_le_of_lt (norm_nonneg _) hc
  let u := c • HMat.diagId l.F.supp + (4*c) • axis l.i
  have tp : 0 < 4*c := by positivity
  refine ⟨u, l.based.mem (((HMat.Width.diagId _).rat_smul _).add ((axis_width l.hi).rat_smul _)),
    c,4*c,tp,?_⟩
  have e : HMat.diagId l.e.supp = axis l.e.a + axis l.e.b := by
    rw [show l.e.supp = {l.e.a} ∪ {l.e.b} by simp [Edge.supp]]
    exact HMat.diagId_union (by simpa using l.e.ne)
  calc
    _ ≤ ‖v‖ • HMat.diagId l.P.supp := hv.le_norm_smul_diagId
    _ ≤ (c:ℝ) • HMat.diagId l.P.supp :=
      smul_le_smul_of_nonneg_right hc.le (HMat.diagId_nonneg _)
    _ = l.shrink u (4*c) + l.test c (4*c) := by
      rw [Rat.cast_smul_eq_qsmul, l.supp, HMat.diagId_union l.disj, e]
      unfold shrink u test
      module
    _ ≤ _ := l.le_point u c tp le_rfl

lemma enter {v} (hv : HMat.Width v l.P.supp) : ∃ n : ℕ, v + n • l.D ∈ l.P.dom := by
  obtain ⟨u,hu,c,t,_,h⟩ := l.cofinal hv.neg.on
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have m := l.mem (l.based.mem (l.based.width hu).neg) (-c) (sub_pos.mpr hn)
  refine ⟨n, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  apply l.sound.upper m (hv.add (l.step_width.rat_smul _))
  calc
    _ = -l.point u c t + (n:ℚ) • l.D := by unfold point base; module
    _ ≤ _ := add_le_add (neg_le.mp h) le_rfl

private lemma ray_val {ν : W.C.Ob → ℝ} (h : y.Y.c.Tuned y.Y.J (fun _ => True) ν)
    (pos : PositiveAt l.F.supp (l.F.extSys y.Y.c ν) 0)
    (hu : u ∈ l.F.dom) (c) (ht : 0 < t) :
    ν (l.P.obj (l.point u c t)) = t * ν (l.F.obj u) := by
  have f := l.based.fine.sound_true
  rw [← l.sound.sound_true.ep_eq h.toAdditiveOn (l.mem hu c ht),
    ← f.ep_eq h.toAdditiveOn hu, ← h.ext_empty f]
  simpa only [Rat.cast_smul_eq_qsmul] using!
    (h.tensorial f).link_ray h.test pos l.disj (cols_unitRow l.hi)
      l.old_ray.tint (l.based.width hu).on c t

lemma ray_r (hu : u ∈ l.F.dom) (c) (ht : 0 < t) : W.r (l.P.obj (l.point u c t)) = t := by
  have h := y.good.tuned_r
  rw [l.ray_val h (h.positive l.based.fine.sound_true
    (fun _ _ => Sheet.Ob.rk_nonneg _) l.based.zero_mem) hu c ht, l.based.r_one hu, mul_one]

lemma ray_d (hu : u ∈ l.F.dom) (c) (ht : 0 < t) :
    W.d (l.P.obj (l.point u c t)) = t * l.F.delta u := by
  rw [l.ray_val y.good.tuned_d (y.good.positive_d l.based.sound
    l.based.zero_mem l.based.neutral) hu c ht, l.based.d_delta hu]

open Filter Topology

lemma ray_semi (hu : u ∈ l.F.dom) (c) (ht : 0 < t) :
    W.Semi (l.P.obj (l.point u c t)) (l.F.delta u) := by
  let X := l.P.obj (l.point u c t)
  have m := l.mem hu c ht
  have b : W.Bundle X := l.sound.all m
  have e : W.d X = l.F.delta u * W.r X := by
    rw [l.ray_r hu c ht, l.ray_d hu c ht, mul_comm]
  refine ⟨b,e,?_⟩
  intro U hU
  change W.Reg X U at hU
  suffices l.F.delta u * (W.r X - OAI.NumberTheory.HeckeWeil.AR.len U) ≤ W.d X - W.deg X U by
    change W.deg X U ≤ _
    linarith
  have lim : Tendsto (fun d => l.F.delta (l.shrink u d)) (𝓝[>] 0) (𝓝 (l.F.delta u)) := by
    apply (l.F.delta.continuous.tendsto u).comp
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Rat.cast_zero, zero_smul, sub_zero, Rat.cast_smul_eq_qsmul] using!
      (tendsto_const_nhds (x := u)).sub ((Rat.continuous_coe_real.tendsto 0).smul_const (axis l.i))
  apply le_of_tendsto (lim.mul_const _)
  filter_upwards [Ioc_mem_nhdsGT ht] with d ⟨hd,le⟩
  have a := l.shrink_mem hu d
  have r := l.test_mem c hd
  refine b.lower_iff.mp (l.sound.slope_lower l.sound.all (l.joint.mem a r) m
    (l.le_point u c hd le) ?_) hU
  rw [l.joint.obj a r, ← l.based.d_delta a]
  have n : W.Neutral (l.E.obj (l.test c d)) := y.Y.neutral ..
  simpa only [add_zero] using ((l.diag.semi a).mul n.semi).lower

end Travel
end OAI.NumberTheory.BSD.RADCOM.C12.Desk
