module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Reading
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

/-! # Reading: basic API up to finite covariance sums -/

public section
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.C10.Reading

variable {D : Type} {L : Type*} {R : Reading D L} {a b : L}

theorem q_quad (H : ∃ Q : HMat D, ∀ x, Q.quad x = (R.h x).deg a) :
    ∀ x, (R.q a).quad x = (R.h x).deg a := Classical.epsilon_spec H

theorem q_eq {Q : HMat D} (H : ∀ x, Q.quad x = (R.h x).deg a) : R.q a = Q :=
  HMat.eq_of_quad fun x => (q_quad ⟨Q, H⟩ x).trans (H x).symm

variable [Lattice L] [OrderBot L] [TopologicalSpace L] {host : L}

namespace Input
variable (g : R.Input host)
include g

theorem ok_bot : R.OK ⊥ := ⟨g.visible_bot, fun x => (g.full x).bot⟩

theorem ok_host : R.OK host := ⟨g.visible_host, fun x => (g.full x).top⟩

theorem ok_le (ha : R.OK a) : a ≤ host := g.visible_le ha.visible

theorem ok_inf (ha : R.OK a) (hb : R.OK b) : R.OK (a ⊓ b) where
  visible := g.visible_inf ha.visible hb.visible
  reg x := (g.full x).inf (ha.reg _) (hb.reg _)

theorem ok_sup (ha : R.OK a) (hb : R.OK b) : R.OK (a ⊔ b) where
  visible := g.visible_sup ha.visible hb.visible
  reg x := (g.full x).sup (ha.reg _) (hb.reg _)

theorem q_bot : R.q ⊥ = 0 := by
  apply q_eq; intro x
  rw [HMat.zero_quad, (g.full x).deg_bot]

theorem q_host : R.q host = 0 := by
  apply q_eq; intro x
  rw [HMat.zero_quad, g.deg_host x]

theorem vdeg_bot (Y) : (R.v Y).deg ⊥ = 0 :=
  show ⟪R.q ⊥, Y⟫ = 0 by rw [g.q_bot, inner_zero_left]

theorem vdeg_host (Y) : (R.v Y).deg host = 0 :=
  show ⟪R.q host, Y⟫ = 0 by rw [g.q_host, inner_zero_left]

end Input

namespace Law
variable (g : R.Law host)
include g

theorem q_nonpos (ha : R.OK a) : R.q a ≤ 0 := by
  intro x
  rw [HMat.zero_quad, g.quadratic ha]
  exact g.deg_nonpos (ha.reg _)

theorem q_supermod (ha : R.OK a) (hb : R.OK b) :
    R.q a + R.q b ≤ R.q (a ⊓ b) + R.q (a ⊔ b) := by
  intro x
  rw [HMat.add_quad, HMat.add_quad, g.quadratic ha, g.quadratic hb,
    g.quadratic (g.ok_inf ha hb), g.quadratic (g.ok_sup ha hb)]
  exact (g.full x).supermod (ha.reg _) (hb.reg _)

theorem vertical_law : R.vertical.Law where
  sup := g.ok_sup
  inf := g.ok_inf
  bot := g.ok_bot
  deg_bot := g.q_bot
  supermod := g.q_supermod

theorem vdeg_cov (ha : R.OK a) (x : QCol D) :
    (R.v x.cov).deg a = (R.h x).deg a :=
  (HMat.inner_cov _ x).trans (g.quadratic ha x)

variable {ι : Type*} (s : Finset ι) (x : ι → QCol D)

theorem vdeg_sum (ha : R.OK a) :
    (R.v (∑ i ∈ s, (x i).cov)).deg a = ∑ i ∈ s, (R.h (x i)).deg a := by
  change ⟪R.q a, _⟫ = _
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ => g.vdeg_cov ha (x i)

theorem vdeg_nonpos_sum (ha : R.OK a) :
    (R.v (∑ i ∈ s, (x i).cov)).deg a ≤ 0 := by
  rw [g.vdeg_sum s x ha]
  exact Finset.sum_nonpos fun _ _ => g.deg_nonpos (ha.reg _)

theorem weak_v_sum : (R.v (∑ i ∈ s, (x i).cov)).Weak where
  sup := g.ok_sup
  inf := g.ok_inf
  bot := g.ok_bot
  deg_bot := g.vdeg_bot _
  supermod {a b} ha hb := by
    rw [g.vdeg_sum s x ha, g.vdeg_sum s x hb,
      g.vdeg_sum s x (g.ok_inf ha hb), g.vdeg_sum s x (g.ok_sup ha hb),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      (g.full (x i)).supermod ((show R.OK a from ha).reg _) ((show R.OK b from hb).reg _)
  bdd := ⟨0, fun _ ha => g.vdeg_nonpos_sum s x ha⟩
  host := ⟨host, fun _ ha => g.ok_le ha⟩
  usc := by
    classical
    have he (J : Finset ι) :
        UpperSemicontinuousOn (fun a => ∑ i ∈ J, (R.h (x i)).deg a) {a | R.OK a} := by
      induction J using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const.continuousOn.upperSemicontinuousOn
      | @insert i J hij ih =>
        simp only [Finset.sum_insert hij]
        exact ((g.full (x i)).weak.usc.mono (fun a (ha : R.OK a) => ha.reg _)).add ih
    intro a ha b hb
    rw [g.vdeg_sum s x ha] at hb
    exact ((he s a ha b hb).and self_mem_nhdsWithin).mono fun _ ⟨hx,h⟩ =>
      (g.vdeg_sum s x h).trans_lt hx

end Law

end OAI.NumberTheory.BSD.RADCOM.C10.Reading
