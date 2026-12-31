module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Screen.Current
public import OAI.NumberTheory.Langlands.BlochKato.SR.Decal
public import OAI.NumberTheory.Langlands.BlochKato.SR.Transport
import OAI.NumberTheory.Langlands.BlochKato.AssaySplit
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Probe-plan valuation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Stakes

variable (s : Stakes)

lemma le_force : s.C ≤ s.force :=
  (stakeW.zero s.C).symm.trans_le
    (Finset.single_le_sum (fun j _ => (stakeW.pos s.cpos j).le) (by simp))

lemma force_pos : 0 < s.force := s.cpos.trans_le s.le_force

lemma force_le : s.force ≤ s.d * s.P :=
  (stakeW.sum_le s.cpos _).trans
    ((mul_le_mul_of_nonneg_right (by norm_num) (stakeW.pos s.cpos _).le).trans s.k_le)

def fill := s.force / (s.d * s.P)

lemma fill_force : s.fill * (s.d * s.P) = s.force :=
  div_mul_cancel₀ _ s.dP_pos.ne'

lemma fill_pos : 0 < s.fill := div_pos s.force_pos s.dP_pos

lemma fill_le : s.fill ≤ 1 := (div_le_one s.dP_pos).mpr s.force_le

@[instance_reducible] def coin : Lottery where
  ι := Bool
  w k := if k then s.fill else 1 - s.fill
  nonneg := fun | true => s.fill_pos.le | false => sub_nonneg.mpr s.fill_le
  mass := by simp

lemma coin_avg (f : Bool → ℝ) (h : f false = 0) :
    s.coin.avg f = s.fill * f true := by simp [Lottery.avg,coin,h]

lemma share {z : ℝ} {f : ℕ → ℝ}
    (h : ∀ j, s.force * f j ≤ z) :
    ∑ j ∈ Finset.range (s.K+1), stakeW s.C j * f j ≤ z := by
  rw [← mul_le_mul_iff_right₀ s.force_pos,Finset.mul_sum]
  conv_rhs => rw [force,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h j) (stakeW.pos s.cpos _).le

lemma dilute {x z : ℝ} (h : s.d * s.P * x ≤ z) (hz : 0 ≤ z) :
    s.force * x ≤ z := by
  rw [← s.fill_force, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h s.fill_pos.le).trans (mul_le_of_le_one_left hz s.fill_le)

end Stakes

namespace Venue
variable (A : Venue T) (v : Bool → T.Vial i X) (q : T.Rig i X)

@[instance_reducible] def dip : Outline T :=
  ⟨A,false,fun _ => A.s.coin,Unit,(),0⟩

def dipper : Decal A.dip i (X.prod (T.tile i)).lab where
  axis o (k : Bool) := if k then A.dose (v o) else 0
  leg _ := 0

abbrev sip := (A.dipper v).set (T.extend i (T.tile i).lab q)

namespace Good

variable {A} (h : A.Good)
include h

theorem dipper : (A.dipper v).OK where
  outline := ⟨h,fun _ => le_rfl, fun _ => zero_short, fun _ _ ne => (ne rfl).elim⟩
  axis _ := fun
    | true,l => (h.dose _ l).good
    | false,_ => Tone.good_zero
  leg _ _ := Tone.good_zero

theorem dip_fire (o) (x) (z) :
    (A.dipper v).fire o (x ⊗ₑ z) = A.s.force * A.probe o (v o) x z := by
  have k : A.axis o i 0 (x ⊗ₑ z) = 0 := by
    simp [axis, ((h.sound o i).toCoreLaw.axis false A.p).zero_right]
  have g : T.relative false i o 0 0 (x ⊗ₑ z) = 0 := by
    simp only [Screen.relative,(h.sound false i).toCoreLaw.rel.zero_right,
      Pi.zero_apply,smul_zero,mul_zero,integral_zero]
  unfold Decal.fire
  change (∑ _ : Unit, T.relative false i o 0 0 (x ⊗ₑ z)) + A.s.coin.avg (fun k : Bool =>
      A.s.P * A.axis (false ^^ o) i (if k then A.dose (v o) else 0) (x ⊗ₑ z)) = _
  rw [g,Finset.sum_const_zero,zero_add,Bool.false_xor,A.s.coin_avg]
  · rw [ite_eq_left rfl, probe, ← A.s.fill_force]
    field_simp [A.s.dpos.ne']
  · simp only [Bool.false_eq_true,↓reduceIte,k,mul_zero]

theorem sip (o) {x z}
    (hx : x ∈ ((T.plain i q).side o).dom)
    (hz : z ∈ ((T.cold i (T.tile i).lab).side o).dom) :
    x ⊗ₑ z ∈ (((T.E i).obj (A.sip v q)).side o).dom ∧
      ((T.E i).obj (A.sip v q)).side o (x ⊗ₑ z) =
        (T.plain i q).side o x + (T.cold i _).side o z + A.s.force * A.probe o (v o) x z := by
  obtain ⟨m,e⟩ := h.toRunning.plain_tens q o hx hz
  rw [Screen.plain_dom] at m
  refine ⟨by rw [Engine.obj_side_dom]; exact m, ?_⟩
  rw [← h.dip_fire, ← e]
  exact (h.dipper v).obj _ _ _

end Good
end Venue
end OAI.NumberTheory.Langlands.BlochKato.SR
