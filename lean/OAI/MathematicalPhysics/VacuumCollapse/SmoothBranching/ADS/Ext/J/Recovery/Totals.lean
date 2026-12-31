module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Pod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadCane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Physical evaluation

At recovery (ADS, `jbelt`) we have tuned amplitudes and speeds in a set
of equations built from formal series. To prove that we really get
vacuum through the required accuracy we have to consider the actual
fields in the chamber, summing over both degrees and frequencies and
realizing a specific modulation.

This file defines the evaluation operations and gives elementary algebra.
A further element in the proof, shared here, is a pair of wing cutoffs:
they retain the hard waves and are also used in the Ward current measurements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

/-- Physical modulation: integrate the velocity in the temporal
coordinate of the plane frame. -/
def plume (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave) (X : K4) :=
  KC.phase (v.phase s m.word (s.frame.t X))

section

variable (s : Stage) (b : Book) (cap : ℕ)
variable {V σ : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Finite σ]

/-- Sum over the ink and frequency-offset tables. -/
def total (f : Ink b.Wave → Beat → V) : V :=
  ∫ᶻ m, (∫ᶻ i, f m i ∂s.beats) ∂Ink.countZ b.Wave cap

/-- Sum over all three indices. -/
def sweep (f : MI σ → Ink b.Wave → Beat → V) : V :=
  ∑ d ∈ MI.cap cap, total s b cap (f d)

variable {b}

/-- Physical field from one degree. -/
def hoist [SMul KC V] (v : Speed b) (f : Ink b.Wave → Beat → K4 → V) (X : K4) : V :=
  total s b cap (fun m i => plume s v m X • f m i X)

/-- Physical field, to degree `cap`. -/
def send [SMul KC V] (v : Speed b) (f : MI σ → Ink b.Wave → Beat → K4 → V) (X : K4) : V :=
  ∑ d ∈ MI.cap cap, hoist s cap v (f d) X

theorem send_eq_sweep [SMul KC V] (v : Speed b) (f : MI σ → Ink b.Wave → Beat → K4 → V) (X : K4) :
    send s cap v f X = sweep s b cap (fun d m i => plume s v m X • f d m i X) :=
  rfl

variable {s cap}

theorem total_congr {f g : Ink b.Wave → Beat → V}
    (h : ∀ m : Ink b.Wave, m.card ≤ cap → ∀ i ∈ s.beats.set, f m i = g m i) :
    total s b cap f = total s b cap g :=
  integralZ_congr fun m hm => integralZ_congr' (h m hm)

theorem sweep_congr {f g : MI σ → Ink b.Wave → Beat → V}
    (h : ∀ d : MI σ, d.size ≤ cap →
      ∀ m : Ink b.Wave, m.card ≤ cap → ∀ i ∈ s.beats.set, f d m i = g d m i) :
    sweep s b cap f = sweep s b cap g :=
  Finset.sum_congr rfl fun d hd => total_congr (h d (MI.mem_cap.mp hd))

variable [SMul KC V] {v : Speed b} {X : K4}

theorem hoist_congr {f g : Ink b.Wave → Beat → K4 → V}
    (h : ∀ m : Ink b.Wave, m.card ≤ cap → ∀ i ∈ s.beats.set, f m i X = g m i X) :
    hoist s cap v f X = hoist s cap v g X :=
  total_congr fun m hm i hi => congrArg (_ • ·) (h m hm i hi)

theorem send_congr {f g : MI σ → Ink b.Wave → Beat → K4 → V}
    (h : ∀ d : MI σ, d.size ≤ cap →
      ∀ m : Ink b.Wave, m.card ≤ cap → ∀ i ∈ s.beats.set, f d m i X = g d m i X) :
    send s cap v f X = send s cap v g X :=
  Finset.sum_congr rfl fun d hd => hoist_congr (h d (MI.mem_cap.mp hd))

end

/-! ## Linearity -/

section

variable (s : Stage) (b : Book) (cap : ℕ) {V W σ : Type}
  [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W]
  [Finite σ]

section

@[simp]
theorem total_zero :
    total s b cap (fun _ _ => (0 : V)) = 0 := by
  simp only [total, integralZ_zero]

variable (f g : Ink b.Wave → Beat → V)

theorem total_add :
    total s b cap (fun m i => f m i + g m i) = total s b cap f + total s b cap g := by
  simp only [total, integralZ_add]

theorem total_neg :
    total s b cap (fun m i => -(f m i)) = -(total s b cap f) := by
  simp only [total, integralZ_neg]

theorem total_sub :
    total s b cap (fun m i => f m i - g m i) = total s b cap f - total s b cap g := by
  simp only [total, integralZ_sub]

theorem map_total (L : V →ₗ[K] W) :
    L (total s b cap f) = total s b cap (fun m i => L (f m i)) := by
  simp only [total, map_integralZ]

theorem total_smul {R : Type} [Monoid R] [DistribMulAction R V]
    [SMulCommClass K R V] (r : R) :
    total s b cap (fun m i => r • f m i) = r • total s b cap f := by
  simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
    (map_total s b cap f (r • (LinearMap.id : V →ₗ[K] V))).symm

end

section

@[simp]
theorem sweep_zero :
    sweep s b cap (fun (_ : MI σ) _ _ => (0 : V)) = 0 := by
  simp only [sweep, total_zero, Finset.sum_const_zero]

variable (f g : MI σ → Ink b.Wave → Beat → V)

theorem sweep_add :
    sweep s b cap (fun d m i => f d m i + g d m i) = sweep s b cap f + sweep s b cap g := by
  simp only [sweep, total_add, Finset.sum_add_distrib]

theorem sweep_neg :
    sweep s b cap (fun d m i => -(f d m i)) = -(sweep s b cap f) := by
  simp only [sweep, total_neg, Finset.sum_neg_distrib]

theorem sweep_sub :
    sweep s b cap (fun d m i => f d m i - g d m i) = sweep s b cap f - sweep s b cap g := by
  simp only [sweep, total_sub, Finset.sum_sub_distrib]

theorem map_sweep (L : V →ₗ[K] W) :
    L (sweep s b cap f) = sweep s b cap (fun d m i => L (f d m i)) := by
  simp only [sweep, map_sum, map_total]

theorem sweep_smul {R : Type} [Monoid R] [DistribMulAction R V]
    [SMulCommClass K R V] (r : R) :
    sweep s b cap (fun d m i => r • f d m i) = r • sweep s b cap f := by
  simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
    (map_sweep s b cap f (r • (LinearMap.id : V →ₗ[K] V))).symm

end

variable {b} (v : Speed b) (X : K4) [Module KC V]

section

@[simp]
theorem hoist_zero :
    hoist s cap v (fun _ _ _ => (0 : V)) X = 0 := by
  simp only [hoist, smul_zero, total_zero]

variable (f g : Ink b.Wave → Beat → K4 → V)

theorem hoist_add :
    hoist s cap v (fun m i X => f m i X + g m i X) X = hoist s cap v f X + hoist s cap v g X := by
  simp only [hoist, smul_add, total_add]

theorem hoist_neg :
    hoist s cap v (fun m i X => -(f m i X)) X = -(hoist s cap v f X) := by
  simp only [hoist, smul_neg, total_neg]

theorem hoist_sub :
    hoist s cap v (fun m i X => f m i X - g m i X) X = hoist s cap v f X - hoist s cap v g X := by
  simp only [hoist, smul_sub, total_sub]

variable [IsScalarTower K KC V] [Module KC W] [IsScalarTower K KC W]

theorem map_hoist (L : V →ₗ[KC] W) :
    L (hoist s cap v f X) = hoist s cap v (fun m i X => L (f m i X)) X := by
  change (L.restrictScalars K) _ = _
  rw [hoist, map_total]
  simp only [LinearMap.restrictScalars_apply, map_smul, hoist]

theorem hoist_smul {R : Type} [Monoid R] [DistribMulAction R V]
    [SMulCommClass KC R V] (r : R) :
    hoist s cap v (fun m i X => r • f m i X) X = r • hoist s cap v f X := by
  simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
    (map_hoist s cap v X f (r • (LinearMap.id : V →ₗ[KC] V))).symm

end

section

@[simp]
theorem send_zero :
    send s cap v (fun (_ : MI σ) _ _ _ => (0 : V)) X = 0 := by
  simp only [send, hoist_zero, Finset.sum_const_zero]

variable (f g : MI σ → Ink b.Wave → Beat → K4 → V)

theorem send_add :
    send s cap v (fun d m i X => f d m i X + g d m i X) X = send s cap v f X + send s cap v g X := by
  simp only [send, hoist_add, Finset.sum_add_distrib]

theorem send_neg :
    send s cap v (fun d m i X => -(f d m i X)) X = -(send s cap v f X) := by
  simp only [send, hoist_neg, Finset.sum_neg_distrib]

theorem send_sub :
    send s cap v (fun d m i X => f d m i X - g d m i X) X = send s cap v f X - send s cap v g X := by
  simp only [send, hoist_sub, Finset.sum_sub_distrib]

variable [IsScalarTower K KC V] [Module KC W] [IsScalarTower K KC W]

theorem map_send (L : V →ₗ[KC] W) :
    L (send s cap v f X) = send s cap v (fun d m i X => L (f d m i X)) X := by
  simp only [send, map_sum, map_hoist]

theorem send_smul {R : Type} [Monoid R] [DistribMulAction R V]
    [SMulCommClass KC R V] (r : R) :
    send s cap v (fun d m i X => r • f d m i X) X = r • send s cap v f X := by
  simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
    (map_send s cap v X f (r • (LinearMap.id : V →ₗ[KC] V))).symm

end

end

/-! ## Wing cutoffs -/

section

/-- A cutoff on one side, entering just after the middle of the
belt and exiting out in the overlap with softer scales. -/
def wing (s : Stage) (e : ℤˣ) (x : K) : K :=
  K.smoothTransition (mon s.bandN * ((e : ℤ) * x) - 1) *
  K.smoothTransition (2 - mon s.pitchR * ((e : ℤ) * x))

variable {s : Stage} {e : ℤˣ} {x : K}

theorem wing_bounds (h : wing s e x ≠ 0) :
    mon (-s.bandN) < (e : ℤ) * x ∧ (e : ℤ) * x < 2 * mon (-s.pitchR) := by
  rw [mon_neg, mon_neg]
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  constructor
  · rw [inv_lt_iff_one_lt_mul₀ (mon_pos _), mul_comm]
    exact lt_of_not_ge fun h' => h₁ (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h'))
  · rw [mul_comm 2, lt_inv_mul_iff₀ (mon_pos _)]
    exact lt_of_not_ge fun h' => h₂ (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h'))

theorem wing_zero (h : (e : ℤ) * x ≤ 0) : wing s e x = 0 :=
  not_ne_iff.mp fun g => h.not_gt ((mon_pos _).trans (wing_bounds g).1)

theorem wing_one (lo : 2 * mon (-s.bandN) ≤ (e : ℤ) * x)
    (hi : (e : ℤ) * x ≤ mon (-s.pitchR)) : wing s e x = 1 := by
  rw [mon_neg, mul_comm 2, inv_mul_le_iff₀ (mon_pos _)] at lo
  rw [mon_neg, ← mul_one ((mon _)⁻¹), le_inv_mul_iff₀ (mon_pos _)] at hi
  rw [wing, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, one_mul]
  · rwa [le_sub_comm, show (2 : K)-1 = 1 by norm_num]
  · rwa [le_sub_iff_add_le, one_add_one_eq_two]

variable (s e)

theorem price_wing (x) : Price 0 (wing s e x) := by
  unfold wing
  simpa only [add_zero] using (Price.smoothTransition _).mul (Price.smoothTransition _)

theorem lifts_wing : Lifts (wing s e) :=
  (((LiftsOn.const _).mul ((LiftsOn.const _).mul LiftsOn.id)).sub
    (LiftsOn.const _)).smoothTransition.mul
  ((LiftsOn.const _).sub ((LiftsOn.const _).mul ((LiftsOn.const _).mul LiftsOn.id))).smoothTransition

theorem uniform_wing [ElemTheory] : UniformZ 0 (wing s e) := by
  refine ⟨lifts_wing s e, fun x => ?_⟩
  have we : 0 ≤ s.weight := s.weight_pos.le
  have fb : 0 ≤ s.bandN := mul_nonneg we (inv_nonneg.mpr (Nat.cast_nonneg _))
  have fp : 0 ≤ s.pitchR := mul_nonneg we (mul_nonneg (inv_nonneg.mpr
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have shift (a : ℝ) (ha : 0 ≤ a) (y : K) (hy : y ∈ disc 0 x) :
      High 0 (mon a * ((e : ℤ) * y) - mon a * ((e : ℤ) * x)) := by
    rw [← mul_sub, ← mul_sub]
    simpa only [add_zero] using
      ((Price.mon _).mono ha).mul_high ((Price.intCast _).mul_high hy)
  refine Hol.mul ?_ ?_
  · refine (hol_smoothTransition (mon s.bandN * ((e : ℤ) * x) - 1)).comp
      (((Hol.const _).mul ((Hol.const _).mul Hol.id)).sub (Hol.const _)) ?_
    intro y hy
    simpa only [mem_disc, sub_sub_sub_cancel_right] using shift _ fb y hy
  · refine (hol_smoothTransition (2 - mon s.pitchR * ((e : ℤ) * x))).comp
      ((Hol.const _).sub ((Hol.const _).mul ((Hol.const _).mul Hol.id))) ?_
    intro y hy
    simpa only [mem_disc, sub_sub_sub_cancel_left, neg_sub] using (shift _ fp y hy).neg

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery
