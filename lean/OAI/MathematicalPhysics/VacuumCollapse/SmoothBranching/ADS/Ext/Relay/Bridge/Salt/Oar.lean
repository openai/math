module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Street
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Path

/-!
# Along an affine fibre in the bridge slab

A few meridian tools along the last coordinate. In particular:

* Motion through launch near the equator.
* Motion along a ruling meets the speed and hot-passage criteria
  needed for divergence routing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith PairLift TrigBox
open Plate (atTime)

open DSL Ultra ZoomCalc Set KSolve
open Silo Stave Stage

open scoped ZoomCalc.Ferry

variable [Zoom]

lemma axial_lifts {A : Set K} (q : KV 4) : LiftsOn (atTime q) A := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact .const _
  · exact .const _
  · exact .const _
  · exact .id

lemma boardwalk [IntegrationTheory] {f df : K → KV 4} {a b : K} (i : Fin 4)
    (lift : LiftsOn f (uIcc a b)) (dif : ∀ u ∈ uIcc a b, HasDifZ f u 1 (df u)) :
    ∃ u ∈ uIcc a b, f b i - f a i = df u i * (b-a) := by
  rcases eq_or_ne a b with rfl|h
  · exact ⟨a, left_mem_uIcc, by karith⟩
  wlog hab : a < b generalizing a b
  · rw [uIcc_comm] at lift dif ⊢
    obtain ⟨u, hu, e⟩ := this lift dif (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hab) (Ne.symm h))
    exact ⟨u, hu, by karith [e]⟩
  rw [uIcc_of_le hab.le] at lift dif ⊢
  obtain ⟨u, hu, e⟩ := mean_valueZ hab (lift.apply i) (f' := fun u => df u i)
    (fun u hu => (dif u (Ioo_subset_Icc_self hu)).apply i)
  exact ⟨u, Ioo_subset_Icc_self hu, e⟩

lemma chained {x y a b : K} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

abbrev oar (m : KV 4 → KV 4) (q : KV 4) := Plate.heading m q

structure Kinetic (σ : K) (x v : KV 4) : Prop where
  y : |x 3| ≤ 0.967
  r : |x 2| ≤ 8
  vy : σ * v 3 ∈ Icc 0.2 2
  vy' : |x 3| ≤ 0.01 → 0.8 ≤ σ * v 3
  vt : |v 0| ≤ 6
  vz : |v 1| ≤ 3
  vr : |v 2| ≤ 51

def sea (s : K) := s ∈ Ioc 0 0.01

variable {s : K}

lemma sea.bound (h : sea s) : |s| ≤ 0.01 := by rw [abs_of_pos h.1]; exact h.2

namespace Kinetic
open scoped RealLinear
variable {σ : K} {x v : KV 4} (h : Kinetic σ x v)
include h

lemma pace (sg : |σ| = 1) : |v 3| ∈ Icc 0.2 2 := by
  rw [← one_mul |v 3|, ← sg, ← abs_mul, abs_of_nonneg (show 0 ≤ σ * v 3 by karith [h.vy.1])]
  exact h.vy

lemma ring (hs : sea s) : 3 + s*x 2 ∈ Icc 2 4 := by
  obtain ⟨a, b⟩ := abs_le.mp (chained hs.bound h.r)
  constructor
  · karith [a]
  · karith [b]

lemma paddle [GenericTheory] (sg : |σ| = 1) (hs : sea s) (i : Fin 4) :
    |tangent s x v i| ≤ 100 := by
  have b : |3 + s*x 2| ≤ 4 :=
    abs_le.mpr ⟨le_trans (by karith) (h.ring hs).1, (h.ring hs).2⟩
  have c : Cart.size (bodily s v) ≤ 6 := by
    refine Cart.size_le_iff.mpr ⟨by karith, ?_⟩
    rintro ⟨j, k⟩
    fin_cases j
    · exact h.vt
    · exact h.vz.trans (by karith)
    · exact (chained hs.bound h.vr).trans (by karith)
    · exact (h.pace sg).2.trans (by karith)
  rw [← Cart.size_k]
  refine (BigZ.size_apply_le ..).trans ((tangent_size b v).trans ?_)
  karith [c]

lemma blister {δ : K} (hs : sea s) (p : Canals.Hot δ (cart s x)) :
    |x 3| ≤ 2 * K.sqrt δ := by
  have e {y : K} (hy : |y| < 0.97) : |y| ≤ 2 * |K.sin y| := by
    revert hy
    ferry [y]
    intro y hy
    have a : |y| ≤ Real.pi / 2 := by rlinear [hy, Real.two_le_pi]
    have b : (0.5:ℝ) ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by rlinear [Real.pi_le_four])
    karith [Real.mul_abs_le_abs_sin a, b * abs_nonneg y]
  have c : 2 ≤ |3+s*x 2| := (h.ring hs).1.trans (le_abs_self _)
  calc
    _ ≤ 2 * |K.sin (x 3)| := e (by karith [h.y])
    _ ≤ |(3+s*x 2)*K.sin (x 3)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right c (abs_nonneg _)
    _ = |cart s x 3| := rfl
    _ ≤ _ := (le_add_of_nonneg_left (abs_nonneg _)).trans p

end Kinetic

variable {f : Plate} {σ ε : K} {m : KV 4 → KV 4} (h : f.Shape σ ε m)
variable {q : KV 4} {a b : K}

lemma slab_axial (ha : atTime q a ∈ f.slab 0) (hb : atTime q b ∈ f.slab 0)
    {t : K} (ht : t ∈ uIcc a b) : atTime q t ∈ f.slab 0 := by
  refine ⟨ha.1, abs_le.mpr ?_⟩
  have e := abs_le.mp ha.2
  have d := abs_le.mp hb.2
  rcases mem_uIcc.mp ht with z|z
  · exact ⟨e.1.trans (by gcongr; exact z.1), le_trans (by gcongr; exact z.2) d.2⟩
  · exact ⟨d.1.trans (by gcongr; exact z.1), le_trans (by gcongr; exact z.2) e.2⟩

include h

omit h in
private lemma pace_near (ready : f.Ready) {y : K} (hy : |y| ≤ 0.01) :
    lapRateK (K.real f.pitch) y ≤ 1.2 := by
  have box : |y| < 0.97 := by karith [hy]
  suffices |y| < 0.02 → lapRateK (K.real f.pitch) y ≤ 1.2 from this (by karith [hy])
  ferry [y] via [Plate.Ready.rate_reads]
  · intro y hy
    unfold lapRate
    trigbox [abs_le.mp hy.le, ready.pitch]
  all_goals assumption

lemma kinetic (hq : q ∈ f.slab 0) : Kinetic σ (m q) (oar m q) := by
  have l : f.Line σ ε q (m q) (oar m q) := h.line hq
  have v := h.view hq
  refine ⟨(h.pos hq).latitude, h.ready.radiusBox v.lat v.label, l.pace, ?_, ?_, ?_, ?_⟩
  · intro near
    have n := pace_near h.ready (show |σ * m q 3| ≤ 0.01 by
      rw [abs_mul, l.sign, one_mul]; exact near)
    have err : |lapRateK (K.real f.pitch) (σ*m q 3) * (σ*oar m q 3) - 1| ≤ ε :=
      (h.rate (v := Plate.forwardV) hq (by
        apply Plate.four
        · exact show |(0:K)| ≤ 1 by simp
        · exact show |(0:K)| ≤ 1 by simp
        · exact show |(0:K)| ≤ 1 by simp
        · exact show |(1:K)| ≤ 1 by simp)).near (by decide : (3 : Fin 4) ≠ 1)
    pairlift [n, err, h.tiny.2, l.pace.1]
  · have root : |σ * K.sqrt 27| ≤ 5.3 := by
      rw [abs_mul, l.sign, one_mul]
      ksolve []
    pairlift [root, l.time, h.tiny.2]
  · have p : |σ * K.real f.pitch / (K.cos (m q 3))^2| ≤ 2 := by
      have t := (h.ready.cos_gap (h.latitude hq)).1
      rw [abs_div, abs_mul, l.sign, one_mul, abs_of_nonneg (sq_nonneg (K.cos (m q 3))), div_le_iff₀]
      · pairlift [h.ready.pitchK.1, h.ready.pitchK.2, t]
      · pairlift [t]
    pairlift [p, l.pitch, h.tiny.2]
  · have w := h.ready.speedBox v.lat v.label
    have y : |σ*oar m q 3| ≤ 2 := abs_le.mpr ⟨le_trans (by karith) l.pace.1, l.pace.2⟩
    pairlift [chained w y, l.slope, h.tiny.2]

lemma polar [AxK.Theory] (s : K) :
    LiftsOn (fun q => cart s (m q)) (f.slab 0) :=
  (cart_lifts s).comp h.lifts (Set.mapsTo_univ ..)

variable [ArcTheory] [IntegrationTheory]

lemma slide (ha : atTime q a ∈ f.slab 0) (hb : atTime q b ∈ f.slab 0)
    (i : Fin 4) :
    ∃ u ∈ uIcc a b,
      |m (atTime q b) i - m (atTime q a) i| = |oar m (atTime q u) i| * |b-a| := by
  obtain ⟨u, hu, e⟩ := boardwalk i
    (h.lifts.comp (axial_lifts q) (fun _ ht => slab_axial ha hb ht))
    (fun _ ht => h.track_dif (slab_axial ha hb ht))
  exact ⟨u, hu, (congrArg abs e).trans (abs_mul ..)⟩

/-- Near equatorial launch, measure longitudinal and temporal
displacements by latitude. -/
lemma axial_small (h₀ : atTime q 0 ∈ f.slab 0) (ha : atTime q a ∈ f.slab 0)
    (e₀ : m (atTime q 0) = atTime q 0)
    (n : |a| ≤ 0.001) :
    let x := m (atTime q a)
    |q 0 - x 0| ≤ 10 * |x 3| ∧ |q 1 - x 1| ≤ 10 * |x 3| := by
  dsimp only
  have rural {u : K} (hu : u ∈ uIcc 0 a) :
      |m (atTime q u) 3| ≤ 0.01 := by
    have l := slab_axial h₀ ha hu
    obtain ⟨t, ht, e⟩ := slide h h₀ l 3
    rw [e₀, show atTime q 0 3 = 0 from rfl, sub_zero, sub_zero] at e
    have g := (kinetic h (slab_axial h₀ l ht)).pace h.sign_abs
    have v : |u| ≤ 0.001 :=
      abs_le.mpr (uIcc_subset_Icc ⟨by karith, by karith⟩ (abs_le.mp n) hu)
    rw [e]
    exact (mul_le_mul g.2 v (abs_nonneg _) (by karith)).trans (by karith)
  have bill : 0.8 * |a| ≤ |m (atTime q a) 3| := by
    obtain ⟨u, hu, e⟩ := slide h h₀ ha 3
    rw [e₀, show atTime q 0 3 = 0 from rfl, sub_zero, sub_zero] at e
    have g := (kinetic h (slab_axial h₀ ha hu)).vy' (rural hu)
    rw [e]
    refine mul_le_mul_of_nonneg_right (g.trans ?_) (abs_nonneg _)
    rw [← one_mul |oar _ _ _|, ← h.sign_abs, ← abs_mul]
    exact le_abs_self _
  have aux (i) (bound : ∀ t ∈ uIcc 0 a, |oar m (atTime q t) i| ≤ 8) :
      |atTime q 0 i - m (atTime q a) i| ≤ 10 * |m (atTime q a) 3| := by
    obtain ⟨u, hu, e⟩ := slide h h₀ ha i
    rw [e₀, sub_zero] at e
    rw [abs_sub_comm, e]
    karith [bill, bound u hu * abs_nonneg a]
  exact ⟨aux 0 (fun _ ht => (kinetic h (slab_axial h₀ ha ht)).vt.trans (by karith)),
    aux 1 (fun _ ht => (kinetic h (slab_axial h₀ ha ht)).vz.trans (by karith))⟩

omit h [IntegrationTheory] [ArcTheory] in
private lemma quarter {δ : K} (hd : δ < 0.06) :
    2 * K.sqrt δ ≤ K.sqrt (K.sqrt δ) := by
  revert hd
  ferry [δ]
  intro δ hd
  apply Real.le_sqrt_of_sq_le
  have l : Real.sqrt δ ≤ 1/4 :=
    (Real.sqrt_le_iff.mpr ⟨by karith, by karith [hd]⟩)
  karith [l * Real.sqrt_nonneg δ]

lemma cruise [AxK.Theory] [GenericTheory] {δ : K} (hd : δ < 0.06) (hs : sea s)
    (ha : atTime q a ∈ f.slab 0) (hb : atTime q b ∈ f.slab 0) :
    Jetty.Cruise δ (fun t => cart s (m (atTime q t))) a b := by
  have f {u} (hu : u ∈ Icc a b) := slab_axial ha hb (Icc_subset_uIcc hu)
  refine ⟨(polar h s).comp (axial_lifts q) (fun _ => f),
    100, by karith, ?_, ?_, ?_⟩
  · have c := (abs_le.mp ha.2).1
    have d := (abs_le.mp hb.2).2
    rw [show atTime q a 3 = a from rfl] at c
    rw [show atTime q b 3 = b from rfl] at d
    karith [c, d]
  · intro v hv u hu
    rw [Cart.size_le_iff]
    refine ⟨by karith [abs_nonneg (v-u)], ?_⟩
    rintro ⟨i, j⟩
    change |cart s (m (atTime q v)) i - cart s (m (atTime q u)) i| ≤ _
    have g {t} (ht : t ∈ uIcc u v) := slab_axial (f hu) (f hv) ht
    obtain ⟨t, ht, e⟩ := boardwalk i
      ((polar h s).comp (axial_lifts q) (fun _ => g))
      (fun _ hw => cart_speed (h.track_dif (g hw)) s)
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right ((kinetic h (g ht)).paddle h.sign_abs hs i) (abs_nonneg _)
  · refine ⟨0, fun u hu v hv _ _ hu' hv' => ?_⟩
    obtain ⟨t, ht, e⟩ := slide h (f hu) (f hv) 3
    have z : 0.2 * |v-u| ≤ 4 * K.sqrt δ := by
      have k := ((kinetic h (slab_axial (f hu) (f hv) ht)).pace h.sign_abs).1
      refine (mul_le_mul_of_nonneg_right k (abs_nonneg _)).trans ?_
      rw [← e]
      refine (abs_sub ..).trans ?_
      karith [(kinetic h (f hv)).blister hs hv', (kinetic h (f hu)).blister hs hu']
    karith [z, le_abs_self (v-u), quarter hd]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt
