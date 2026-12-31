module

public import Mathlib.Analysis.Normed.Operator.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecificLimits.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A two-ended maximum estimate

Weighted maximum estimate for the hyperbolic variables of the pin
(Ao1.3–Ao1.5). Avoids splittings: by compactness, absence of entire bounded
linear orbits gives a coercive estimate in sup norm. A slowly varying
forcing and exponential weights then give a pointwise estimate with
endpoint corrections.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Estimate

set_option autoImplicit false

open scoped RealArith

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : E →L[ℝ] E)

/-- No nonzero bounded entire orbit. -/
@[expose] public def Hyperbolic : Prop :=
  ∀ u : ℤ → E, (∀ i, u (i+1) = A (u i)) → (∀ i, ‖u i‖ ≤ 1) → u = 0

def Coercive (δ : ℝ) : Prop :=
  ∀ u : ℤ → E, (∀ i, ‖u i‖ ≤ 1) → (∀ i, ‖u (i+1) - A (u i)‖ ≤ δ) → ‖u 0‖ < 1

lemma coercive [ProperSpace E] (ha : Hyperbolic A) :
    ∃ δ ∈ Ioc 0 1, Coercive A δ := by
  by_contra! h
  unfold Coercive at h
  push Not at h
  let d (n : ℕ) : ℝ := 1/(n+1 : ℝ)
  have hd (n) : d n ∈ Ioc 0 1 :=
    ⟨by unfold d; positivity, (div_le_one (by positivity)).2 (by simp)⟩
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu he h0 using fun n => h (d n) (hd n)
  have hc : IsCompact {v : ℤ → E | ∀ i, ‖v i‖ ≤ 1} := by
    apply isCompact_pi_infinite (s := fun _ => {x : E | ‖x‖ ≤ 1})
    intro
    have H : {x : E | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by
      ext; simp [Metric.mem_closedBall]
    rw [H]; exact isCompact_closedBall _ _
  obtain ⟨v, hv, φ, hφ, hl⟩ := hc.tendsto_subseq (x := u) hu
  rw [tendsto_pi_nhds] at hl
  have hpeak : 1 ≤ ‖v 0‖ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hl 0).norm (fun _ => h0 _)
  have horb (i) : v (i+1) = A (v i) := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    exact le_of_tendsto_of_tendsto'
      ((hl (i+1)).sub (A.continuous.continuousAt.tendsto.comp (hl i))).norm
      (hd0.comp hφ.tendsto_atTop) (fun n => he (φ n) i)
  norm_num [ha v horb hv] at hpeak

variable {A} {δ M : ℝ} {a b j : ℕ}

/-- Zero-extension and rescaling. -/
lemma interval (ha : Coercive A δ) (v : ℕ → E) (hj : j ∈ Icc a b)
    (hd : 0 ≤ δ) (hm : 0 < M)
    (hv : ∀ i ∈ Icc a b, ‖v i‖ ≤ M)
    (he : ∀ i ∈ Ico a b, ‖v i - A (v (i+1))‖ ≤ δ*M)
    (hl : ‖A (v a)‖ ≤ δ*M) (hr : ‖v b‖ ≤ δ*M) :
    ‖v j‖ < M := by
  classical
  let k (i : ℤ) := (j:ℤ) - i
  let u (i : ℤ) := if a ≤ k i ∧ k i ≤ b then v (k i).toNat else 0
  have hu0 : u 0 = v j := by
    simp [u, k, hj.1, hj.2]
  have hub (i) : ‖u i‖ ≤ M := by
    unfold u
    split
    · exact hv _ ⟨by omega, by omega⟩
    · rw [norm_zero]; exact hm.le
  have hue (i) : ‖u (i+1) - A (u i)‖ ≤ δ*M := by
    have h : k (i+1) + 1 = k i := by unfold k; omega
    unfold u
    split <;> split
    · rw [show (k i).toNat = (k (i+1)).toNat + 1 by omega]
      exact he _ ⟨by omega, by omega⟩
    · rw [show (k (i+1)).toNat = b by omega, map_zero, sub_zero]
      exact hr
    · rw [show (k i).toNat = a by omega, zero_sub, norm_neg]
      exact hl
    · rw [map_zero, sub_zero, norm_zero]
      exact mul_nonneg hd hm.le
  suffices hs : ‖M⁻¹ • u 0‖ < 1 by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hm, mul_one, hu0] at hs
    exact hs
  apply ha (fun i => M⁻¹ • u i)
  · intro i
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hm, mul_one]
    exact hub _
  · intro i
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hm, mul_comm]
    exact hue _

/-- Endpoint correction. -/
@[expose] public noncomputable def edge (r : ℝ) (a b i : ℕ) : ℝ :=
  r^(i-a) + r^(b-i)

/-- The finite-interval weighted maximum estimate. Time runs
from `b` to `a` as in the pin depth coordinates. -/
@[expose] public def Maximum (A : E →L[ℝ] E) (C ε r : ℝ) : Prop :=
  ∀ (a b : ℕ) (v : ℕ → E) (y : ℕ → ℝ),
    ‖A (v a)‖ ≤ 1 →
    ‖v b‖ ≤ 1 →
    (∀ i ∈ Icc a b, 0 ≤ y i) →
    (∀ i ∈ Ico a b, ‖v i - A (v (i+1))‖ ≤ y (i+1) + ε*‖v (i+1)‖) →
    (∀ i ∈ Ico a b, |y i - y (i+1)| ≤ ε*(y (i+1)+‖v (i+1)‖)) →
    ∀ i ∈ Icc a b, ‖v i‖ ≤ C*(y i + edge r a b i)

variable {r ε θ : ℝ}

/-- Weight alternatives relative to the target. -/
def Weight (j : ℕ) (r : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ w j = 1 ∧
  (∀ i < j, w i = r*w (i+1)) ∧ ∀ i, j ≤ i → w (i+1) = r*w i

lemma select (hj : j ∈ Icc a b) (f : ℕ → ℝ) :
    ∃ k ∈ Icc a b, ∀ i ∈ Icc a b, f i ≤ f k := by
  simpa only [Finset.mem_Icc, mem_Icc] using
    Finset.exists_max_image (Finset.Icc a b) f ⟨j, Finset.mem_Icc.mpr hj⟩

variable {w y V : ℕ → ℝ}

lemma weight_slow (hj : j ∈ Icc a b)
    (hw : Weight j r w) (r0 : 0 < r)
    (ε0 : 0 < ε) (hs : r+ε < 1) (θ0 : 0 < θ) (hθ : ε ≤ (1-r-ε)*θ)
    (hm : 0 < M)
    (hv : ∀ i ∈ Icc a b, w i * V i ≤ M)
    (hy : y j ≤ θ*M)
    (h : ∀ i ∈ Ico a b, |y i - y (i+1)| ≤ ε*(y (i+1)+V (i+1))) :
    ∀ i ∈ Icc a b, w i * y i ≤ θ*M := by
  obtain ⟨w0, wj, wl, wr⟩ := hw
  obtain ⟨k, hk, hp⟩ := select hj (fun i => w i * y i)
  intro i hi
  apply (hp i hi).trans
  by_contra! hbad
  suffices hu : w k * y k ≤ r*(w k * y k) + ε*(w k * y k + M) by
    rarith [hu, hs * hbad, hm * hθ]
  simp only [mem_Icc] at hj hk
  rcases lt_trichotomy k j with hk' | rfl | hk'
  · have hstep := (abs_le.mp (h k ⟨hk.1, lt_of_lt_of_le hk' hj.2⟩)).2
    have hk1 : k+1 ∈ Icc a b := ⟨by omega, by omega⟩
    have hu : w (k+1) * y k ≤ w k * y k + ε*(w k * y k + M) := by
      rarith [w0 (k+1) * hstep, hp _ hk1, ε0 * hp _ hk1, ε0 * hv _ hk1]
    have hY : 0 < w k * y k + M := by rarith [hbad, θ0 * hm, hm]
    have r1 : r < 1 := by rarith [hs, ε0]
    rarith [wl _ hk' * y k, r0 * hu, ε0 * r1 * hY]
  · exfalso
    rw [wj, one_mul] at hbad
    exact hbad.not_ge hy
  · obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
    have hn : n ∈ Ico a b := ⟨by omega, by omega⟩
    have hstep := (abs_le.mp (h n hn)).1
    rarith [w0 (n+1) * hstep, ε0 * hv _ hk, wr n (by omega) * y n,
      r0 * hp n ⟨hn.1, hn.2.le⟩]

lemma weight_step (hw : Weight j r w) (r0 : 1/2 ≤ r) (r1 : r < 1) (i : ℕ) :
    |w i - w (i+1)| ≤ 2*(1-r)*w i := by
  obtain ⟨w0, -, wl, wr⟩ := hw
  rcases lt_or_ge i j with h | h
  · rw [wl i h, abs_of_nonpos (by rarith [r1 * w0 (i+1)])]
    rarith [r0 * r1 * w0 (i+1)]
  · rw [wr i h, abs_of_nonneg (by rarith [r1 * w0 i])]
    rarith [r1 * w0 i]

lemma weight_exists (hj : j ∈ Icc a b) (r0 : 0 < r) :
    ∃ w, Weight j r w ∧ edge r a b j = w a + w b := by
  obtain ⟨aj, jb⟩ := hj
  refine ⟨fun i => r ^ ((i-j)+(j-i)), ⟨fun _ => pow_pos r0 _, by simp, ?_, ?_⟩, ?_⟩
  · intro i h
    beta_reduce
    rw [show (i-j)+(j-i) = ((i+1-j)+(j-(i+1)))+1 by omega, pow_succ']
  · intro i h
    beta_reduce
    rw [show (i+1-j)+(j-(i+1)) = ((i-j)+(j-i))+1 by omega, pow_succ']
  · simp [edge, Nat.sub_eq_zero_of_le aj, Nat.sub_eq_zero_of_le jb]

lemma weighted_step {s t : ℝ} (x z : E) (ht : 0 < t) :
    ‖s • x - A (t • z)‖ ≤ t*‖x-A z‖ + |s-t| * ‖x‖ := by
  have e : s • x - A (t • z) = t • (x-A z) + (s-t) • x := by
    rw [map_smul, smul_sub, sub_smul]; abel
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_eq_abs]

lemma maximum_aux (ha : Coercive A δ)
    (rh : 1/2 ≤ r) (ε0 : 0 < ε) (hs : r+ε < 1)
    (θ0 : 0 < θ) (hθ : ε ≤ (1-r-ε)*θ)
    (hδ : θ + ε + 2*(1-r) ≤ δ) :
    Maximum A θ⁻¹ ε r := by
  intro a b v y vl vr y0 vstep ystep j hj
  have r0 : 0 < r := by rarith [rh]
  have r1 : r < 1 := by rarith [hs, ε0]
  have θδ : θ ≤ δ := by rarith [r1, ε0, hδ]
  obtain ⟨w, hw, hedge⟩ := weight_exists hj r0
  have w0 := hw.1
  obtain ⟨k, hk, hp⟩ := select hj (fun i => w i * ‖v i‖)
  let M := w k * ‖v k‖
  change ∀ i ∈ Icc a b, w i * ‖v i‖ ≤ M at hp
  have hj' : ‖v j‖ ≤ M := by simpa only [hw.2.1, one_mul] using hp j hj
  apply hj'.trans
  rw [hedge, le_inv_mul_iff₀ θ0]
  by_contra! hbad
  have hm : 0 < M := pos_of_mul_pos_right (by rarith [hbad, y0 j hj, w0 a, w0 b]) θ0.le
  have hy := weight_slow (V := fun i => ‖v i‖) hj hw r0 ε0 hs θ0 hθ hm hp
    (by rarith [hbad, w0 a, w0 b]) ystep
  suffices hlt : ‖w k • v k‖ < M by
    rw [norm_smul, Real.norm_of_nonneg (w0 k).le] at hlt
    exact lt_irrefl _ hlt
  apply interval ha (fun i => w i • v i) hk (θ0.le.trans θδ) hm
  · intro i hi
    rw [norm_smul, Real.norm_of_nonneg (w0 i).le]
    exact hp i hi
  · intro i hi
    have hi' : i ∈ Icc a b := ⟨hi.1, hi.2.le⟩
    have i1 : i+1 ∈ Icc a b := ⟨Nat.le_succ_of_le hi.1, hi.2⟩
    apply (weighted_step _ _ (w0 _)).trans
    rarith [w0 (i+1) * vstep i hi, hy _ i1, ε0 * hp _ i1,
      weight_step hw rh r1 i * norm_nonneg (v i), r1 * hp _ hi', hm * hδ]
  · rw [map_smul, norm_smul, Real.norm_of_nonneg (w0 a).le]
    rarith [w0 a * vl, hbad, y0 j hj, w0 b, hm * θδ]
  · rw [norm_smul, Real.norm_of_nonneg (w0 b).le]
    rarith [w0 b * vr, hbad, y0 j hj, w0 a, hm * θδ]

public theorem maximum [ProperSpace E] (ha : Hyperbolic A) :
    ∃ C > 0, ∃ ε > 0, ∃ r ∈ Ioo 0 1, Maximum A C ε r := by
  obtain ⟨δ, ⟨d0, d1⟩, hd⟩ := coercive A ha
  refine ⟨(δ/2)⁻¹, by positivity, δ^2/64, by positivity,
    1-δ/8, ⟨by rarith [d1], by rarith [d0]⟩, ?_⟩
  apply maximum_aux hd
  · rarith [d1]
  · positivity
  · rarith [d0, d0 * d1]
  · positivity
  · rarith [d0 * d0, d0 * d0 * d1]
  · rarith [d0, d0 * d1]

/-! ## Perturbations with a Riccati variable

Compare a pin orbit with a reference sequence. `s` is scalar displacement
from it, `w` collects hyperbolic displacements. The reference will be:

1. An explicit approximate upper state. We compare the upper orbit
   on a half-line, and `d` measures forcing size.
2. That actual upper orbit. We compare ray passages on finite
   intervals with no forcing (`d = 0`).

`t` tracks the scale of the upper state, and thus also contraction per step.

To avoid repeated many-term estimates we formulate the local perturbation
conditions asymptotically (`Step`). We only require a rough linear estimate
to control the hyperbolic displacement. Only *after* such control is there
any need for higher Taylor information, for scalar contraction. -/

open Ultra

noncomputable section
open scoped Ultra.Grow
@[expose] public section

structure Point (E : Type*) where
  s : ℝ
  w : E
  t : ℝ
  d : ℝ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
def Point.Q (x : Point E) : ℝ := x.d + (x.t + |x.s|) * |x.s|

structure Small (x : Hy (Point E)) : Prop where
  tp : Ev (0 < x.t)
  dn : Ev (0 ≤ x.d)
  dt : x.d ≲ x.t^2
  t : x.t ≺ 1
  s : x.s ≺ 1
  w : ‖x.w‖ ≺ 1

structure Step (A : E →L[ℝ] E) (x x' : Hy (Point E)) : Prop where
  slow : x'.t - x.t ≺ x.t
  force : x'.d - x.d ≺₀ x.t*x.d
  rough (m : Hy ℝ) (hm : x.Q ≺ m) (hw : ‖x.w‖ ≲ m) :
    ‖x'.w - A x.w‖ ≺ m ∧ x'.s - x.s ≺ m
  center (hw : ‖x.w‖ ≲ x.Q) :
    x'.s - (1-x.t-x.s/2)*x.s ≲ (x.t + |x.s|) * x.Q
  sign (hw : ‖x.w‖ ≲ x.Q) : Ev (-5/4*x.t ≤ x.s)

structure Segment (A : E →L[ℝ] E) (a b : Hy ℕ) (x : Hy (ℕ → Point E)) : Prop where
  small (i : Hy ℕ) (hi : Ev (i ∈ Icc a b)) : Small (x i)
  step (i : Hy ℕ) (hi : Ev (i ∈ Ico a b)) : Step A (x (i+1)) (x i)

end

variable {x x' : Hy (Point E)}
omit [NormedSpace ℝ E] in
lemma Small.qn (hx : Small x) : Ev (0 ≤ x.Q) := by
  unfold Point.Q
  ugrow [hx.dn, hx.tp]

lemma Step.Q (h : Step A x x') (hx : Small x) (hx' : Small x') :
    x'.Q - x.Q ≺₀ x.Q + ‖x.w‖ := by
  have u : x'.s - x.s ≲ x.Q + ‖x.w‖ := by
    by_contra hn
    have hh := (h.rough (x'.s - x.s) (by ugrow [hx.qn, hn]) (by ugrow [hx.qn, hn])).2
    exact hh Bound.rfl
  have v : |x'.s| - |x.s| ≲ x.Q + ‖x.w‖ :=
    (Bound.of_abs_le (Ev.of_forall (abs_abs_sub_abs_le_abs_sub _ _))).trans u
  have qd : x.d ≲ x.Q := by unfold Point.Q; ugrow [hx.tp, hx.dn]
  have qt : x.t * |x.s| ≲ x.Q := by unfold Point.Q; ugrow [hx.tp, hx.dn]
  have id : Ev (x'.Q - x.Q =
      ((x'.d - x.d) + (x'.t - x.t)*|x.s|) +
      (x'.t + |x.s| + |x'.s|) * (|x'.s| - |x.s|)) :=
    Ev.of_forall (by intro; unfold Point.Q; rarith)
  apply (Bound.of_ev_eq id).trans_little
  apply Little.add
  · have u₁ : x'.d - x.d ≺₀ x.Q := by ugrow [qd, hx.t, h.force]
    have u₂ : (x'.t - x.t)*|x.s| ≺₀ x.Q := by ugrow [qt, h.slow]
    exact (u₁.add u₂).trans_bound (by ugrow [hx.qn])
  · ugrow [hx'.t, hx'.s, hx.s, v]

lemma Step.transverse (h : Step A x x') (hε : 0 < ε) :
    max (‖x'.w - A x.w‖ - ε*‖x.w‖) 0 ≲ x.Q := by
  let z : Hy ℝ := ‖x'.w - A x.w‖
  by_cases hz : z ≲ x.Q
  · apply Bound.trans _ hz
    apply Bound.of_le (Ev.of_forall (le_max_right _ _))
    exact Ev.of_forall (max_le (sub_le_self _ (mul_nonneg hε.le (norm_nonneg _))) (norm_nonneg _))
  · have uw : ¬ ‖x.w‖ ≲ z := by
      intro hw
      exact (h.rough z hz hw).1 Bound.rfl
    have lt : Ev (z < ε*‖x.w‖) := by ugrow [uw, hε]
    apply Bound.trans _ Bound.zero
    apply Bound.of_ev_eq
    filter_upwards [lt] with i hi using max_eq_right (sub_nonpos.mpr hi.le)

section Segment
variable {a b : Hy ℕ} {z : Hy (ℕ → Point E)} {C : ℝ}

lemma right {i : Hy ℕ} (hi : Ev (i ∈ Ico a b)) : Ev (i+1 ∈ Icc a b) :=
  hi.mono fun h => ⟨Nat.le_succ_of_le h.1, h.2⟩

lemma left {i : Hy ℕ} (hi : Ev (i ∈ Ico a b)) : Ev (i ∈ Icc a b) :=
  hi.mono fun h => ⟨h.1, h.2.le⟩

lemma Segment.bound (h : Segment A a b z)
    (hm : Maximum A C ε r) (hε : 0 < ε) (hr : 0 < r)
    (j : Hy ℕ) (hj : Ev (j ∈ Icc a b)) :
    ‖(z j).w‖ ≲ (z j).Q + edge r a b j := by
  obtain ⟨K, hK, hv⟩ := uniformizeBound
    (fun i => i ∈ Ico a b)
    (fun i => max (‖(z i).w - A (z (i+1)).w‖ - ε*‖(z (i+1)).w‖) 0)
    (fun i => (z (i+1)).Q)
    (fun i hi => (h.step i hi).transverse hε)
  have qn : Ev (∀ i ∈ Icc a b, 0 ≤ (z i).Q) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h.small i hi).qn
  have slow : Ev (∀ i ∈ Ico a b, |K*(z i).Q - K*(z (i+1)).Q| ≤
      ε*(K*(z (i+1)).Q+‖(z (i+1)).w‖)) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    have h₁ := h.small _ (right hi)
    have hq := (h.step i hi).Q h₁ (h.small _ (left hi))
    simp only [← mul_sub]
    ugrow [hε, hK, hq, h₁.qn]
  have hab : Ev (a ≤ b) := hj.mono fun h => h.1.trans h.2
  have ha : Ev (‖A (z a).w‖ ≤ 1) := by
    have hv' : Ev (‖A (z a).w‖ ≤ ‖A‖ * ‖(z a).w‖) :=
      Ev.of_forall (A.le_opNorm _)
    ugrow [hv', (h.small a (hab.mono fun g => ⟨le_rfl, g⟩)).w]
  have hb : Ev (‖(z b).w‖ ≤ 1) := by
    ugrow [(h.small b (hab.mono fun g => ⟨g, le_rfl⟩)).w]
  have out : Ev (‖(z j).w‖ ≤ C * (K*(z j).Q + edge r a b j)) := by
    filter_upwards [ha, hb, qn, hv, slow, hj] with u hl hr' hq hv' hs hj'
    refine hm a b (fun i => (z i).w) (fun i => K*(z i).Q) hl hr'
      (fun i hi => mul_nonneg hK.le (hq i hi)) ?_ hs j hj'
    intro i hi
    have h' := (le_max_left _ _).trans ((le_abs_self _).trans (hv' i hi))
    rw [abs_of_nonneg (hq (i+1) ⟨Nat.le_succ_of_le hi.1, hi.2⟩)] at h'
    exact sub_le_iff_le_add.mp h'
  have ep : Ev (0 < edge r a b j) :=
    Ev.of_forall (add_pos (pow_pos hr _) (pow_pos hr _))
  ugrow [out, (h.small j hj).qn, ep]

end Segment

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
def loss (x x' : Point E) : ℝ :=
  max (|x'.s| - |x.s| + (x.t + |x.s|)/16 * |x.s|) 0

lemma Step.loss_fine (h : Step A x x') (hx : Small x) (hw : ‖x.w‖ ≲ x.Q) :
    loss x x' ≲ x.t*x.d := by
  let R : Hy ℝ := x'.s - (1-x.t-x.s/2)*x.s
  have hu : Ev (|x'.s| ≤ |R| + (1-(x.t + |x.s|)/8) * |x.s|) := by
    have hs : Ev (0 ≤ 1-x.t-x.s/2) := by ugrow [hx.t, hx.s]
    filter_upwards [hs, h.sign hw, hx.tp] with _ h₁ h₂ h₃
    have e : 1-x.t-x.s/2 ≤ 1-(x.t + |x.s|)/8 := by
      rcases le_total x.s 0 with hon | hon
      · rw [abs_of_nonpos hon]; rarith [h₂, h₃]
      · rw [abs_of_nonneg hon]; rarith [hon, h₃]
    have hh := abs_add_le R ((1-x.t-x.s/2)*x.s)
    rw [show R + (1-x.t-x.s/2)*x.s = x'.s from sub_add_cancel _ _,
      abs_mul, abs_of_nonneg h₁] at hh
    rarith [hh, e * abs_nonneg x.s]
  by_cases hs : x.s ≲ x.d
  · have hq : x.Q ≲ x.d := by unfold Point.Q; ugrow [hs, hx.t, hx.s]
    have ht : x.t + |x.s| ≲ x.t := by ugrow [hs, hx.dt, hx.t]
    apply Bound.trans _ ((h.center hw).trans (ht.mul hq))
    apply Bound.of_abs_le
    filter_upwards [hu, hx.tp] with _ hu' tp
    change |loss x x'| ≤ |R|
    unfold loss
    rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le _ (abs_nonneg _)
    rarith [hu', tp * abs_nonneg x.s, sq_nonneg |x.s|]
  · have hq : x.Q ≺ x.s := by unfold Point.Q; ugrow [hs, hx.t, hx.s]
    have hR : R ≲ (x.t + |x.s|) * x.Q := h.center hw
    have herr : Ev (|R| ≤ (x.t + |x.s|)/16 * |x.s|) := by ugrow [hR, hq, hx.tp]
    apply Bound.trans _ Bound.zero
    apply Bound.of_ev_eq
    filter_upwards [hu, herr] with _ hu' herr'
    unfold loss
    exact max_eq_right (by rarith [hu', herr'])

lemma Step.loss_rough (h : Step A x x') (hx : Small x) (hw : x.Q ≺ ‖x.w‖) :
    loss x x' ≲ ‖x.w‖ := by
  have hh := (h.rough ‖x.w‖ hw Bound.rfl).2
  have hbound : Ev (loss x x' ≤ |x'.s - x.s| + x.Q/16) := by
    filter_upwards [hx.dn, hx.qn] with _ hd hq
    apply max_le
    · unfold Point.Q
      rarith [hd, (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub x'.s x.s)]
    · positivity
  have hn : Ev (0 ≤ loss x x') := Ev.of_forall (le_max_right _ _)
  ugrow [hh, hw, hbound, hn]

/-! ## Half-line estimate -/

public structure Tail (A : E →L[ℝ] E) (z : ℕ → Point E) : Prop where
  small (i : Hy ℕ) (hi : Near atTop i) : Small (z i)
  step (i : Hy ℕ) (hi : Near atTop i) : Step A (z (i+1)) (z i)
  pos : ∀ᶠ i in atTop, 0 < (z i).d

lemma near_ge {i j : Hy ℕ} (hi : Near atTop i) (h : Ev (i ≤ j)) :
    Near atTop j :=
  near_atTop.mpr fun n => ((near_atTop.mp hi n).and h).mono fun u => u.1.trans u.2

lemma near_succ {i : Hy ℕ} (hi : Near atTop i) : Near atTop (i+1) :=
  near_ge hi (Ev.of_forall (Nat.le_succ _))

variable {z : ℕ → Point E}

lemma Tail.exp_bound (h : Tail A z) (r0 : 0 < r) (r1 : r < 1)
    (i : Hy ℕ) (hi : Near atTop i) : r ^ i ≲ (z i).d := by
  have u : ∀ᶠ j in atTop, r * (z j).d ≤ (z (j+1)).d := by
    refine eventually_iff_near.mpr fun j hj => ?_
    have h' := h.small _ (near_succ hj)
    have v : Ev (r*((z j).d - (z (j+1)).d) ≤ (1-r)*(z (j+1)).d) := by
      ugrow [(h.step j hj).force, h'.t, h'.dn, sub_pos.mpr r1]
    filter_upwards [v] with _ hv
    rarith [hv]
  obtain ⟨n, hn⟩ := eventually_atTop.mp (u.and h.pos)
  have dn := (hn _ le_rfl).2
  let C := r ^ n / (z n).d
  have hc : 0 < C := by unfold C; positivity
  have bound (j) (hj : n ≤ j) : r ^ j ≤ C * (z j).d := by
    induction j, hj using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ dn.ne').symm.le
    | succ j hj ih =>
      rw [pow_succ]
      rarith [r0 * ih, hc * (hn j hj).1]
  refine ⟨C, hc, ?_⟩
  filter_upwards [near_atTop.mp hi n] with _ hn'
  rw [abs_of_pos (pow_pos r0 _), abs_of_pos (hn _ hn').2]
  exact bound i hn'

lemma Tail.edge_bound (h : Tail A z) (r0 : 0 < r) (r1 : r < 1)
    (i : Hy ℕ) (hi : Near atTop i) :
    edge r (i/2) (i+i) i ≲ (z i).Q := by
  have h' := h.small i hi
  apply Bound.trans (y := (z i).d) _ (by unfold Point.Q; ugrow [h'.tp, h'.dn])
  unfold edge
  simp only [Nat.add_sub_cancel]
  apply Bound.add _ (h.exp_bound r0 r1 i hi)
  have s0 := Real.sqrt_pos.mpr r0
  have s1 : Real.sqrt r < 1 := by simpa using Real.sqrt_lt_sqrt r0.le r1
  apply Bound.trans _ (h.exp_bound s0 s1 i hi)
  apply Bound.of_le (Ev.of_forall (pow_nonneg r0.le _))
  refine Ev.of_forall ?_
  intro
  calc
    _ = (Real.sqrt r)^ (2*(i-i/2)) := by rw [pow_mul, Real.sq_sqrt r0.le]
    _ ≤ _ := pow_le_pow_of_le_one s0.le s1.le (by omega)

lemma Tail.w_bound [ProperSpace E] (ha : Hyperbolic A) (h : Tail A z)
    (i : Hy ℕ) (hi : Near atTop i) : ‖(z i).w‖ ≲ (z i).Q := by
  obtain ⟨C, -, ε, hε, r, ⟨r0, r1⟩, hm⟩ := maximum ha
  have hi2 : Near atTop (i/2) := by
    refine near_atTop.mpr fun n => ?_
    filter_upwards [near_atTop.mp hi (2*n)] with _ hn
    omega
  have hseg : Segment A (i/2) (i+i) z :=
    ⟨fun j hj => h.small j (near_ge hi2 (hj.mono fun g => g.1)),
     fun j hj => h.step j (near_ge hi2 (hj.mono fun g => g.1))⟩
  exact (hseg.bound hm hε r0 i
    (Ev.of_forall ⟨Nat.div_le_self .., Nat.le_add_right ..⟩)).trans
    (Bound.rfl.add (h.edge_bound r0 r1 i hi))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
def excess (C : ℝ) (x : Point E) : ℝ :=
  max (|x.s| - 32*C*x.d) 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma excess_le {C : ℝ} {p q : Point E} (hc : 0 < C) (tp : 0 < p.t) (t1 : p.t ≤ 1)
    (hd : p.d - q.d ≤ p.t*p.d/32)
    (hl : loss p q ≤ C*(p.t*p.d)) :
    excess C q ≤ excess C p := by
  have hu := (le_max_left _ _).trans hl
  have hv : |q.s| - 32*C*q.d ≤ (1-p.t/16)*(|p.s| - 32*C*p.d) := by
    rarith [hu, hc * hd, sq_nonneg |p.s|]
  have hp : 0 ≤ excess C p := le_max_right _ _
  have hs : |p.s| - 32*C*p.d ≤ excess C p := le_max_left _ _
  refine max_le (hv.trans ?_) hp
  have t0 : 0 ≤ 1-p.t/16 := by rarith [t1]
  rarith [t0 * hs, tp * hp]

lemma Tail.scalar [ProperSpace E] (ha : Hyperbolic A) (h : Tail A z) :
    ∃ C > 0, ∀ᶠ j in atTop, |(z j).s| ≤ C*(z j).d := by
  obtain ⟨C, hc, hl⟩ := (Asymptotics.isBigO_iff'.mp <| (isBigO_iff_bound (f := fun i => loss (z (i+1)) (z i))
    (g := fun i => (z (i+1)).t*(z (i+1)).d) (l := atTop)).mpr
    (show ∀ i : Hy ℕ, Near atTop i →
      loss (z (i+1)) (z i) ≲ (z (i+1)).t*(z (i+1)).d from
      fun i hi => (h.step i hi).loss_fine (h.small _ (near_succ hi))
        (h.w_bound ha _ (near_succ hi))))
  have hm : ∀ᶠ i in atTop, excess C (z i) ≤ excess C (z (i+1)) := by
    refine eventually_iff_near.mpr fun i hi => ?_
    have s := h.small _ (near_succ hi)
    have t1 : Ev ((z (i+1)).t ≤ 1) := by ugrow [s.t]
    have hd : Ev (-((z i).d - (z (i+1)).d) ≤ (z (i+1)).t*(z (i+1)).d/32) := by
      ugrow [(h.step i hi).force, s.tp, s.dn]
    filter_upwards [s.tp, t1, s.dn, hd, hi.ev hl] with _ tp t1' dn d' l'
    apply excess_le hc tp t1' (by rwa [← neg_sub])
    rw [Real.norm_of_nonneg (mul_nonneg tp.le dn)] at l'
    exact (le_abs_self _).trans l'
  have hs : Tendsto (fun i => (z i).s) atTop (𝓝 0) :=
    tendsto_iff_near.mpr fun i hi => near_zero_iff.mpr (h.small i hi).s
  refine ⟨32*C, by positivity, ?_⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp hm
  filter_upwards [eventually_ge_atTop n] with i hi
  apply sub_nonpos.mp
  apply le_trans (show _ ≤ excess C (z i) from le_max_left _ _)
  rw [← abs_zero (α := ℝ)]
  apply ge_of_tendsto hs.abs
  filter_upwards [eventually_ge_atTop i, h.pos] with j hj dj
  apply le_trans (b := excess C (z j))
  · clear dj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (hn j (hi.trans hj))
  · exact max_le (sub_le_self _ (by positivity)) (abs_nonneg _)

/-- On a half-line, with positive forcing scale `d`, both scalar and
hyperbolic displacements are `O(d)`. -/
public theorem Tail.bound [ProperSpace E] (ha : Hyperbolic A) (h : Tail A z)
    (i : Hy ℕ) (hi : Near atTop i) :
    ((z i).s ≲ (z i).d) ∧ (‖(z i).w‖ ≲ (z i).d) := by
  obtain ⟨C, -, hc⟩ := h.scalar ha
  have hs : (z i).s ≲ (z i).d := by ugrow [hi.ev hc]
  refine ⟨hs, (h.w_bound ha i hi).trans ?_⟩
  unfold Point.Q
  ugrow [hs, (h.small i hi).s, (h.small i hi).t]

/-! ## Finite passages

Sum contraction using the log of (scalar + edge + scale floor).
For edge corrections charge log(edge component + floor), which pays
in proportion to (edge component)/(edge component + floor), enough
to handle the entire passage even with arbitrarily small floor.
-/

section Charge
open Real (log)
variable {B p q C L : ℝ}

lemma pays {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u - v ≤ (log u - log v)*u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at h
  rarith [hu * h, div_mul_cancel₀ v hu.ne']

lemma pays_right (hb : 0 < B) (r0 : 0 < r) (r1 : r < 1) (hp : 0 < p)
    (hq : B + p ≤ q) :
    (1-r)*p ≤ (log (B+p) - log (B+r*p))*q := by
  have h0 : 0 < B+r*p := by positivity
  have h : log (B+r*p) ≤ log (B+p) :=
    Real.log_le_log h0 (by rarith [r1 * hp])
  rarith [pays (add_pos hb hp) h0, h * hq]

lemma pays_left (hb : 0 < B) (r0 : 0 < r) (r1 : r < 1) (hp : 0 < p)
    (hq : B + r*p ≤ q) :
    (1-r) * (r*p) ≤ (log (B+p) - log (B+r*p))*q := by
  have h0 : 0 < B+r*p := by positivity
  have h : log (B+r*p) ≤ log (B+p) :=
    Real.log_le_log h0 (by rarith [r1 * hp])
  have h' : r*(B+p) ≤ q := by rarith [r1 * hb, hq]
  rarith [r0 * pays (add_pos hb hp) h0, h * h']

def store (B L s p q : ℝ) : ℝ :=
  log (B+s+(p+q)) + L*(log (B+q) - log (B+p))

lemma store_change {s t : ℝ} (hb : B ∈ Ioc 0 1) (hr : r ∈ Ioo 0 1)
    (hL : 0 ≤ L) (hcost : C + r⁻¹ ≤ L*(1-r))
    (hp : p ∈ Ioc 0 1) (hq : q ∈ Ioc 0 1) (hs : s ∈ Icc 0 1)
    (ht : 0 ≤ t) (h : t - s + (B+s)/16*s ≤ C*(r*p + q)) :
    (s+(r*p+q))/16 ≤ store B L s (r*p) q - store B L t p (r*q) := by
  obtain ⟨b0, b1⟩ := hb
  obtain ⟨r0, r1⟩ := hr
  obtain ⟨p0, p1⟩ := hp
  obtain ⟨q0, q1⟩ := hq
  obtain ⟨s0, s1⟩ := hs
  let e := r*p+q
  let f := p+r*q
  have e0 : 0 < e := by unfold e; positivity
  have f0 : 0 < f := by unfold f; positivity
  have ef : f ≤ r⁻¹*e := by
    rw [le_inv_mul_iff₀ r0]
    unfold f e
    rarith [r1 * q0, r1 * r0 * q0]
  have size : s + (B+s+e) ≤ 16 := by
    unfold e; rarith [b1, s1, q1, p1, r1 * p0]
  have pos : 0 < B+s+e := by positivity
  have bill :
      (s+e)/16 * (B+s+e) ≤ (log (B+s+e) - log (B+t+f))*(B+s+e) +
        L*(1-r)*e := by
    have pos' : 0 < B+t+f := by positivity
    change _ ≤ C*e at h
    rarith [pays pos pos', h, size * e0, hcost * e0, ef]
  unfold e f at bill
  apply (mul_le_mul_iff_left₀ (show 0 < B+s+(r*p+q) from pos)).mp
  apply bill.trans
  unfold store
  have l : B+r*p ≤ B+s+(r*p+q) := by rarith [s0, q0]
  have r' : B+q ≤ B+s+(r*p+q) := by rarith [s0, r0 * p0]
  rarith [hL * pays_left b0 r0 r1 p0 l, hL * pays_right b0 r0 r1 q0 r']

lemma store_end {s t : ℝ} (hb : B ∈ Ioc 0 1) (hL : 0 ≤ L)
    (hp : 0 < p) (hs : s ∈ Icc 0 1) (ht : 0 ≤ t) :
    store B L s p 1 - store B L t 1 p ≤ (1+2*L) * log (1+B⁻¹) := by
  obtain ⟨b0, b1⟩ := hb
  obtain ⟨s0, s1⟩ := hs
  have hd : log (B+1) - log (B+p) ≤ log (1+B⁻¹) := by
    calc
      _ ≤ log (B+1) - log B := by
        gcongr; exact le_add_of_nonneg_right hp.le
      _ = _ := by
        rw [← Real.log_div (by positivity) b0.ne', add_div, div_self b0.ne', one_div]
  have dm : log (B+s+(p+1)) - log (B+t+(1+p)) ≤ log (1+B⁻¹) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) (le_trans (b := 2) ?_ ?_)
    · rw [div_le_iff₀ (by positivity)]
      rarith [b0, ht, s1, hp]
    · rarith [one_le_inv₀ b0 |>.mpr b1]
  unfold store
  rarith [dm, hL * hd]

lemma paid (hb : B ∈ Ioc 0 1) (hr : r ∈ Ioo 0 1) (hab : a ≤ b)
    (hL : 0 ≤ L) (hcost : C + r⁻¹ ≤ L*(1-r)) {D : ℝ} (hd : 0 ≤ D)
    (s f : ℕ → ℝ)
    (hs : ∀ i ∈ Icc a b, s i ∈ Icc (0 : ℝ) 1)
    (h : ∀ i ∈ Ico a b, s i - s (i+1) + (B+s (i+1))/16 * s (i+1) ≤ C * edge r a b (i+1))
    (hf : ∀ i ∈ Ico a b, |f i| ≤ D * (s (i+1) + edge r a b (i+1))) :
    ∑ i ∈ Finset.Ico a b, |f i| ≤ 16*D*(1+2*L) * log (1+B⁻¹) := by
  let p (i : ℕ) := r ^ (i-a)
  let q (i : ℕ) := r ^ (b-i)
  let F (i : ℕ) := store B L (s i) (p i) (q i)
  have size (i : ℕ) : r ^ i ∈ Ioc (0 : ℝ) 1 :=
    ⟨pow_pos hr.1 _, pow_le_one₀ hr.1.le hr.2.le⟩
  calc
    _ ≤ ∑ i ∈ Finset.Ico a b, 16*D*(F (i+1)-F i) := Finset.sum_le_sum fun i hi => by
      obtain ⟨ha, hi⟩ := Finset.mem_Ico.mp hi
      have hp : p (i+1) = r*p i := by
        unfold p
        rw [show i+1-a=i-a+1 by omega, pow_succ']
      have hq : q i = r*q (i+1) := by
        unfold q
        rw [show b-i=b-(i+1)+1 by omega, pow_succ']
      have diff : (s (i+1) + edge r a b (i+1))/16 ≤ F (i+1)-F i := by
        change (s (i+1) + (p (i+1) + q (i+1)))/16 ≤ _
        unfold F
        rw [hp, hq]
        apply store_change hb hr hL hcost (size _) (size _) (hs _ ⟨by omega, hi⟩)
          (hs i ⟨ha, hi.le⟩).1
        rw [← hp]
        exact h i ⟨ha, hi⟩
      rarith [hf i ⟨ha, hi⟩, hd * diff]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_Ico_sub _ hab, mul_assoc (16*D)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [F, p, q, Nat.sub_self, pow_zero]
      exact store_end hb hL (size _).1 (hs b ⟨hab, le_rfl⟩) (hs a ⟨le_rfl, hab⟩).1

end Charge

lemma Step.loss_bound (h : Step A x x') (hx : Small x) {e : Hy ℝ}
    (hw : ‖x.w‖ ≲ x.Q + e) (hd : Ev (x.d = 0)) :
    loss x x' ≲ e := by
  by_cases hw' : ‖x.w‖ ≲ x.Q
  · apply (h.loss_fine hx hw').trans
    ugrow [hd]
  · apply (h.loss_rough hx hw').trans
    ugrow [hw, hw']

/-- On a finite passage with no forcing and a fixed floor `B` throughout,
pay errors up to the orbit displacement size. -/
public theorem Segment.sum [ProperSpace E] (ha : Hyperbolic A)
    {a b : Hy ℕ} {z : Hy (ℕ → Point E)}
    (h : Segment A a b z) (hab : Ev (a ≤ b))
    {B : Hy ℝ} (hb : Ev (B ∈ Ioc 0 1))
    (lo : ∀ i : Hy ℕ, Ev (i ∈ Icc a b) → Ev (B ≤ (z i).t))
    (zero : ∀ i : Hy ℕ, Ev (i ∈ Icc a b) → Ev ((z i).d = 0))
    (f : Hy (ℕ → ℝ))
    (hf : ∀ i : Hy ℕ, Ev (i ∈ Ico a b) → f i ≲ |(z (i+1)).s| + ‖(z (i+1)).w‖) :
    (∑ i ∈ Finset.Ico a b, |f i|) ≲ Real.log (1+B⁻¹) := by
  obtain ⟨_, -, ε, hε, r, hr, hm⟩ := maximum ha
  have pos (a b i : ℕ) : 0 ≤ edge r a b i :=
    add_nonneg (pow_nonneg hr.1.le _) (pow_nonneg hr.1.le _)
  obtain ⟨C, hC, hc⟩ := uniformizeBound (fun i => i ∈ Ico a b)
    (fun i => loss (z (i+1)) (z i)) (fun i => edge r a b (i+1))
    fun i hi => (h.step i hi).loss_bound (h.small _ (right hi))
      (h.bound hm hε hr.1 _ (right hi)) (zero _ (right hi))
  obtain ⟨D, hD, hd⟩ := uniformizeBound (fun i => i ∈ Ico a b)
    f (fun i => |(z (i+1)).s| + edge r a b (i+1))
    fun i hi => by
      apply (hf i hi).trans
      have v := right hi
      have s := h.small _ v
      have g : (z (i+1)).Q ≲ (z (i+1)).s := by unfold Point.Q; ugrow [zero _ v, s.t, s.s]
      have e : Ev (0 ≤ edge r a b (i+1)) := Ev.of_forall (pos _ _ _)
      ugrow [g, e, h.bound hm hε hr.1 _ v]
  have ui : Ev (∀ i ∈ Icc a b, B ≤ (z i).t ∧ |(z i).s| ≤ 1) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      (lo i hi).and (by ugrow [(h.small i hi).s])
  let L := (C + r⁻¹)/(1-r)
  have hL : 0 < L := div_pos (add_pos hC (inv_pos.mpr hr.1)) (sub_pos.mpr hr.2)
  refine ⟨16*D*(1+2*L), by positivity, ?_⟩
  filter_upwards [hab, hb, hc, hd, ui] with _ hab' hb' hc' hd' hu'
  rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _) : 0 ≤ ∑ i ∈ Finset.Ico a b, |f i|)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  apply paid hb' hr hab' hL.le
    (div_mul_cancel₀ (C + r⁻¹) (sub_pos.mpr hr.2).ne').symm.le hD.le
    (fun i => |(z i).s|) f (fun i hi => ⟨abs_nonneg _, (hu' i hi).2⟩)
  · intro i hi
    have w := hc' i hi
    rw [abs_of_nonneg (pos _ _ _)] at w
    have hw := (le_max_left _ _).trans ((le_abs_self _).trans w)
    have b' := (hu' (i+1) ⟨Nat.le_succ_of_le hi.1, hi.2⟩).1
    rarith [hw, b' * abs_nonneg (z (i+1)).s]
  · intro i hi
    have d := hd' i hi
    rwa [abs_of_nonneg (add_nonneg (abs_nonneg _) (pos _ _ _))] at d

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Estimate
