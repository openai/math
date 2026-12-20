module

public import OAI.NumberTheory.HeckeWeil.AR.Flow

/-!
# Tits metric and asymptotic directions

Tits here uses parametrized directions and the cone distance
(limiting distance divided by time), not an angular metric.
Metric completeness of the space of rays from zero, and API for
general paths representing such directions (`Heads`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cat X]

namespace Tits

instance : Zero (Tits X) where
  zero := ⟨fun _ => 0, fun _ _ => by simp, fun _ _ => rfl⟩

@[simp] lemma zero_apply (s : ℝ) : (0 : Tits X) s = 0 := rfl

instance : Dist (Tits X) where
  dist a b := limUnder atTop (fun t => dist (a t) (b t) / t)

lemma chord_mul (a : Tits X) {t : ℝ} (ht : 0 ≤ t) (u : I) :
    chord 0 (a t) u = a (u * t) := by simpa using a.isRay.chord le_rfl ht u

lemma ratio_mono (a b : Tits X) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    dist (a s) (b s) / s ≤ dist (a t) (b t) / t := by
  rw [div_le_iff₀ hs, ← a.chord_fraction hs.le hst, ← b.chord_fraction hs.le hst]
  refine (dist_chord_tip ..).trans_eq ?_
  rw [fraction_eq hs.le hst]
  ring

lemma tends (a b : Tits X) :
    Tendsto (fun t => dist (a t) (b t) / t) atTop (𝓝 (dist a b)) := by
  let f (t : ℝ) := dist (a (max t 1)) (b (max t 1)) / max t 1
  have ht (t : ℝ) : 0 < max t 1 := zero_lt_one.trans_le (le_max_right ..)
  have hm : Monotone f := fun s _ h =>
    ratio_mono a b (ht s) (max_le_max h le_rfl)
  have hb : BddAbove (Set.range f) := by
    refine ⟨size (a 1) + size (b 1), ?_⟩
    rintro _ ⟨t, rfl⟩
    unfold f
    rw [div_le_iff₀ (ht t)]
    refine (dist_le_size_add ..).trans_eq ?_
    rw [a.size_apply (ht t).le, b.size_apply (ht t).le]
    ring
  refine tendsto_nhds_limUnder ⟨_, (tendsto_atTop_ciSup hm hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simp [f, ht]

lemma apply_dist (a b : Tits X) {s : ℝ} (hs : 0 ≤ s) :
    dist (a s) (b s) ≤ s * dist a b := by
  rcases hs.eq_or_lt with rfl | h
  · simp
  rw [← div_le_iff₀' h]
  refine ge_of_tendsto (tends ..) ?_
  filter_upwards [eventually_ge_atTop s] with t ht using ratio_mono a b h ht

instance : MetricSpace (Tits X) where
  dist_self a := tendsto_nhds_unique (tends a a) (by simp)
  dist_comm a b := tendsto_nhds_unique_of_eventuallyEq (tends ..) (tends ..)
    (.of_forall fun _ => by simp only [dist_comm])
  dist_triangle a b c := by
    refine le_of_tendsto_of_tendsto (tends ..) ((tends ..).add (tends ..)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle ..) ht

  eq_of_dist_eq_zero {a b} h := by
    ext s
    rcases le_total s 0 with hs | hs
    · rw [a.nonpos hs, b.nonpos hs]
    exact dist_le_zero.mp ((apply_dist a b hs).trans_eq (by rw [h, mul_zero]))

lemma size_eq (a : Tits X) : size a = size (a 1) := by
  refine tendsto_nhds_unique_of_eventuallyEq (tends a 0) tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [zero_apply, dist_origin, a.size_apply ht.le, mul_div_cancel_left₀ _ ht.ne']

lemma dist_le_iff {a b : Tits X} {r : ℝ} :
    dist a b ≤ r ↔ ∀ t, 0 < t → dist (a t) (b t) ≤ t * r := by
  refine ⟨fun h t ht => (apply_dist a b ht.le).trans
    (mul_le_mul_of_nonneg_left h ht.le), fun h => le_of_tendsto (tends ..) ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (div_le_iff₀' ht).mpr (h t ht)

open scoped NNReal in
lemma lipschitz_apply (s : ℝ) :
    LipschitzWith s.toNNReal (fun a : Tits X => a s) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rcases le_total s 0 with hs | hs
  · rw [a.nonpos hs, b.nonpos hs, dist_self]; positivity
  rw [Real.coe_toNNReal _ hs]; exact apply_dist a b hs

instance : CompleteSpace (Tits X) := by
  refine Metric.complete_of_cauchySeq_tendsto (fun f hf => ?_)
  choose p hp using fun s : ℝ => cauchySeq_tendsto_of_complete
    (show CauchySeq (fun n => f n s) from (lipschitz_apply s).uniformContinuous.comp_cauchySeq hf)
  have hr : IsRay p := by
    intro s t hs ht
    exact tendsto_nhds_unique_of_eventuallyEq ((hp s).dist (hp t))
      (((hp _).dist (hp _)).const_mul _)
      (.of_forall fun n => (f n).isRay hs ht)
  let a : Tits X := ⟨p, hr, fun s hs => tendsto_nhds_unique_of_eventuallyEq (hp s)
    tendsto_const_nhds (.of_forall fun n => (f n).nonpos hs)⟩
  refine ⟨a, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_le_iff]
  intro t ht
  apply le_of_tendsto (tendsto_const_nhds.dist (hp t))
  filter_upwards [eventually_ge_atTop N] with m hm using
    dist_le_iff.mp (hN n hn m hm).le t ht

end Tits

/-- `x` points in direction `a` to first order at infinity. -/
def Heads (x : ℝ → X) (a : Tits X) : Prop :=
  Tendsto (fun t => dist (x t) (a t) / t) atTop (𝓝 0)

/-- Path representing some direction: sublinear tracking error. -/
def Rayed (x : ℝ → X) : Prop := ∃ a : Tits X, Heads x a

lemma Tits.heads (a : Tits X) : Heads a a := by simp [Heads]

lemma heads_const (x : X) : Heads (fun _ => x) 0 :=
  (tendsto_const_nhds (x := dist x 0)).div_atTop tendsto_id

namespace Heads

variable {x y : ℝ → X} {a b : Tits X}

lemma rayed (hx : Heads x a) : Rayed x := ⟨_, hx⟩

lemma congr' (hx : Heads x a) (h : x =ᶠ[atTop] y) : Heads y a :=
  Tendsto.congr' (h.mono (fun t ht => congrArg (fun p => dist p (a t) / t) ht)) hx

lemma of_near (hx : Heads x a) (h : Tendsto (fun t => dist (y t) (x t) / t) atTop (𝓝 0)) :
    Heads y a := by
  unfold Heads at *
  have hg := h.add hx
  rw [add_zero] at hg
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using div_nonneg dist_nonneg ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle ..) ht

lemma of_bound {c : ℝ → ℝ} (hx : Heads x a) (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, dist (y t) (x t) / t ≤ c t) :
    Heads y a :=
  hx.of_near (squeeze_zero'
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => div_nonneg dist_nonneg ht) h hc)

lemma of_bounded (hx : Heads x a) {C : ℝ}
    (h : ∀ᶠ t in atTop, dist (y t) (x t) ≤ C) :
    Heads y a := by
  refine hx.of_bound ((tendsto_const_nhds (x := C)).div_atTop tendsto_id) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), h] with t ht h using
    div_le_div_of_nonneg_right h ht

lemma toward (hx : Heads x a) (s : ℝ) (p : X) :
    Tendsto (fun t => chord p (x t) (fraction s t)) atTop (𝓝 (flow a p s)) := by
  refine (tendsto_flow a p s).congr_dist ?_
  unfold Heads at hx
  have hu := hx.const_mul (max s 0)
  rw [mul_zero] at hu
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop s] with t ht hst
  apply (dist_chord_tip ..).trans_eq
  rcases le_total 0 s with hs | hs
  · rw [fraction_eq hs hst, max_eq_left hs, dist_comm]
    ring
  · simp [fraction_nonpos hs ht, hs]

lemma radial (hx : Heads x a) (s : ℝ) :
    Tendsto (fun t => chord 0 (x t) (fraction s t)) atTop (𝓝 (a s)) := by
  simpa only [flow_zero] using hx.toward s 0

lemma ray_eq (hx : Heads x a) (hr : IsRay x) {s : ℝ} (hs : 0 ≤ s) :
    x s = flow a (x 0) s :=
  tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hx.toward ..)
    ((eventually_ge_atTop s).mono fun _ ht => (hr.chord_fraction hs ht).symm)

lemma unique (ha : Heads x a) (hb : Heads x b) : a = b := by
  ext s
  exact tendsto_nhds_unique (ha.radial s) (hb.radial s)

lemma dist (hx : Heads x a) (hy : Heads y b) :
    Tendsto (fun t => dist (x t) (y t) / t) atTop (𝓝 (dist a b)) := by
  refine (a.tends b).congr_dist ?_
  unfold Heads at hx hy
  have hu := hx.add hy
  rw [add_zero] at hu
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg ht, ← add_div]
  refine div_le_div_of_nonneg_right ?_ ht
  have hi := abs_le.mp (abs_dist_sub_le (x t) (a t) (b t))
  have hj := abs_le.mp (abs_dist_sub_le (y t) (b t) (x t))
  rw [dist_comm (y t) (x t), dist_comm (b t) (x t)] at hj
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma size (hx : Heads x a) :
    Tendsto (fun t => size (x t) / t) atTop (𝓝 (size a)) :=
  hx.dist (heads_const 0)

end Heads

lemma Tits.heads_flow (a : Tits X) (p : X) : Heads (flow a p) a :=
  a.heads.of_bounded (.of_forall fun _ => dist_flow_apply ..)

/-- Asymptotic direction, for a `Rayed` path. -/
def heading (x : ℝ → X) : Tits X := by
  classical
  exact if h : Rayed x then h.choose else 0

lemma Rayed.heading {x : ℝ → X} (hx : Rayed x) : Heads x (heading x) := by
  rw [AR.heading, dite_eq_left hx]
  exact hx.choose_spec

lemma Heads.heading {x : ℝ → X} {a} (hx : Heads x a) : heading x = a :=
  hx.rayed.heading.unique hx

end OAI.NumberTheory.HeckeWeil.AR
