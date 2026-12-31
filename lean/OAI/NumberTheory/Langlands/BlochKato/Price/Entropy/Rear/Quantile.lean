module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Decreasing quantiles and rearrangement bounds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear

open Set MeasureTheory

def base (D : ℝ) : Measure ℝ := volume.restrict (Ioo 0 D)

instance (D : ℝ) : IsFiniteMeasure (base D) :=
  ⟨by simp [base, Real.volume_Ioo]⟩

/-- Decreasing quantile with endpoint conventions strictly outside
the parameter interval (doesn't change the distribution). -/
structure Quantile (D : ℝ) (μ : Measure unitInterval) (x : ℝ → unitInterval) : Prop where
  anti : Antitone x
  high t : t < 0 → x t = 1
  low t : D < t → x t = 0
  map : (base D).map x = μ

namespace Quantile

variable {D : ℝ} {μ ν : Measure unitInterval} {x y : ℝ → unitInterval}

open Filter

private lemma cdf [IsFiniteMeasure μ] (a : ℝ) {S : Set unitInterval} (ne : S.Nonempty)
    (le : ∀ z ∈ S, a ≤ μ.real (Iic z)) : a ≤ μ.real (Iic (sInf S)) := by
  obtain ⟨u, anti, l, h⟩ := exists_seq_tendsto_sInf ne (OrderBot.bddBelow S)
  have t := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => Iic (u n))
    (fun _ => nullMeasurableSet_Iic)
    (fun _ _ hn => Iic_subset_Iic.mpr (anti hn)) ⟨0, measure_ne_top _ _⟩
  have k : a ≤ μ.real (⋂ n, Iic (u n)) :=
    ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t) (fun n => le _ (h n))
  exact k.trans (measureReal_mono fun z hz =>
    show z ≤ sInf S from ge_of_tendsto' l (fun n => mem_iInter.mp hz n))

theorem exists_quantile [IsFiniteMeasure μ] (mass : μ.real univ = D) :
    ∃ x, Quantile D μ x := by
  let S (t : ℝ) : Set unitInterval := {z | D - μ.real (Iic z) ≤ t}
  let x (t : ℝ) := sInf (S t)
  have anti : Antitone x :=
    fun _ _ h => sInf_le_sInf (fun _ hz => le_trans hz h)
  have bd z : μ.real (Iic z) ≤ D := (measureReal_mono (subset_univ _)).trans_eq mass
  refine ⟨x, anti, ?_, ?_, ?_⟩
  · intro t ht
    exact top_unique (le_sInf fun z hz =>
      ((not_le.mpr ht) ((sub_nonneg.mpr (bd z)).trans hz)).elim)
  · intro t ht
    exact bot_unique (sInf_le (show 0 ∈ S t from
      (sub_le_self _ measureReal_nonneg).trans ht.le))
  · refine Measure.ext_of_Iic _ _ fun z => ?_
    rw [Measure.map_apply anti.measurable measurableSet_Iic, base,
      Measure.restrict_apply (measurableSet_Iic.preimage anti.measurable)]
    have eq : ENNReal.ofReal (D - (D - μ.real (Iic z))) = μ (Iic z) := by
      rw [sub_sub_cancel, ofReal_measureReal]
    refine le_antisymm ?_ ?_
    · rw [← eq, ← Real.volume_Ico]
      apply measure_mono
      rintro t ⟨(xt : x t ≤ z), ht, hD⟩
      have top : (⊤ : unitInterval) ∈ S t := by
        change D - μ.real (Iic ⊤) ≤ t
        rw [Iic_top, mass, sub_self]; exact ht.le
      have h := cdf (μ := μ) (D - t) ⟨_, top⟩ (fun w hw => sub_le_comm.mp hw)
      exact ⟨sub_le_comm.mp (h.trans (measureReal_mono (Iic_subset_Iic.mpr xt))), hD⟩
    · rw [← eq, ← Real.volume_Ioo]
      exact measure_mono fun t ht => ⟨sInf_le (show z ∈ S t from ht.1.le),
        (sub_nonneg.mpr (bd z)).trans_lt ht.1, ht.2⟩

lemma transfer (hx : Quantile D μ x) {f : unitInterval → ℝ} (cf : Continuous f) :
    ∫ z, f z ∂μ = ∫ t, f (x t) ∂(base D) := by
  rw [← hx.map]
  exact integral_map hx.anti.measurable.aemeasurable cf.aestronglyMeasurable

def hinge (a z : unitInterval) : ℝ := max ((z : ℝ) - a) 0
def bill (μ : Measure unitInterval) (a : unitInterval) := ∫ z, hinge a z ∂μ
def share (D) (x y : ℝ → unitInterval) (a b) :=
  ∫ t, hinge a (x t) * hinge b (y t) ∂(base D)

lemma share_comm (D) (x y : ℝ → unitInterval) (a b) :
    share D x y a b = share D y x b a := by simp [share, mul_comm]

lemma hinge_nn (a z) : 0 ≤ hinge a z := le_max_right ..
lemma hinge_le (a z) : hinge a z ≤ z :=
  max_le (sub_le_self _ a.2.1) z.2.1
lemma hinge_one (a z) : hinge a z ≤ 1 := (hinge_le ..).trans z.2.2

lemma share_zero (D) (x y : ℝ → unitInterval) :
    share D x y 0 0 = ∫ t, (x t : ℝ) * (y t : ℝ) ∂(base D) := by
  have h (z : unitInterval) : hinge 0 z = z := by simp [hinge, z.2.1]
  simp [share, h]

lemma share_one (D) (x y : ℝ → unitInterval) :
    share D x y 1 1 = 0 := by
  have h (z : unitInterval) : hinge 1 z = 0 := max_eq_right (sub_nonpos.mpr z.2.2)
  simp [share, h]

lemma hinge_cont (a) : Continuous (hinge a) := by unfold hinge; fun_prop

lemma integ (hx : Quantile D μ x) (a) :
    Integrable (fun t => hinge a (x t)) (base D) :=
  (integrable_const (1 : ℝ)).mono_nonneg
    ((hinge_cont a).measurable.comp hx.anti.measurable).aestronglyMeasurable
    (Eventually.of_forall fun _ => hinge_nn ..)
    (Eventually.of_forall fun _ => hinge_one ..)

lemma integ_mul (hx : Quantile D μ x) (hy : Quantile D ν y) (a b) :
    Integrable (fun t => hinge a (x t) * hinge b (y t)) (base D) :=
  (hx.integ a).mono_nonneg
    ((hx.integ a).aestronglyMeasurable.mul (hy.integ b).aestronglyMeasurable)
    (Eventually.of_forall fun _ => mul_nonneg (hinge_nn ..) (hinge_nn ..))
    (Eventually.of_forall fun _ => mul_le_of_le_one_right (hinge_nn ..) (hinge_one ..))

private lemma step (hx : Quantile D μ x) (hy : Quantile D ν y)
    {u v : ℝ} (uv : u ≤ v) {b} (hb : y v ≤ b) :
    ((x u : ℝ) - x v) * bill ν b + share D x y (x u) b ≤
      share D x y (x v) b + (v - u) * ((x u : ℝ) - x v) := by
  let d := (x u : ℝ) - x v
  have nn : 0 ≤ d := sub_nonneg.mpr (hx.anti uv)
  have vol : (base D).real (Ioo u v) ≤ v - u := calc
      _ ≤ volume.real (Ioo u v) :=
        ENNReal.toReal_mono (by simp [Real.volume_Ioo]) (Measure.restrict_le_self _)
      _ = _ := by rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr uv)]
  have err : ∫ t, (Ioo u v).indicator (fun _ => d) t ∂(base D) ≤ (v - u) * d := by
    rw [integral_indicator_const _ measurableSet_Ioo]
    exact mul_le_mul_of_nonneg_right vol nn
  refine le_trans ?_ (add_le_add le_rfl err)
  rw [bill, hy.transfer (hinge_cont b), ← integral_const_mul, share, share]
  have l := ((hy.integ b).const_mul d)
  have r := (integrable_const (μ := base D) d).indicator (measurableSet_Ioo (a := u) (b := v))
  rw [← integral_add l (hx.integ_mul hy ..), ← integral_add (hx.integ_mul hy ..) r]
  refine integral_mono (l.add (hx.integ_mul hy ..)) ((hx.integ_mul hy ..).add r) ?_
  intro t
  change d * hinge b (y t) + hinge (x u) (x t) * hinge b (y t) ≤
    hinge (x v) (x t) * hinge b (y t) + (Ioo u v).indicator (fun _ => d) t
  by_cases h : t ∈ Ioo u v
  · rw [indicator_of_mem h, add_comm _ d]
    have le : hinge (x u) (x t) ≤ hinge (x v) (x t) :=
      max_le_max (sub_le_sub le_rfl (hx.anti uv)) le_rfl
    exact add_le_add (mul_le_of_le_one_right nn (hinge_one ..))
      (mul_le_mul_of_nonneg_right le (hinge_nn ..))
  rw [indicator_of_notMem h, add_zero, ← add_mul]
  rcases le_or_gt t u with tu|ut
  · have ge {w} (tw : t ≤ w) : hinge (x w) (x t) = (x t : ℝ) - x w :=
      max_eq_left (sub_nonneg.mpr (hx.anti tw))
    rw [ge tu, ge (tu.trans uv)]
    unfold d; apply le_of_eq; ring
  · have vt : v ≤ t := le_of_not_gt fun tv => h ⟨ut, tv⟩
    rw [show hinge b (y t) = 0 from max_eq_right (sub_nonpos.mpr ((hy.anti vt).trans hb)),
      mul_zero, mul_zero]

theorem cost (hx : Quantile D μ x) (hy : Quantile D ν y) (P : unitInterval → unitInterval → ℝ)
    (left : ∀ a c b : unitInterval, c ≤ a →
      P c b - P a b ≤ ((a : ℝ) - c) * bill ν b)
    (right : ∀ a b c : unitInterval, c ≤ b →
      P a c - P a b ≤ ((b : ℝ) - c) * bill μ a) :
    P 0 0 - P 1 1 ≤ ∫ t, (x t : ℝ) * (y t : ℝ) ∂(base D) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / 2
  let F t := P (x t) (y t) - share D x y (x t) (y t) + δ * ((x t : ℝ) + (y t : ℝ))
  have hstep (u v : ℝ) (e : v - u = δ) : F v ≤ F u := by
    have le : u ≤ v := sub_nonneg.mp (e.symm ▸ (by dsimp [δ]; positivity : 0 ≤ δ))
    have X := hx.step hy le (hy.anti le)
    have Y := hy.step hx le le_rfl
    rw [e] at X Y
    rw [share_comm D y, share_comm D y] at Y
    dsimp only [F]
    linarith only [X, Y, left _ _ (y u) (hx.anti le), right (x v) _ _ (hy.anti le)]
  have many (n : ℕ) : F (n * δ - 1) ≤ F (-1) := by
    induction n with
    | zero => simp
    | succ n ih => exact le_trans (hstep _ _ (by push_cast; ring)) ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((D + 1) / δ)
  have v : D < n * δ - 1 := (lt_sub_iff_add_lt).mpr ((div_lt_iff₀ (by dsimp [δ]; positivity)).mp hn)
  have u : (-1 : ℝ) < 0 := by norm_num
  have h := many n
  dsimp only [F] at h
  rw [hx.high _ u, hy.high _ u, hx.low _ v, hy.low _ v, share_zero, share_one] at h
  simp [δ] at h
  linarith only [h]

private lemma floor_of_imp (hx : Quantile D μ x) (hy : Quantile D ν y)
    (a b : unitInterval) (h : ∀ t, a < x t → b ≤ y t) :
    (b : ℝ) * bill μ a ≤ share D x y 0 0 := by
  rw [bill, hx.transfer (hinge_cont a), ← integral_const_mul]
  apply integral_mono ((hx.integ a).const_mul _) (hx.integ_mul hy 0 0)
  intro t
  have e (z : unitInterval) : hinge 0 z = z := by simp [hinge, z.2.1]
  change (b : ℝ) * hinge a (x t) ≤ hinge 0 (x t) * hinge 0 (y t)
  rw [e, e, mul_comm]
  rcases lt_or_ge a (x t) with lt|ge
  · exact mul_le_mul (hinge_le ..) (h t lt) b.2.1 (x t).2.1
  · rw [show hinge a (x t) = 0 from max_eq_right (sub_nonpos.mpr ge), zero_mul]
    exact mul_nonneg (x t).2.1 (y t).2.1

lemma handshake (hx : Quantile D μ x) (hy : Quantile D ν y) (a b : unitInterval) :
    min ((b : ℝ) * bill μ a) ((a : ℝ) * bill ν b) ≤ ∫ t, (x t : ℝ) * (y t : ℝ) ∂(base D) := by
  rw [← share_zero]
  by_cases h : ∀ t, a < x t → b ≤ y t
  · exact min_le_of_left_le (hx.floor_of_imp hy _ _ h)
  · rw [share_comm]
    refine min_le_of_right_le (hy.floor_of_imp hx _ _ ?_)
    push Not at h
    obtain ⟨u, hu, hu'⟩ := h
    exact fun t ht => hu.le.trans (hx.anti (le_of_not_gt fun lt =>
      (hu'.trans ht).not_ge (hy.anti lt.le)))

lemma bounded_mem (hx : Quantile D μ x) (p) : MemLp (fun t => (x t : ℝ)) p (base D) := by
  refine MemLp.of_bound (measurable_subtype_coe.comp hx.anti.measurable).aestronglyMeasurable
    1 (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (x t).2.1]; exact (x t).2.2

lemma holder (hx : Quantile D μ x) (hy : Quantile D ν y) {p q : ℝ} (pq : p.HolderConjugate q) :
    ∫ t, (x t : ℝ) * (y t : ℝ) ∂(base D) ≤
      (∫ z : unitInterval, (z : ℝ) ^ p ∂μ) ^ (1 / p) *
        (∫ z : unitInterval, (z : ℝ) ^ q ∂ν) ^ (1 / q) := by
  have c (a : ℝ) (h : 0 ≤ a) : Continuous (fun z : unitInterval => (z : ℝ) ^ a) :=
    continuous_subtype_val.rpow_const (fun _ => Or.inr h)
  rw [hx.transfer (c p pq.nonneg), hy.transfer (c q pq.symm.nonneg)]
  exact integral_mul_le_Lp_mul_Lq_of_nonneg pq
    (Eventually.of_forall fun t => (x t).2.1) (Eventually.of_forall fun t => (y t).2.1)
    (hx.bounded_mem _) (hy.bounded_mem _)

end Quantile

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rear
