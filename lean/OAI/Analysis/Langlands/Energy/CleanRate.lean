module

public import OAI.Analysis.Langlands.Energy.Clean
public import OAI.Analysis.Langlands.Energy.MeshAPI
import OAI.MeasureTheory.Langlands.BoundaryBasic
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.LieAlg.LieExp

/-! Clean jumps via logarithmic tails, at controlled cells. -/

public section

namespace OAI.Analysis.Langlands.Energy

open MeasureTheory.Langlands NumberTheory.Langlands

noncomputable section

open _root_.MeasureTheory TimeGroup Real Set
open scoped Topology

variable {G₀ : Type} [Group G₀] [TopologicalSpace G₀] [IsCompactLie G₀]

private lemma expBox_nhds {r : ℝ} (hr : 0 < r) : expBox r ∈ 𝓝 (1 : TimeGroup G₀) := by
  have he : ∀ᶠ y : G₀ in 𝓝 1, ∃ X, ‖X‖ ≤ r ∧ LieAlg.exp X = y := by
    rw [← LieAlg.map_nhds_exp, Filter.eventually_map]
    filter_upwards [Metric.closedBall_mem_nhds (0 : LieAlg G₀) hr] with X hX
    exact ⟨X, by simpa using hX, rfl⟩
  have ht : ∀ᶠ z : TimeGroup G₀ in 𝓝 1, |z.1.toAdd| < r :=
    continuous_fst.toAdd.abs.continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [ht, continuous_snd.continuousAt.eventually he]
    with _ ht' he' using ⟨ht'.le, he'⟩

variable [MeasurableSpace G₀] [BorelSpace G₀] {α : Type}

/-- Power control, in exponential notation. -/
structure Rate (label : TimeGroup G₀ → α) (D b : ℝ) : Prop where
  one_le : 1 ≤ D
  nonneg : 0 ≤ b
  bound (x u : ℝ) (hu : 1 ≤ u) :
    kappa G₀ (unstable label x (exp (-(D*(u+b))))) ≤ ENNReal.ofReal (exp (-u))

lemma Control.rate {label : TimeGroup G₀ → α} {b} (h : Control label b) :
    Rate label 1 b where
  one_le := le_rfl
  nonneg := h.nonneg
  bound x u hu := by
    have hb := h.nonneg
    rw [one_mul]
    apply (h.bound x (exp_pos _) (exp_le_one_iff.mpr (by linarith))).trans
    rw [← exp_add, show b + -(u+b) = -u by ring]

private lemma thin_unstable {C : Set G₀} {B γ} (h : ThinBoundary C B γ) (x : ℝ) {r : ℝ}
    (hr : 0 < r) :
    kappa G₀ (unstable (fun z ↦ z.2 ∈ C) x r) ≤ ENNReal.ofReal (B * r ^ γ) := by
  have hs : unstable (fun z ↦ z.2 ∈ C) x r ⊆
      (Multiplicative.toAdd ⁻¹' Icc x (x+1)) ×ˢ boundaryTube C r := by
    rintro z ⟨hz, w, ⟨-, X, hX, he⟩, ne⟩
    refine ⟨hz, boundaryTube_of_change X hX ?_⟩
    rw [he, Prod.snd_mul, Prod.snd_inv, mul_inv_cancel_left]
    exact fun hi => ne (propext hi.symm)
  apply (measure_mono hs).trans
  rw [kappa, Measure.prod_prod,
    preserving_toAdd.measure_preimage measurableSet_Icc.nullMeasurableSet,
    volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, one_mul]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (h.bound hr))

lemma rate_thin {C : Set G₀} {B γ} (h : ThinBoundary C B γ) :
    Rate (fun z ↦ z.2 ∈ C) (max 1 ((1+B)/γ)) 0 where
  one_le := le_max_left ..
  nonneg := le_rfl
  bound x u hu := by
    apply (thin_unstable h x (exp_pos _)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [← exp_mul]
    have hb : B ≤ exp B := by linarith [add_one_le_exp B]
    apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp, add_zero]
    have hd := (div_le_iff₀ h.pos).mp (le_max_right 1 ((1+B)/γ))
    nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ u by linarith), h.one_le]

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]
  {p : G →ₜ* G₀} {Ω : Measure (TimeGroup G)}
  {label : TimeGroup G₀ → α} {D b d A : ℝ} {q : G →ₜ* H}

private lemma Rate.tidy (h : Rate label D b) (hp : Function.Surjective p)
    {u : ℝ} (hu : 1 ≤ u) (q : G →ₜ* H) :
    Tidy (fun z ↦ (label (TimeGroup.map p z), q z.2)) u
      ((TimeGroup.map p ⁻¹' expBox (exp (-(D*(u+b))))) ∩ {z | q z.2 = 1}) where
  nhds := by
    apply Filter.inter_mem
    · exact (map_continuous _).continuousAt (by rw [map_one]; exact expBox_nhds (exp_pos _))
    · exact (isOpen_discrete ({1} : Set H) |>.preimage ((map_continuous q).comp continuous_snd))
        |>.mem_nhds (show q 1 = 1 from map_one _)
  short z hz := by
    apply hz.1.1.trans
    rw [exp_le_exp]
    nlinarith [h.one_le,h.nonneg]
  stable x := by
    apply le_trans _ (((kappa_preserving p hp).measure_preimage_le _).trans (h.bound x u hu))
    apply measure_mono
    rintro w ⟨hw,z,⟨hz,hq⟩,hne⟩
    refine ⟨hw,TimeGroup.map p (w*z), ?_, fun he ↦ hne (Prod.ext he ?_)⟩
    · rwa [map_mul, inv_mul_cancel_left]
    · change q (w.2 * z.2) = q w.2
      rw [map_mul, show q z.2 = 1 from hq, mul_one]

lemma Rate.clean (h : Rate label D b) (hp : Function.Surjective p)
    (hA : 0 ≤ A) (ht : TailBound Ω p A) (hd : 0 ≤ d)
    (hq : Ω {z | |z.1.toAdd| ≤ 1 ∧ q z.2 ≠ 1} ≤ ENNReal.ofReal (A * (1+d))) :
    Clean Ω (fun z ↦ (label (TimeGroup.map p z), q z.2)) (A * (D+2)) (b+d) where
  A_nonneg := by have := h.one_le; positivity
  L_nonneg := add_nonneg h.nonneg hd
  tidy u hu := by
    refine ⟨_, h.tidy hp hu q, ?_⟩
    rw [Set.sdiff_inter]
    apply (measure_union_le ..).trans
    have hD := h.one_le
    have hb := h.nonneg
    have hdu : 0 ≤ D * (u+b) := by positivity
    apply (add_le_add
      (ht _ (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr hdu))) hq).trans
    rw [log_div (by norm_num) (exp_pos _).ne', log_exp, sub_neg_eq_add,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      nlinarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]) hA

end
end OAI.Analysis.Langlands.Energy
