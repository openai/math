module
public import OAI.NumberTheory.BSD.C07.Profile.Cell
public import OAI.NumberTheory.BSD.C09.Wave.Profile
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Approximation lemmas for profiles

* frequency variation on small balls,
* LSC majorants in L¹,
* compact step minorants in L¹,
* continuous minorants cushioned beneath LSC profiles.
-/

@[expose] public section
noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology

namespace OAI.NumberTheory.BSD

variable {G : PhaseGroup}

-- Vitali-Carathéodory clipped at an LSC ceiling.

private lemma vitali_clip {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.WeaklyRegular] [SigmaFinite μ]
    {f c : X → ℝ} (hf : Integrable f μ) (hc : LowerSemicontinuous c)
    (hfc : f ≤ c) {ε : ℝ} (he : 0 < ε) :
    ∃ h, f ≤ h ∧ h ≤ c ∧ LowerSemicontinuous h ∧ Integrable h μ ∧
      (∫ x, h x ∂μ) < (∫ x, f x ∂μ) + ε := by
  obtain ⟨g, hfg, hg, hig, hfin, hint⟩ := exists_lt_lowerSemicontinuous_integral_lt f hf he
  let h x := (min (g x) ↑(c x)).toReal
  have hgh x : ⊥ < g x := (EReal.bot_lt_coe _).trans (hfg x)
  have eq x : (h x : EReal) = min (g x) ↑(c x) :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_lt_top _).ne (min_le_right ..))
      (lt_min (hgh x) (EReal.bot_lt_coe _)).ne'
  have hfh : f ≤ h := by
    intro x
    rw [← EReal.coe_le_coe_iff, eq]
    exact le_min (hfg x).le (EReal.coe_le_coe_iff.mpr (hfc x))
  have hh : LowerSemicontinuous h := by
    intro x b hb
    rw [gt_iff_lt, ← EReal.coe_lt_coe_iff, eq, lt_min_iff, EReal.coe_lt_coe_iff] at hb
    filter_upwards [hg x b hb.1, hc x b hb.2] with y hy hy'
    rw [gt_iff_lt, ← EReal.coe_lt_coe_iff, eq]
    exact lt_min hy (EReal.coe_lt_coe_iff.mpr hy')
  have hae : h ≤ᵐ[μ] fun x => (g x).toReal := by
    filter_upwards [hfin] with x hx
    rw [← EReal.coe_le_coe_iff, eq, EReal.coe_toReal hx.ne (hgh x).ne']
    exact min_le_left ..
  have hi := integrable_of_le_of_le hh.measurable.aestronglyMeasurable
    (Eventually.of_forall hfh) hae hf hig
  refine ⟨h, hfh, ?_, hh, hi, (integral_mono_ae hi hig hae).trans_lt hint⟩
  intro x
  rw [← EReal.coe_le_coe_iff, eq]
  exact min_le_right ..

namespace Z

variable (G)

/-- On a sufficiently small cell, frequency variation can be absorbed by any fixed
positive thickness slack, uniformly in the position of the cell. -/
lemma exists_freq_mesh (H : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {x y : Z G}, dist x y ≤ δ → ∀ {a : ℝ}, 0 ≤ a → a ≤ H →
      x.freq * a ≤ y.freq * (a + ε) := by
  have he' : (1 : Z G).freq < 1 + ε / (|H| + 1) := by rw [freq_one]; cash
  obtain ⟨d, hd, h⟩ := Metric.mem_nhds_iff.mp
    (continuous_freq.continuousAt.eventually (gt_mem_nhds he'))
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro x y hxy a ha haH
  have hx : x / y ∈ ball (1 : Z G) d := by
    rw [mem_ball, ← div_self' y, dist_div_right]
    exact hxy.trans_lt (half_lt_self hd)
  have hr : (x / y).freq < 1 + ε / (|H| + 1) := h hx
  rw [freq_div] at hr
  cash only [he, ha, haH, hr, y.freq_pos]

end Z

namespace BCell

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

lemma IsPartition.induction {U : BCell X} {S} (h : U.IsPartition S) (P : BCell X → Prop)
    (bot : P ⊥)
    (sup : ∀ V W : BCell X, Disjoint V W → P V → P W → P (V ⊔ W))
    (base : ∀ V ∈ S, P V) : P U := by
  classical
  rw [← h.cover]
  have hd : (S : Set (BCell X)).PairwiseDisjoint id := h.disjoint
  clear h
  induction S using Finset.induction with
  | empty => simpa using bot
  | insert V S hV ih =>
    rw [Finset.coe_insert, pairwiseDisjoint_insert] at hd
    rw [Finset.sup_insert]
    exact sup _ _ (Finset.disjoint_sup_right.mpr fun _ hW =>
      hd.2 _ hW (ne_of_mem_of_not_mem hW hV).symm)
      (base _ (Finset.mem_insert_self ..))
      (ih (fun W hW => base _ (Finset.mem_insert_of_mem hW)) hd.1)

variable [ProperSpace X] [BorelSpace X]

private lemma compactInduction {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] (U : BCell X) {f : X → ℝ} (hf : Measurable f)
    (hb : IsBounded (f '' (U : Set X))) (hi : Integrable f μ) {d ε : ℝ} (hd : 0 < d)
    (H : BCell X → ℝ → Prop) (bot : H ⊥ 0)
    (sup : ∀ (V W : BCell X) a b, Disjoint V W → H V a → H W b → H (V ⊔ W) (a + b))
    (box : ∀ (V : BCell X) t, IsCompact (V : Set X) → (V : Set X).Nonempty →
      V.diam ≤ d → 0 < t → (∀ x ∈ V, t < f x) → H V (μ.real V * t))
    (he : 0 < ε) :
    ∃ V ≤ U, ∃ a, H V a ∧ (∫ x in U, f x ∂μ) < a + ε := by
  obtain ⟨δ, hδ, hδd, hδε⟩ : ∃ δ > 0, δ ≤ d ∧ 3 * δ * μ.real U < ε :=
    ⟨min d (ε / (3 * μ.real U + 1)), by cash [@measureReal_nonneg _ _ μ U],
      min_le_left .., by cash [@measureReal_nonneg _ _ μ U]⟩
  obtain ⟨S, hS, hSd, hosc⟩ := U.exists_partition_small hf hb hδ
  let P (W : BCell X) := ∃ V ≤ W, ∃ a, H V a ∧
    (∫ x in W, f x ∂μ) ≤ a + 3 * δ * μ.real W
  suffices P U from by
    obtain ⟨V, hV, a, h, ha⟩ := this
    exact ⟨V, hV, a, h, by cash only [ha, hδε]⟩
  apply hS.induction P
  · exact ⟨⊥, bot_le, 0, bot, by simp⟩
  · rintro V W h ⟨V', hV, a, hVa, ha⟩ ⟨W', hW, b, hWb, hb'⟩
    refine ⟨V' ⊔ W', sup_le_sup hV hW, a + b,
      sup _ _ _ _ (h.mono hV hW) hVa hWb, ?_⟩
    have ds := (V.disjoint_coe W).mpr h
    rw [coe_sup, setIntegral_union ds W.measurableSet hi.integrableOn hi.integrableOn,
      measureReal_union ds W.measurableSet (V.finite μ) (W.finite μ)]
    cash only [ha, hb']
  · intro W hW
    by_cases hg : (∫ x in W, f x ∂μ) ≤ 0 + 3 * δ * μ.real W
    · exact ⟨⊥, bot_le, 0, bot, hg⟩
    obtain ⟨x, hx⟩ := hS.nonempty W hW
    let t := f x - δ
    have up : (∫ y in W, f y ∂μ) ≤ μ.real W * (t + 2 * δ) := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on hi.integrableOn (integrableOn_const (W.finite μ))
        W.measurableSet fun y hy => by cash only [hosc W hW x hx y hy]
    have hw : 0 < μ.real W := by cash only [@measureReal_nonneg _ _ μ W, up, hg]
    have ht : 0 < t := by cash only [hw, hg, up, hδ]
    obtain ⟨V, hV, hc, hv⟩ := W.exists_compact_subcell μ
      (show 0 < δ * μ.real W / t by positivity)
    have bound : (∫ y in W, f y ∂μ) ≤ μ.real V * t + 3 * δ * μ.real W := by
      cash only [up, hv, ht]
    refine ⟨V, hV, _, box V t hc ?_ ((diam_mono hV).trans ((hSd W hW).trans hδd)) ht ?_, bound⟩
    · rw [nonempty_iff_ne_empty]
      intro e
      rw [e, measureReal_empty] at bound
      cash only [hg, bound]
    · intro y hy
      cash only [hosc W hW x hx y (hV hy)]

end BCell

namespace Profile

variable (P Q : Profile G)

/-- Pointwise support as a bounded cell. -/
def patch : BCell (Z G) := ⟨_, measurableSet_support P.measurable, P.support_isBounded⟩

lemma coe_patch : (P.patch : Set (Z G)) = Function.support P := rfl

@[simp] lemma mem_patch (x : Z G) : x ∈ P.patch ↔ 0 < P x := P.mem_support x

lemma patch_mono : Monotone (patch (G := G)) := by
  intro P Q h x hx
  exact (mem_patch ..).mpr (((mem_patch ..).mp hx).trans_le (h x))

@[simp] lemma patch_sup : (P ⊔ Q).patch = P.patch ⊔ Q.patch := by ext; simp

@[simp] lemma patch_inf : (P ⊓ Q).patch = P.patch ⊓ Q.patch := by ext; simp

@[simp] lemma patch_zero : (0 : Profile G).patch = ⊥ := by ext; simp

lemma patch_eq_bot : P.patch = ⊥ ↔ P = 0 := by
  constructor
  · intro h
    ext x
    by_contra hx
    have : x ∈ P.patch := hx
    rw [h] at this
    exact BCell.notMem_bot _ this
  · rintro rfl
    exact patch_zero

@[simp] lemma disjoint_patch : Disjoint P.patch Q.patch ↔ Disjoint P Q := by
  rw [disjoint_iff, ← patch_inf, patch_eq_bot, disjoint_iff]
  rfl

end Profile

namespace BCell

open Profile

variable (U : BCell (Z G)) {a b : ℝ} {x : Z G}

lemma box_of_mem (ha : 0 ≤ a) (hx : x ∈ U) : box (U : Set (Z G)) a x = a := by
  rw [box_apply _ _ U.measurableSet U.isBounded, indicator_of_mem hx, max_eq_left ha]

lemma box_of_notMem (hx : x ∉ U) : box (U : Set (Z G)) a x = 0 := by
  rw [box_apply _ _ U.measurableSet U.isBounded, indicator_of_notMem hx]

lemma patch_box (ha : 0 < a) : (box (U : Set (Z G)) a).patch = U := by
  ext x
  by_cases hx : x ∈ U
  · simp [U.box_of_mem ha.le hx, ha, hx]
  · simp [U.box_of_notMem hx, hx]

lemma box_le {P : Profile G} : box (U : Set (Z G)) a ≤ P ↔ ∀ z ∈ U, a ≤ P z := by
  simp only [Profile.le_def, box_apply _ _ U.measurableSet U.isBounded]
  refine forall_congr' fun z => ?_
  by_cases hz : z ∈ (U : Set (Z G))
  · rw [indicator_of_mem hz]
    simp [show z ∈ U from hz]
  · rw [indicator_of_notMem hz]
    simp [show z ∉ U from hz]

lemma box_zero : box (U : Set (Z G)) 0 = 0 :=
  le_antisymm (U.box_le.mpr fun _ _ => le_rfl) bot_le

lemma box_mass (ha : 0 ≤ a) : (box (U : Set (Z G)) a).mass = (κ G).real U * a := by
  rw [mass_box _ U.measurableSet U.isBounded, max_eq_left ha]

lemma box_mono (h : a ≤ b) : box (U : Set (Z G)) a ≤ box U b := by
  rw [box_le]
  intro z hz
  rw [box_apply _ _ U.measurableSet U.isBounded, indicator_of_mem hz]
  exact le_max_of_le_left h

end BCell

namespace Profile

/-- Compact-step induction for arbitrary profiles.

Together with `IsClosed.closure_subset` or `mem_closure_iff_frequently`, allows reduction
of assertions stable under disjoint sup and limits to boxes of small diameter and strictly
inside in thickness on compact cells.
-/
theorem mem_closure_of_boxes (P : Profile G) (H : Profile G → Prop)
    (zero : H 0)
    (sup : ∀ A B, A ≤ P → B ≤ P → Disjoint A B → H A → H B → H (A ⊔ B))
    {d : ℝ} (hd : 0 < d)
    (cell : ∀ (V : BCell (Z G)) (a : ℝ), IsCompact (V : Set (Z G)) →
      (V : Set (Z G)).Nonempty → V.diam ≤ d → 0 < a →
      (∀ x ∈ V, a < P x) → H (box V a)) :
    P ∈ closure {A | A ≤ P ∧ H A} := by
  rw [Metric.mem_closure_iff]
  intro ε he
  have hb : IsBounded (P '' (P.patch : Set (Z G))) :=
    (isCompact_Icc (a := (0:ℝ)) (b := P.height)).isBounded.subset
      (by rintro _ ⟨x, _, rfl⟩; exact ⟨P.nonneg x, P.le_height x⟩)
  refine (show _ → _ from ?_)
    (BCell.compactInduction P.patch P.measurable hb P.integrable hd
      (fun W a => ∃ A, A ≤ P ∧ H A ∧ W = A.patch ∧ a = A.mass)
      ⟨0, bot_le, zero, by simp, by simp⟩ ?_ ?_ he)
  · rintro ⟨_, _, _, ⟨A, hP, hA, rfl, rfl⟩, h⟩
    refine ⟨A, ⟨hP, hA⟩, ?_⟩
    rw [dist_comm, dist_of_le hP]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => not_ne_iff.mp hx : ∀ x ∉ P.patch, P x = 0)] at h
    change P.mass < _ at h
    cash only [h]
  · rintro _ _ _ _ h ⟨A, hA, hA', rfl, rfl⟩ ⟨B, hB, hB', rfl, rfl⟩
    have h' := (A.disjoint_patch B).mp h
    refine ⟨_, sup_le hA hB, sup A B hA hB h' hA' hB', by simp, ?_⟩
    rw [← mass_sup_add_mass_inf, show A ⊓ B = 0 from h'.eq_bot, mass_zero, add_zero]
  · intro V a hc hn hd' ha hlo
    exact ⟨box V a, V.box_le.mpr fun x hx => (hlo x hx).le, cell V a hc hn hd' ha hlo,
      (V.patch_box ha).symm, (V.box_mass ha.le).symm⟩

/-- LSC majorant below a prescribed LSC ceiling. -/
theorem exists_lsc_between (P : Profile G) {C : Profile G} (hc : C.Lsc)
    (hpc : P ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : Profile G, Q.Lsc ∧ P ≤ Q ∧ Q ≤ C ∧ dist P Q < ε := by
  obtain ⟨h, hph, hhc, hl, _, hi⟩ := vitali_clip P.integrable hc hpc he
  let Q := C.ofLE h hl.measurable (fun x => (P.nonneg x).trans (hph x)) hhc
  refine ⟨Q, hl, hph, hhc, ?_⟩
  change Q.mass < P.mass + ε at hi
  rw [dist_of_le (show P ≤ Q from hph)]
  cash only [hi]

theorem exists_lsc_ceiling (P : Profile G) :
    ∃ C : Profile G, C.Lsc ∧ P ≤ C := by
  obtain ⟨d, h⟩ := P.support_isBounded.subset_ball (1 : Z G)
  refine ⟨box (ball 1 d) P.height, lsc_box _ isOpen_ball, fun x => ?_⟩
  rcases (P.nonneg x).eq_or_lt with hx | hx
  · exact hx.ge.trans (nonneg _ _)
  rw [box_apply _ _ measurableSet_ball isBounded_ball, indicator_of_mem (h hx.ne')]
  exact (P.le_height x).trans (le_max_left ..)

/-- Exhaust LSC profiles via continuous cushioned profiles. -/
theorem Lsc.exists_exhaustion {P : Profile G} (h : P.Lsc) :
    ∃ Q : ℕ → Profile G, Monotone Q ∧ (∀ n, Continuous (Q n)) ∧
      (∀ n, Q n ≤ P) ∧ (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 (P x))) ∧
      Tendsto Q atTop (𝓝 P) ∧
      ∀ n, ∃ δ > 0, ∀ x y, 0 < Q n x → dist x y ≤ δ → Q n x + δ ≤ P y := by
  obtain ⟨g, hm, hc, hp, hl, ht, hδ⟩ := exists_minorants h P.nonneg
  let Q (n : ℕ) := P.ofLE _ (hc n).measurable (hp n) (hl n)
  refine ⟨Q, hm, hc, hl, ht, ?_, hδ⟩
  have hmass : Tendsto (fun n => (Q n).mass) atTop (𝓝 P.mass) :=
    tendsto_integral_of_dominated_convergence P
      (fun n => (Q n).measurable.aestronglyMeasurable) P.integrable
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((Q n).nonneg x)]
        exact hl n x)
      (Eventually.of_forall ht)
  rw [tendsto_iff_dist_tendsto_zero]
  have eq n := dist_of_le (show Q n ≤ P from hl n)
  simpa only [eq, sub_self] using hmass.const_sub P.mass

theorem exists_continuous_inside (P : Profile G) {C : Profile G} (hc : C.Lsc)
    (hpc : P ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : Profile G, Continuous Q ∧ Q ≤ C ∧ dist P Q < ε ∧
      ∃ δ > 0, ∀ x y, 0 < Q x → dist x y ≤ δ → Q x + δ ≤ C y := by
  obtain ⟨R, hR, _, hrc, hpr⟩ := P.exists_lsc_between hc hpc he
  obtain ⟨Q, _, hQ, hl, _, ht, hi⟩ := hR.exists_exhaustion
  obtain ⟨n, hn⟩ := ((tendsto_const_nhds.dist ht).eventually (gt_mem_nhds hpr)).exists
  obtain ⟨δ, hd, hh⟩ := hi n
  exact ⟨Q n, hQ n, (hl n).trans hrc, hn,
    δ, hd, fun x y hx hy => (hh x y hx hy).trans (hrc y)⟩

theorem dense_continuous : Dense {P : Profile G | Continuous P} := by
  intro P
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨C, hc, hpc⟩ := P.exists_lsc_ceiling
  obtain ⟨Q, hQ, _, h, _⟩ := P.exists_continuous_inside hc hpc he
  exact ⟨Q, hQ, h⟩

theorem dense_lsc : Dense {P : Profile G | P.Lsc} :=
  dense_continuous.mono fun _ h => Continuous.lowerSemicontinuous h

end Profile
end OAI.NumberTheory.BSD
