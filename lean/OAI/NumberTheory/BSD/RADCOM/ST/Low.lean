module
public import OAI.NumberTheory.BSD.RADCOM.ST.SepTheory
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Dense

/-!
# Approximating profiles and low translates by regular profiles
-/

open Filter Set MeasureTheory
open scoped Topology

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.ST

open Profile

variable {G : QGroup}

/-- Shave off thickness δ (when positive). -/
def shave (P : Profile G) (δ : ℝ) : Profile G :=
  P.mkBelow (fun z => max (P z - max δ 0) 0) (fun _ => le_max_right ..)
    (fun z => max_le (sub_le_self _ (le_max_right ..)) (P.nonneg z))
    ((P.measurable.sub measurable_const).max measurable_const)

lemma shave_apply (P : Profile G) {δ : ℝ} (hδ : 0 ≤ δ) (z : Z G) :
    shave P δ z = max (P z - δ) 0 := by
  change max (P z - max δ 0) 0 = _
  rw [max_eq_left hδ]

lemma shave_le (P : Profile G) (δ : ℝ) : shave P δ ≤ P :=
  fun z => max_le (sub_le_self _ (le_max_right ..)) (P.nonneg z)

lemma continuous_shave {P : Profile G} (hP : Continuous P) (δ : ℝ) :
    Continuous (shave P δ) :=
  (hP.sub continuous_const).max continuous_const

lemma shave_below {P : Profile G} (hP : Continuous P) {δ : ℝ} (hδ : 0 < δ) :
    shave P δ ≪ₚ P := by
  have h : IsClosed {x : Z G × ℝ | 0 ≤ x.2 ∧ x.2 ≤ P x.1 - δ} :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd ((hP.comp continuous_fst).sub continuous_const))
  refine (closure_minimal ?_ h).trans ?_
  · rintro x ⟨hx, hx'⟩
    rw [shave_apply _ hδ.le, lt_max_iff] at hx'
    exact ⟨hx, (hx'.resolve_right hx.not_gt).le⟩
  · rintro x ⟨hx, hx'⟩
    exact ⟨hx, hx'.trans_lt (sub_lt_self _ hδ)⟩

lemma tendsto_shave_integral (P : Profile G) (μ : Measure (Z G)) [IsFiniteMeasureOnCompacts μ] :
    Tendsto (fun δ => ∫ z, shave P δ z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, P z ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence P
    (.of_forall (fun δ => (shave P δ).measurable.aestronglyMeasurable)) ?_
    (P.integrable' μ) (.of_forall (fun z => ?_))
  · refine .of_forall fun δ => .of_forall fun z => ?_
    rw [Real.norm_of_nonneg ((shave P δ).nonneg _)]
    exact shave_le P δ z
  · have hc : Continuous (fun δ => shave P δ z) :=
      (continuous_const.sub (continuous_id.max continuous_const)).max continuous_const
    simpa [shave_apply _ le_rfl, P.nonneg z] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

namespace SepTheory

variable {w : ℝ} {i : Intensity G} {reg : Profile G → Prop}
    {charge : Box → Profile G → EReal} {cost : Profile G → EReal}
    (T : SepTheory w i reg charge cost)
include T

/-- Cost-controlled regular approximations from below. -/
lemma approxBelow {P : Profile G} (hP : Continuous P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Profile G, Q ≤ P ∧ (∀ z, P z ≤ Q z + δ) ∧ reg Q ∧
      ∃ C : ℝ, cost Q ≤ C := by
  obtain ⟨D, hD⟩ := T.interpolate hP.lowerSemicontinuous (shave_below hP hδ)
  obtain ⟨Q, _, hy, hq, hr, hc⟩ := hD 0
  rw [Z.tau_zero, rt_one] at hr hc
  refine ⟨Q, hq, fun z => ?_, hr, _, hc⟩
  refine sub_le_iff_le_add.mp (le_trans ?_ (hy z))
  rw [shave_apply _ hδ.le]; exact le_max_left ..

theorem exp_approx (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ t : ℝ, ∃ Q : Profile G, Q.Lsc ∧ reg Q ∧
        dist (P.rt (Z.tau t)) Q < ε ∧ cost Q ≤ ↑(D * Real.exp t : ℝ) := by
  obtain ⟨S, hS, hPS⟩ := Profile.dense_continuous.exists_dist_lt P (half_pos hε)
  change Continuous S at hS
  have hlim : Tendsto (fun δ => (shave S δ).mass) (𝓝[>] 0) (𝓝 S.mass) :=
    tendsto_shave_integral S _
  obtain ⟨δ, hδ, h⟩ : ∃ δ : ℝ, 0 < δ ∧ S.mass - ε/2 < (shave S δ).mass :=
    (eventually_mem_nhdsWithin.and (hlim.eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hε))))).exists
  obtain ⟨D, hD⟩ := T.interpolate hS.lowerSemicontinuous (shave_below hS hδ)
  refine ⟨D, fun t => ?_⟩
  obtain ⟨Q, hl, h₁, h₂, hr, hc⟩ := hD t
  refine ⟨_, hl.rt _, hr, ?_, hc⟩
  rw [dist_rt]
  refine (dist_triangle P S Q).trans_lt ?_
  rw [dist_eq_mass_sub_of_le h₂]
  linarith [mass_mono h₁]

theorem dense_regular : Dense {P : Profile G | P.Lsc ∧ reg P} := by
  refine Metric.dense_iff.mpr fun P ε hε => ?_
  obtain ⟨D, hD⟩ := T.exp_approx P hε
  obtain ⟨Q, hl, hr, h, _⟩ := hD 0
  refine ⟨Q, ?_, hl, hr⟩
  rw [Metric.mem_ball, dist_comm]
  simpa using h

/-- Low translates are cheap (in tape cost plus metric approximation). -/
theorem low (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∃ Q : Profile G,
      dist (P.rt (Z.tau (-n))) Q < ε ∧ cost Q ≤ ↑ε := by
  obtain ⟨D, hD⟩ := T.exp_approx P hε
  have ht : Tendsto (fun n => D * Real.exp (-n)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D
  filter_upwards [ht.eventually (ge_mem_nhds hε)] with n hn
  obtain ⟨Q, _, _, h, h'⟩ := hD (-n)
  exact ⟨Q, h, h'.trans (EReal.coe_le_coe_iff.mpr hn)⟩

end SepTheory
end OAI.NumberTheory.BSD.RADCOM.ST
