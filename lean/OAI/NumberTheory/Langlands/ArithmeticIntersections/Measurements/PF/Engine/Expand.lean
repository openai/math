module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.Staging
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.StageForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.ToModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Bands
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Expanding the truncation band

Scalar loss integrals translating between actual profiles and the mask
ones. We need the two different directions:
* mid: actual with masking offset, covered by truncated (for desired
  offset first pay drift);
* leaking and measured: truncated covered by actual.

Loss off-band vanishes. On-band there is exact agreement at mid,
and one-sided inequality in the other cases since leakage only lowers
profiles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Mask _root_.MeasureTheory Filter
open scoped ENNReal Topology

namespace Band

def grow (z : ℕ) : Band where
  near := ((z : ℝ) + 1)⁻¹
  far := z + 2
  pos := by positivity
  lt := by
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) z]

lemma grow_near (z) : (grow z).near ≤ 1 :=
  inv_le_one_of_one_le₀ (by simp)

lemma grow_far : Tendsto (fun z => (grow z).far) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

def core (B : Band) : Set Plane :=
  {q | |q.im| ∈ Set.Ioo B.near B.far}

private lemma eventually_core :
    ∀ᵐ q : Plane ∂Λ Plane, ∀ᶠ z in atTop, q ∈ (grow z).core := by
  have hn : Tendsto (fun z => (grow z).near) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [ae_im_ne_zero] with q hq
  exact (hn.eventually (gt_mem_nhds (abs_pos.mpr hq))).and (grow_far.eventually
    (eventually_gt_atTop _))

private lemma tail (f : ℕ → Plane → ℝ) (h : Plane → ℝ≥0∞) (hm : Measurable h)
    (hint : ∫⁻ q, h q ∂Λ Plane < ⊤)
    (major : ∀ z q, ENNReal.ofReal (f z q) ≤ h q)
    (vanish : ∀ z q, q ∈ (grow z).core → f z q ≤ 0) :
    Tendsto (fun z => ∫⁻ q, ENNReal.ofReal (f z q) ∂Λ Plane) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun z => ∫⁻ q, (grow z).coreᶜ.indicator h q ∂Λ Plane) _ (fun _ => zero_le)
  · intro z
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ (grow z).core
    · exact (ENNReal.ofReal_of_nonpos (vanish _ _ hq)).trans_le zero_le
    · exact (major z q).trans_eq (Set.indicator_of_mem (Set.mem_compl hq) h).symm
  rw [← lintegral_zero (μ := Λ Plane)]
  refine tendsto_lintegral_of_dominated_convergence h ?_ ?_ hint.ne ?_
  · intro z
    exact hm.indicator ((isOpen_Ioo.preimage Complex.continuous_im.abs).measurableSet.compl)
  · exact fun _ => .of_forall fun _ => Set.indicator_le_self _ _ _
  · filter_upwards [eventually_core] with q hq
    exact tendsto_nhds_of_eventually_eq
      (hq.mono fun z hz => Set.indicator_of_notMem (by simpa using hz) _)

end Band

namespace Plan
variable {I J W L : Type} {K : GField}
variable (p : Plan I J W L K)

/-- Actual profile. -/
def profile (a : ℝ) (v : I → ℝ) (i : I) (q : Plane) :=
  a * p.m.f i q + v i

abbrev midProfile := p.profile p.t p.shift

def loss [Fintype I] (a : ℝ) (f g : I → Plane → ℝ) : ℝ≥0∞ :=
  ∑ i, ∫⁻ q, ENNReal.ofReal (f i q - max (g i q) (a * p.m.g q)) ∂Λ Plane

private lemma core_band {B : Band} {q : Plane} (h : q ∈ B.core) (a v d) :
    ∃ s, q ∈ (p.stage B a v d).band s := by
  change |q.im| ∈ Set.Ioo _ _ at h
  by_cases hq : 0 ≤ q.im
  · rw [abs_of_nonneg hq] at h
    exact ⟨true,h⟩
  · rw [abs_of_neg (lt_of_not_ge hq)] at h
    exact ⟨false, neg_lt.mp h.2, lt_neg.mp h.1⟩

namespace Valid

variable [Fintype I] [Fintype J]
variable [Nonempty J] [Finite W] [Nonempty W]
variable {p} (hp : p.Valid)
include hp

lemma mid_loss : Tendsto (fun z =>
    p.loss p.t p.midProfile (p.mid (Band.grow z)).trunc) atTop (𝓝 0) := by
  let m := p.m.raise p.η
  unfold loss
  rw [show (0 : ℝ≥0∞) = ∑ _ : I, (0 : ℝ≥0∞) by simp]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine Band.tail _ (fun q => ENNReal.ofReal p.t * ENNReal.ofReal (m.f i q - m.g q))
    ?_ ?_ ?_ ?_
  · exact measurable_const.mul (((m.continuous_f i).sub m.continuous_g).measurable.ennreal_ofReal)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hp.model.raise hp.gap).excess_lt i)
  · intro z q
    rw [← ENNReal.ofReal_mul hp.t_pos.le]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (sub_le_sub le_rfl (le_max_right ..)) ?_
    change p.t * p.m.f i q + p.shift i - p.t * p.m.g q ≤
      p.t * ((p.m.raise _).f i q - p.m.g q)
    rw [p.m.raise_f]
    linarith [(hp.small i).2,hp.collar i,hp.b_pos i]
  · intro z q hq
    obtain ⟨s,hs⟩ := p.core_band hq p.t p.shift 0
    rw [(hp.mid_valid _).trunc_band i hs]
    rw [mid,p.profile_flat _ hp.t_pos.le]
    exact sub_nonpos.mpr (le_max_left _ _)

private lemma loss_left_of {a d} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : ∀ B, (p.stage B a 0 d).Valid) :
    Tendsto (fun z => p.loss a (p.stage (Band.grow z) a 0 d).trunc (p.profile a 0))
      atTop (𝓝 0) := by
  unfold loss
  rw [show (0 : ℝ≥0∞) = ∑ _ : I, (0 : ℝ≥0∞) by simp]
  refine tendsto_finsetSum _ fun i _ => ?_
  let r := p.stage (Band.grow 0) a 0 d
  let S := {q : Plane | |q.im| ≤ 1}
  let g := S.indicator (fun q => (r.head i q)⁺)
  have hs : MeasurableSet S := (isClosed_le Complex.continuous_im.abs continuous_const).measurableSet
  have gi : Integrable g (Λ Plane) :=
    (integrable_indicator_iff hs).mpr
      (Λ_integrableOn_affine_pos_band S 1 (fun _ hx => hx) r.point ((h _).h_neg i))
  have gm : Measurable g :=
    ((r.continuous_head i).max continuous_const).measurable.indicator hs
  have hb {z s q} (hq : q ∈ (p.stage (Band.grow z) a 0 d).band s) :
      (p.stage (Band.grow z) a 0 d).trunc i q -
        max (p.profile a 0 i q) (a * p.m.g q) ≤ 0 := by
    rw [(h _).trunc_band i hq]
    exact sub_nonpos.mpr (le_max_of_le_left
      (p.profile_le _ ha _ _ (fun _ _ _ => mul_nonneg hd (hp.T_pos ..).le) i s q))
  refine Band.tail _ _ gm.ennreal_ofReal gi.lintegral_lt_top ?_ ?_
  · intro z q
    have hg : 0 ≤ g q := Set.indicator_nonneg (fun _ _ => posPart_nonneg _) _
    apply ENNReal.ofReal_le_ofReal
    by_cases hq : ∃ s, q ∈ (p.stage (Band.grow z) a 0 d).band s
    · obtain ⟨s,hs⟩ := hq
      exact (hb hs).trans hg
    refine le_trans (sub_le_self _ (le_max_of_le_right
      (mul_nonneg ha (hp.model.g_nonneg q)))) ?_
    by_cases hq' : |q.im| < (Band.grow z).near
    · rw [Config.trunc_center _ i hq']
      unfold g
      rw [Set.indicator_of_mem (show q ∈ S from hq'.le.trans (Band.grow_near z))]
      exact le_posPart _
    · rw [Config.trunc_eq_zero _ i hq' (not_exists.mp hq)]
      exact hg
  · intro z q hq
    obtain ⟨s,hs⟩ := p.core_band hq a 0 d
    exact hb hs

lemma left_loss : Tendsto (fun z =>
    p.loss p.t (p.left (Band.grow z)).trunc (p.profile p.t 0)) atTop (𝓝 0) :=
  hp.loss_left_of hp.t_pos.le hp.ρ_pos.le hp.left_valid

lemma base_loss {a} (ha : 0 < a) : Tendsto (fun z =>
    p.loss a (p.base (Band.grow z) a).trunc (p.profile a 0)) atTop (𝓝 0) :=
  hp.loss_left_of ha.le le_rfl (fun B => hp.base_valid B ha)

end Valid
end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
