module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Visit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Aim
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Collision
import OAI.NumberTheory.Langlands.Profile.Margin

/-!
# Sampling for an upper test

For `transfer:focus-slopes` and `transfer:finite`. We choose routes of
total duration almost the scaled mass of a profile, on which a low
condition by that profile implies (after specialization) the focal
condition. We arrange also a support and depth bound suitable for `Reach`.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource.Good

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  [T2Space G] [SecondCountableTopology G]
  {k : KernelSource R G} (hk : k.Good s m) {f : Profile G}

include hk

lemma survey [GermExactAPI] {ι : Type*} {l : Filter ι}
    {w : ι → ℝ} {F : ι → Profile G} {z : TimeGroup G} (h : k.Aims l w z F)
    (hf : LowerSemicontinuous f.toFun) {a : ℝ} (ha : a < scale z * f.mass) :
    ∀ᶠ i in l, 0 ≤ w i → ∃ r : ℝ → s.Route, Sample.Visit r ∧
      (∀ᶠ n in atTop, a ≤ (r n).duration) ∧
      ∀ γ : ReturnGerm P, γ.Selected s → ∃ d,
        (∀ᶠ j in γ.filter, (r j.1).depth j.2 = d) ∧
        (0 < d →
          d ≤ m * (scale z * f (z * (γ.theta s)⁻¹)) ∧
          γ.bar (k.T (w i)) d (fun n => k.ker (w i) (f.right (tauBack n))) ≤
            γ.bar (k.T (w i)) d fun _ => k.ker (w i) (F i)) := by
  have hm := hk.sample.pos
  obtain ⟨q, hq, hq', haq⟩ : ∃ q > 0, q < scale z ∧ a < q * f.mass := by
    have h₁ : ∀ᶠ x in 𝓝[<] (scale z), 0 < x :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (scale_pos z))
    have h₂ : ∀ᶠ x in 𝓝[<] (scale z), x < scale z := self_mem_nhdsWithin
    exact (h₁.and (h₂.and ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.mul_const f.mass)).eventually (lt_mem_nhds ha)))).exists
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp
    (((Profile.continuous_mass.tendsto f).const_mul q).eventually (lt_mem_nhds haq))
  obtain ⟨c, hc, hc'⟩ := Profile.exists_margin hf hε
  have hac : a < q * c.mass := hε' hc'
  obtain ⟨δ,hδ,hδ'⟩ := hc.uniform_left
  let g θ := m * (q * c (z*θ⁻¹))
  let b θ := m * (q * (c (z*θ⁻¹)+δ/2))
  have cc := hc.continuous
  have gc : Continuous g := by unfold g; fun_prop
  have bc : Continuous b := by unfold b; fun_prop
  let φ := (Homeomorph.inv _).trans (Homeomorph.mulLeft z)
  have hφ : tsupport g ⊆ φ ⁻¹' tsupport c := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage φ.continuous)
    exact fun θ hθ => subset_closure
      (show c (z*θ⁻¹) ≠ 0 from fun h => hθ (by simp [g, h]))
  have gk := (φ.isCompact_preimage.mpr c.hasCompactSupport).of_isClosed_subset
    (isClosed_tsupport _) hφ
  have gi : m * a < ∫ θ, g θ ∂kappa G := by
    unfold g
    rw [integral_const_mul, integral_const_mul, integral_inv_eq_self (fun θ => c (z*θ)),
      integral_mul_left_eq_self]
    exact mul_lt_mul_of_pos_left hac hm
  obtain ⟨r,hr,hdur,hg⟩ := hk.sample.exists_visit gc gk gc bc
    (fun _ _ => ⟨le_rfl, mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (half_pos hδ)) hq) hm⟩) gi
  have hz : ∀ᶠ y in 𝓝 z, q ≤ scale y ∧
      ∀ θ : TimeGroup G, z*θ⁻¹ ∈ tsupport c → c (z*θ⁻¹) + δ ≤ f (y*θ⁻¹) := by
    have hy : Tendsto (fun y => y*z⁻¹) (𝓝 z) (𝓝 1) := by
      simpa using (continuous_id.tendsto z) |>.mul_const z⁻¹
    filter_upwards [(continuous_scale.tendsto z).eventually (le_mem_nhds hq'),
      hy.eventually hδ'] with y h₁ h₂
    exact ⟨h₁, fun θ hθ => by simpa using (h₂ _ hθ).le⟩
  filter_upwards [h.support hz, h.le (half_pos hδ)] with i hi hi'
  intro hw
  refine ⟨r,hr,hdur, fun γ hγ => ?_⟩
  obtain ⟨d, hd, hd'⟩ := hg γ
  refine ⟨d, hd, fun hpos => ?_⟩
  obtain ⟨hx, _, hb⟩ := hd' hpos
  let θ := γ.theta s
  have hx' : z*θ⁻¹ ∈ tsupport c := hφ hx
  have hdepth (y : TimeGroup G) (hy : q ≤ scale y) : d ≤ m * (scale y * (c (z*θ⁻¹)+δ/2)) :=
    hb.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hy (add_nonneg (c.nonneg _) (half_pos hδ).le)) hm.le)
  constructor
  · exact (hdepth z hq'.le).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        ((add_le_add le_rfl (half_le_self hδ.le)).trans (hz.self_of_nhds.2 θ hx'))
        (scale_pos _).le) hm.le)
  · have hl : (fun n => k.ker (w i) (f.right (tauBack n))) =
        k.low (w i) θ (f.right θ) := by
      funext n
      rw [low, ← Profile.right_mul, mul_inv_cancel_left]
    rw [hl]
    apply hk.low_le_high hw hγ hpos
    intro y hy
    obtain ⟨hy',hy''⟩ := hi (show y ∈ Function.support (F i) from hy.ne')
    have he : d / m / scale y ≤ c (z*θ⁻¹)+δ/2 :=
      (div_le_iff₀' (scale_pos y)).mpr ((div_le_iff₀' hm).mpr (hdepth y hy'))
    apply (add_le_add (hi' y) he).trans
    rw [show δ/2 + (c (z*θ⁻¹)+δ/2) = c (z*θ⁻¹)+δ by ring]
    exact hy'' θ hx'

end KernelSource.Good

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]

omit [CompactSpace G] in
lemma disjoint_tauBack (f g : Profile G) :
    ∀ᶠ n in atTop,
      Disjoint (Function.support f) (Function.support (g.right (tauBack n))) := by
  let L (z : TimeGroup G) := z.1.toAdd
  have hc : Continuous L := continuous_fst
  obtain ⟨a,ha⟩ := (IsCompact.image f.hasCompactSupport hc).bddBelow
  obtain ⟨b,hb⟩ := (IsCompact.image g.hasCompactSupport hc).bddAbove
  filter_upwards [eventually_gt_atTop (b-a)] with n hn
  refine Set.disjoint_left.mpr (fun z hz hz' => ?_)
  have h₁ : a ≤ L z := ha ⟨_, subset_closure hz, rfl⟩
  have h₂ : L (z * (tauBack n)⁻¹) ≤ b := hb ⟨_, subset_closure hz', rfl⟩
  rw [show L (z * (tauBack n)⁻¹) = L z + n by simp [L]] at h₂
  linarith

namespace KernelSource.RankLaws

variable {R : Arith} {k : KernelSource R G} {w : ℝ} {f g : Profile G}

lemma ker_disjoint (hk : k.RankLaws) (hle : f.mass + g.mass ≤ w)
    (hd : Disjoint (Function.support f) (Function.support g)) :
    k.ker w f ⊔ k.ker w g = ⊤ := by
  have e : f ⊓ g = 0 := by
    ext z
    rw [Profile.inf_apply, Profile.zero_apply]
    by_cases hx : f z = 0
    · rw [hx]; exact min_eq_left (g.nonneg z)
    · have hy : g z = 0 := not_not.mp (fun hy => Set.disjoint_left.mp hd hx hy)
      rw [hy]; exact min_eq_right (f.nonneg z)
  rw [← Profile.mass_sup_of_disjoint hd] at hle
  rw [← hk.ker_inf hle, e, hk.ker_zero ((Profile.mass_nonneg _).trans hle)]

lemma ker_tauBack (hk : k.RankLaws) (hle : f.mass + g.mass ≤ w) :
    ∀ᶠ n in atTop, k.ker w f ⊔ k.ker w (g.right (tauBack n)) = ⊤ :=
  (disjoint_tauBack f g).mono fun _ hd => hk.ker_disjoint (by simpa) hd

end KernelSource.RankLaws
end OAI.NumberTheory.Langlands.ArithmeticIntersections
