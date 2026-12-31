module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthMean
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw.SupportLaw

/-! Two tools to prove atomic depth identities. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw

open Arith _root_.MeasureTheory Profile Filter Topology Set
open scoped ENNReal

variable {B : Base} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G} (law : m.ContactLaw)
  {v : B.R.Place} {f : TimeGroup G → ℝ}

include law

/-- Sum any lower bounds on separate atoms. -/
lemma tsum_atoms_le {ι : Type*} (e : v.Eval) {z : ι → TimeGroup G}
    (hz : Function.Injective z) (hf : InCone m.intensity f) :
    (∑' i, m.contactDepth e (({z i} : Set _).indicator f)) ≤ m.contactDepth e f := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  classical
  induction s using Finset.induction generalizing f with
  | empty => rw [Finset.sum_empty]; exact zero_le
  | @insert i s hi ih =>
    let u := ({z i} : Set (TimeGroup G))
    have hu : MeasurableSet u := measurableSet_singleton _
    have hd := law.depth_add e (hf.indicator hu) (hf.indicator hu.compl)
    rw [indicator_add_compl_eq_piecewise, piecewise_same] at hd
    rw [Finset.sum_insert hi, hd]
    refine add_le_add le_rfl ?_
    refine le_of_eq_of_le ?_ (ih (hf.indicator hu.compl))
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : ({z j} : Set _) ⊆ uᶜ :=
      singleton_subset_iff.mpr (fun he => hi (hz (mem_singleton_iff.mp he) ▸ hj))
    rw [indicator_indicator, inter_eq_left.mpr h]
variable [TotalOnKit B.R]

/-- If all depth supports at a place miss an open set, every input supported
there gives depth zero. This uses the budget bound on shrinking remainders. -/
lemma depth_zero_on_open (hw : v.weight = 1) {U} (hu : IsOpen U) (h1 : 1 ∉ U)
    (hs : ∀ e : v.Eval, Disjoint (m.depthSupport e) U)
    (hf : InCone m.intensity f) (hfu : ∀ z ∉ U, f z = 0) (e : v.Eval) :
    m.contactDepth e f = 0 := by
  have : LocallyCompactSpace U := hu.locallyCompactSpace
  have haux (n : ℕ) : ∃ g, InCone m.intensity g ∧
      (∀ e : v.Eval, m.contactDepth e g = 0) ∧
      (∀ z ∈ compactCovering U n, g z = n) := by
    have hc := (isCompact_compactCovering U n).image continuous_subtype_val
    have hcu := Set.image_subset_iff.mpr (fun z (_ : z ∈ compactCovering U n) =>
      (show z ∈ Subtype.val ⁻¹' U from z.property))
    obtain ⟨a,ha,-,ha₁,hsub⟩ := ContactTest.exists_bump hc (fun h => h1 (hcu h)) hu hcu
    refine ⟨((n : NNReal) • a : Profile G), law.cone (ha.smul _), fun e' => ?_,
      fun z hz => ?_⟩
    · rw [law.depth_smul_test e' ha,
        law.depth_zero_of_disjoint e' ha ((hs e').mono_right hsub), mul_zero]
    · rw [Profile.smul_apply, ha₁ _ (mem_image_of_mem _ hz), mul_one, NNReal.coe_natCast]
  choose g hg hzero hgc using haux
  have hlim (z : TimeGroup G) : ∀ᶠ n in atTop, f z ≤ g n z := by
    by_cases hz : z ∈ U
    · let y : U := ⟨z,hz⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (show y ∈ ⋃ n, compactCovering U n from by
        rw [iUnion_compactCovering]; trivial)
      filter_upwards [eventually_ge_atTop i,
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f z))] with n hn hn'
      exact hn'.trans (hgc n y (compactCovering_subset _ hn hi)).ge
    · exact Eventually.of_forall (fun n => (hfu z hz).le.trans ((hg n).nonneg z))
  have hmin (n) : InCone m.intensity (f ⊓ g n) :=
    ⟨le_inf hf.nonneg (hg n).nonneg, hf.integrable.inf (hg n).integrable⟩
  have hd (n) := hf.sub (hmin n) inf_le_left
  have ht : Tendsto (fun n => ∫ z, (f - (f ⊓ g n)) z ∂m.intensity) atTop (𝓝 0) := by
    rw [← integral_zero (α := TimeGroup G) (G := ℝ) (μ := m.intensity)]
    refine tendsto_integral_of_dominated_convergence f
      (fun n => (hd n).integrable.aestronglyMeasurable)
      hf.integrable (fun n => Eventually.of_forall (fun z => ?_))
      (Eventually.of_forall (fun z => ?_))
    · rw [Real.norm_eq_abs, abs_of_nonneg ((hd n).nonneg z)]
      exact sub_le_self _ ((hmin n).nonneg z)
    · refine tendsto_const_nhds.congr' ((hlim z).mono (fun n hn => ?_))
      exact (sub_eq_zero.mpr (inf_eq_left.mpr hn).symm).symm
  refine law.depth_zero_of_mean (le_antisymm ?_ zero_le) e
  rw [← ENNReal.ofReal_zero]
  refine ge_of_tendsto (ENNReal.tendsto_ofReal ht)
    (Eventually.of_forall (fun n => ?_))
  have hm : m.depthMean v (f ⊓ g n) ≤ 0 := by
    refine (law.mean_mono v (hmin n) (hg n)
      (Eventually.of_forall (show f ⊓ g n ≤ g n from inf_le_right))).trans ?_
    simp only [depthMean, hzero, lintegral_zero, le_refl]
  have ha := law.mean_add v (hd n) (hmin n)
  rw [sub_add_cancel, le_antisymm hm zero_le, add_zero] at ha
  rw [ha, (hd n).integral_eq]
  exact law.mean_le hw (hd n)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw
