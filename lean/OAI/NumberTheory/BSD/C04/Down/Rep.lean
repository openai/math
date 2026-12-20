module

public import OAI.NumberTheory.BSD.C04.Down.Measure
import OAI.NumberTheory.HeckeWeil.AR.Rank

/-! # Down-set representation lemmas -/

@[expose] public section
noncomputable section

open Filter Topology Set MeasureTheory OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04

variable {ι : Type} [Fintype ι] {h : ℝ} {a : ι → ℝ}

lemma ageMeasure_restrict {H : ℝ} (hh : 0 < h) (hH : h ≤ H) :
    (ageMeasure H a).restrict {x | x.1 < h} = ENNReal.ofReal (h/H) • ageMeasure h a := by
  have e : {x : Age ι | x.1 < h} ∩ ageBox H a = ageBox h a := by
    ext x
    simp only [mem_inter_iff, mem_ofPred, mem_ageBox, mem_Ioo]
    exact ⟨fun ⟨hx, ⟨hp, _⟩, hy⟩ ↦ ⟨⟨hp,hx⟩,hy⟩,
      fun ⟨⟨hp,hx⟩,hy⟩ ↦ ⟨hx, ⟨hp,hx.trans_le hH⟩,hy⟩⟩
  rw [ageMeasure_eq, ageMeasure_eq, Measure.restrict_smul,
    Measure.restrict_restrict (measurableSet_lt measurable_fst measurable_const), e, smul_smul,
    ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hh.le (hh.le.trans hH)), div_eq_inv_mul,
    mul_assoc H⁻¹, mul_inv_cancel₀ hh.ne', mul_one]

lemma ageMeasure_real_restrict {H : ℝ} (hh : 0 < h) (hH : h ≤ H) (s : Set (Age ι)) :
    (ageMeasure H a).real (s ∩ {x | x.1 < h}) = (ageMeasure h a).real s * (h/H) := by
  rw [Measure.real_def, ← Measure.restrict_apply' (measurableSet_lt measurable_fst measurable_const),
    ageMeasure_restrict hh hH, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hh.le (hh.le.trans hH)), mul_comm]
  rfl

private lemma seq_cover {κ : Sort*} [Nonempty κ] (f : κ → Set (Age ι)) :
    ∃ g : ℕ → κ, ⋃ i, f i ⊆ closure (⋃ n, f (g n)) := by
  let S := ⋃ i, f i
  rcases isEmpty_or_nonempty S with h|h
  · exact ⟨fun _ ↦ Classical.arbitrary _, fun x hx ↦ isEmptyElim (α := S) ⟨x,hx⟩⟩
  choose g hg using fun n ↦ mem_iUnion.mp (TopologicalSpace.denseSeq S n).property
  refine ⟨g, fun x hx ↦ ?_⟩
  refine closure_mono ?_ (image_closure_subset_closure_image continuous_subtype_val
    ⟨_, TopologicalSpace.denseRange_denseSeq S ⟨x,hx⟩, rfl⟩)
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact mem_iUnion.mpr ⟨n, hg n⟩

namespace DownRep

variable {L : Type*} [RankLat L] (D : DownRep h a L) {s t : LowerSet (Age ι)}

lemma cut_mono : Monotone D.cut := fun s t e ↦
  sup_eq_right.mp <| (D.cut_sup s t).symm.trans (congrArg _ (sup_eq_right.mpr e))

@[simp] lemma cut_bot : D.cut ⊥ = ⊥ := by
  rw [← len_eq_zero, D.len_cut]
  simp

private lemma eq_of_len {x y : L} (hxy : x ≤ y) (hy : len y ≤ len x) : x = y :=
  by_contra fun h ↦ (strictMono_len (lt_of_le_of_ne hxy h)).not_ge hy

lemma cut_le_ae (h : ∀ᵐ x ∂ageMeasure h a, x ∈ s → x ∈ t) : D.cut s ≤ D.cut t := by
  suffices D.cut (s ⊓ t) = D.cut s from this ▸ D.cut_mono inf_le_right
  refine eq_of_len (D.cut_mono inf_le_left) ?_
  rw [D.len_cut s, D.len_cut (s ⊓ t)]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae ?_)) (len_nonneg _)
  exact h.mono fun _ e hs ↦ ⟨hs, e hs⟩

lemma cut_eq_ae (h : ∀ᵐ x ∂ageMeasure h a, x ∈ s ↔ x ∈ t) : D.cut s = D.cut t :=
  le_antisymm (D.cut_le_ae (h.mono fun _ e ↦ e.mp)) (D.cut_le_ae (h.mono fun _ e ↦ e.mpr))

lemma cut_le (e : ∀ x ∈ ageBox h a, x ∈ s → x ∈ t) : D.cut s ≤ D.cut t :=
  D.cut_le_ae ((ageMeasure_ae h a).mono e)

lemma cut_eq (e : ∀ x ∈ ageBox h a, x ∈ s ↔ x ∈ t) : D.cut s = D.cut t :=
  D.cut_eq_ae ((ageMeasure_ae h a).mono e)

lemma cut_iSup {κ : Sort*} (s : κ → LowerSet (Age ι)) :
    D.cut (⨆ i, s i) = ⨆ i, D.cut (s i) := by
  rcases isEmpty_or_nonempty κ with hκ|hκ
  · rw [iSup_of_empty, iSup_of_empty, cut_bot]
  symm
  refine eq_of_len (iSup_le fun i ↦ D.cut_mono (le_iSup s i)) ?_
  obtain ⟨g, hg⟩ := seq_cover fun i ↦ (s i : Set (Age ι))
  let r : ℕ → LowerSet (Age ι) :=
    Nat.rec (s (g 0)) (fun n t ↦ t ⊔ s (g (n+1)))
  have hm : Monotone r := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have hsub : (⨆ i, s i : LowerSet (Age ι)).carrier ⊆
      closure ((⨆ n, r n : LowerSet (Age ι)) : Set (Age ι)) := by
    refine Subset.trans ?_ (hg.trans (closure_mono (iUnion_subset fun n ↦ ?_)))
    · exact subset_of_eq (LowerSet.coe_iSup s)
    · change s (g n) ≤ ⨆ n, r n
      exact le_trans (by cases n; exact le_rfl; exact le_sup_right) (le_iSup r n)
  refine le_trans (len_mono (D.cut_le_ae (t := ⨆ n, r n) ?_)) ?_
  · refine ae_iff.mpr (measure_mono_null ?_ (age_null_frontier (iSup r).lower))
    intro x hx
    obtain ⟨hx, hn⟩ := Classical.not_imp.mp hx
    exact ⟨hsub hx, fun hi ↦ hn (interior_subset hi)⟩
  have ht : Tendsto (fun n ↦ len (D.cut (r n))) atTop (𝓝 (len (D.cut (⨆ n, r n)))) := by
    simp_rw [D.len_cut (s := r _), D.len_cut (s := ⨆ n, r n), LowerSet.coe_iSup]
    exact tendsto_const_nhds.mul <| (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp <|
      tendsto_measure_iUnion_atTop (s := fun n : ℕ ↦ (r n).carrier) (fun _ _ e ↦ hm e)
  refine le_of_tendsto ht (Eventually.of_forall fun n ↦ len_mono ?_)
  induction n with
  | zero => exact le_iSup (fun i ↦ D.cut (s i)) (g 0)
  | succ n ih =>
    change D.cut (r n ⊔ _) ≤ _
    rw [D.cut_sup]
    exact sup_le ih (le_iSup (fun i ↦ D.cut (s i)) _)

lemma cut_iInf {κ : Sort*} [Nonempty κ] (s : κ → LowerSet (Age ι)) :
    D.cut (⨅ i, s i) = ⨅ i, D.cut (s i) := by
  refine eq_of_len (le_iInf fun i ↦ D.cut_mono (iInf_le s i)) ?_
  obtain ⟨g, hg⟩ := seq_cover fun i ↦ (s i : Set (Age ι))ᶜ
  let r : ℕ → LowerSet (Age ι) :=
    Nat.rec (s (g 0)) (fun n t ↦ t ⊓ s (g (n+1)))
  have hm : Antitone r := antitone_nat_of_succ_le fun _ ↦ inf_le_left
  have hsub : (⨅ i, s i : LowerSet (Age ι)).carrierᶜ ⊆
      closure (((⨅ n, r n : LowerSet (Age ι)) : Set (Age ι))ᶜ) := by
    refine Subset.trans ?_ (hg.trans (closure_mono (iUnion_subset fun n ↦ ?_)))
    · change ((⨅ i, s i : LowerSet (Age ι)) : Set (Age ι))ᶜ ⊆ _
      rw [LowerSet.coe_iInf, compl_iInter]
    · refine compl_subset_compl.mpr ?_
      change (⨅ n, r n) ≤ s (g n)
      exact le_trans (iInf_le r n) (by cases n; exact le_rfl; exact inf_le_right)
  have ee : D.cut (iInf r) ≤ D.cut (iInf s) := by
    apply D.cut_le_ae
    filter_upwards [age_ae_mem_interior (iInf r)] with x hx
    intro hm
    by_contra hn
    rw [closure_compl] at hsub
    exact hsub hn (hx hm)
  refine le_trans ?_ (len_mono ee)
  have ht : Tendsto (fun n ↦ len (D.cut (r n))) atTop (𝓝 (len (D.cut (⨅ n, r n)))) := by
    simp_rw [D.len_cut (s := r _), D.len_cut (s := ⨅ n, r n), LowerSet.coe_iInf]
    exact tendsto_const_nhds.mul <| (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp <|
      tendsto_measure_iInter_atTop (s := fun n : ℕ ↦ (r n).carrier)
        (fun _ ↦ age_lower_nullMeasurableSet _) (fun _ _ e ↦ hm e) ⟨0,measure_ne_top _ _⟩
  refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ len_mono ?_)
  induction n with
  | zero => exact iInf_le (fun i ↦ D.cut (s i)) (g 0)
  | succ n ih =>
    change _ ≤ D.cut (r n ⊓ _)
    rw [D.cut_inf]
    exact le_inf ih (iInf_le (fun i ↦ D.cut (s i)) _)

lemma cut_rect (z : Age ι) :
    D.cut (Age.rect z) =
      D.cut (Age.uPrefix z.1) ⊓ ⨅ i, D.cut (Age.yPrefix i (z.2 i)) := by
  rw [Age.rect, D.cut_inf]
  rcases isEmpty_or_nonempty ι with _|_
  · rw [iInf_of_empty, iInf_of_empty, inf_eq_left.mpr (D.cut_mono le_top), inf_top_eq]
  · rw [D.cut_iInf]

lemma cut_iSup_rect (s : LowerSet (Age ι)) :
    D.cut s = ⨆ z ∈ ageBox h a, ⨆ (_ : z ∈ s), D.cut (Age.rect z) := by
  apply le_antisymm
  · simp_rw [← D.cut_iSup]
    apply D.cut_le_ae
    filter_upwards [Age.corners_cover h a s] with x hx
    intro hm
    obtain ⟨n, z, hz, hx⟩ := hx hm
    obtain ⟨hb, hs⟩ := Age.corners_spec hz
    simp only [LowerSet.mem_iSup_iff]
    exact ⟨z,hb,hs,hx⟩
  · exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hz ↦ D.cut_mono (Age.rect_le hz)

lemma ext_prefix (E : DownRep h a L)
    (hu : ∀ t, D.cut (Age.uPrefix t) = E.cut (Age.uPrefix t))
    (hy : ∀ i t, D.cut (Age.yPrefix i t) = E.cut (Age.yPrefix i t)) :
    D = E := by
  apply DownRep.ext
  funext s
  rw [D.cut_iSup_rect s, E.cut_iSup_rect s]
  simp_rw [cut_rect, hu, hy]

end DownRep
end OAI.NumberTheory.BSD.C04
