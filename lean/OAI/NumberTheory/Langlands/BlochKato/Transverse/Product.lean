module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Rectangle tests

Compare two measures on a product via rectangles.
We use a strengthened induction predicate to pass inequality (not
only equality) via π-system induction.

Then an a.e. bound on a rate by a gauge reading, given integrated
patch budgets and localization on the horizontal coordinate.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open MeasureTheory MeasurableSpace Filter Set
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

section Rect

variable (m n : Measure (X × Y))

private def Pass (s : Set (X × Y)) :=
  MeasurableSet s ∧ ∀ a, MeasurableSet a → ∀ b, MeasurableSet b →
    m (s ∩ a ×ˢ b) ≤ n (s ∩ a ×ˢ b)

private def Splits (t : Set (X × Y)) :=
  ∀ s, Pass m n s → Pass m n (s ∩ t) ∧ Pass m n (s ∩ tᶜ)

variable {m n} {s t : Set (X × Y)}

private lemma Pass.union (h : Pass m n s) (k : Pass m n t) (d : Disjoint s t) :
    Pass m n (s ∪ t) := by
  refine ⟨h.1.union k.1, fun a ha b hb => ?_⟩
  rw [union_inter_distrib_right]
  refine (measure_union_le ..).trans ((add_le_add (h.2 a ha b hb) (k.2 a ha b hb)).trans_eq ?_)
  exact (measure_union (d.mono inter_subset_left inter_subset_left)
    (k.1.inter (ha.prod hb))).symm

private lemma Pass.rect (h : Pass m n s) {a b} (ha : MeasurableSet a) (hb : MeasurableSet b) :
    Pass m n (s ∩ a ×ˢ b) := by
  refine ⟨h.1.inter (ha.prod hb), fun c hc d hd => ?_⟩
  rw [inter_assoc, prod_inter_prod]
  exact h.2 _ (ha.inter hc) _ (hb.inter hd)

private lemma Splits.union (h : Splits m n t) {u} (k : Splits m n u) :
    Splits m n (t ∪ u) := by
  intro s hs
  obtain ⟨h1,h2⟩ := h s hs
  obtain ⟨h3,h4⟩ := k _ h2
  rw [compl_union,← inter_assoc _ _ uᶜ,
      show s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ tᶜ ∩ u) by grind]
  exact ⟨h1.union h3 (disjoint_compl_right.mono inter_subset_right
    (inter_subset_left.trans inter_subset_right)),h4⟩

private lemma Splits.biUnion [IsFiniteMeasure n] {f : ℕ → Set (X × Y)}
    (hf : Monotone f) (h : ∀ i, Splits m n (f i)) :
    Splits m n (⋃ i, f i) := by
  intro s hs
  rw [inter_iUnion,compl_iUnion, inter_iInter]
  constructor
  · refine ⟨.iUnion fun i => (h i _ hs).1.1, fun a ha b hb => ?_⟩
    have mono : Monotone fun i => s ∩ f i ∩ a ×ˢ b :=
      fun _ _ e => inter_subset_inter_left _ (inter_subset_inter_right _ (hf e))
    rw [iUnion_inter, mono.measure_iUnion,mono.measure_iUnion]
    exact iSup_mono fun i => (h i _ hs).1.2 _ ha _ hb
  · refine ⟨.iInter fun i => (h i _ hs).2.1, fun a ha b hb => ?_⟩
    have mono : Antitone fun i => s ∩ (f i)ᶜ ∩ a ×ˢ b :=
      fun _ _ e => inter_subset_inter_left _ (inter_subset_inter_right _ (compl_subset_compl.mpr (hf e)))
    rw [iInter_inter]
    exact ge_of_tendsto (tendsto_measure_iInter_atTop
      (fun i => ((h i _ hs).2.1.inter (ha.prod hb)).nullMeasurableSet) mono ⟨0,measure_ne_top _ _⟩)
      (.of_forall fun i => (measure_mono (iInter_subset _ i)).trans ((h i _ hs).2.2 _ ha _ hb))

private lemma splits [IsFiniteMeasure n] (ht : MeasurableSet t) : Splits m n t := by
  induction t, ht using induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    intro s hs
    simp only [inter_empty, compl_empty, inter_univ]
    exact ⟨⟨.empty,by simp⟩,hs⟩
  | basic t ht =>
    obtain ⟨a,(ha : MeasurableSet a),b,(hb : MeasurableSet b),rfl⟩ := ht
    intro s hs
    refine ⟨hs.rect ha hb,?_⟩
    rw [show (a ×ˢ b)ᶜ = a ×ˢ bᶜ ∪ aᶜ ×ˢ univ by ext; simp; tauto, inter_union_distrib_left]
    exact (hs.rect ha hb.compl).union (hs.rect ha.compl .univ)
      (disjoint_left.mpr fun _ h1 h2 => h2.2.1 h1.2.1)
  | compl t _ ih =>
    intro s hs
    rw [compl_compl]
    exact (ih s hs).symm
  | iUnion f _ _ ih =>
    rw [← iUnion_accumulate]
    refine Splits.biUnion (monotone_accumulate) fun i => ?_
    induction i with
    | zero => simpa using ih 0
    | succ i k => rw [accumulate_succ]; exact k.union (ih _)

lemma le_of_rect [IsFiniteMeasure n]
    (h : ∀ a, MeasurableSet a → ∀ b, MeasurableSet b → m (a ×ˢ b) ≤ n (a ×ˢ b)) :
    m ≤ n := by
  have hu : Pass m n univ := ⟨.univ,by simpa⟩
  refine Measure.le_iff.mpr fun t ht => ?_
  simpa using (splits ht univ hu).1.2 univ .univ univ .univ

end Rect

variable {m : Measure Z} [SigmaFinite m]

lemma ae_le_rect {φ : Z → X × Y} (emb : MeasurableEmbedding φ)
    {f g : Z → ℝ≥0∞} (hf : AEMeasurable f m) (hg : (∫⁻ z, g z ∂m) ≠ ⊤)
    (h : ∀ a, MeasurableSet a → ∀ b, MeasurableSet b →
      (∫⁻ z in φ ⁻¹' (a ×ˢ b), f z ∂m) ≤ ∫⁻ z in φ ⁻¹' (a ×ˢ b), g z ∂m) :
    f ≤ᵐ[m] g := by
  have := isFiniteMeasure_withDensity hg
  have le : (m.withDensity f).map φ ≤ (m.withDensity g).map φ := by
    refine le_of_rect (fun a ha b hb => ?_)
    have ht := emb.measurable (ha.prod hb)
    rw [emb.map_apply, emb.map_apply, withDensity_apply _ ht, withDensity_apply _ ht]
    exact h _ ha _ hb
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hf (fun s hs _ => ?_)
  have k := Measure.le_iff'.mp le (φ '' s)
  rwa [emb.map_apply,emb.map_apply,preimage_image_eq _ emb.injective,
    withDensity_apply _ hs,withDensity_apply _ hs] at k

variable {μ : Measure X} [SFinite μ] {ν : Measure Y} [IsFiniteMeasure ν]

open scoped Topology

/-- To prove r ≤ g almost everywhere, it suffices to have budgets and
approximate localizations on horizontal patches. -/
lemma localized {x : Z → X} {y : Z → Y} (emb : MeasurableEmbedding (fun z => (x z, y z)))
    (mp : MeasurePreserving (fun z => (x z, y z)) m (μ.prod ν))
    {g : X → ℝ≥0∞} {r : Z → ℝ≥0∞} (hr : AEMeasurable r m)
    (hg : AEMeasurable g μ) (hi : (∫⁻ w, g w ∂μ) < ⊤)
    (split : ∀ a, MeasurableSet a → ∀ ε : ℝ, 0 < ε →
      ∃ (e : X → ℝ≥0∞) (g' : X → ℝ≥0∞) (r' : Z → ℝ≥0∞),
        AEMeasurable e μ ∧ (∫⁻ w, e w ∂μ) ≤ e+ ε ∧
        (∀ᵐ z ∂m, x z ∈ a → r z ≤ r' z + e (x z)) ∧
        (∀ᵐ w ∂μ, g' w ≤ a.indicator g w + e w) ∧
        ∀ b, MeasurableSet b →
          (∫⁻ z in y ⁻¹' b, r' z ∂m) ≤ (∫⁻ w, g' w ∂μ) * ν b) :
    ∀ᵐ z ∂m, r z ≤ g (x z) := by
  let φ z := (x z,y z)
  have rect {f} (hf : AEMeasurable f μ) {a b} (ha : MeasurableSet a) (hb : MeasurableSet b) :
      (∫⁻ z in φ ⁻¹' (a ×ˢ b), f (x z) ∂m) = (∫⁻ w in a, f w ∂μ) * ν b := by
    refine ((mp.restrict_preimage (ha.prod hb)).lintegral_comp_emb emb (fun u => f u.1)).trans ?_
    rw [← Measure.prod_restrict]
    simpa using (lintegral_prod_mul (ν := ν.restrict b) (μ := μ.restrict a)
      hf.restrict (aemeasurable_const (b := 1)))
  apply ae_le_rect emb hr
  · simpa using ((rect hg .univ .univ).trans_lt
      (ENNReal.mul_lt_top (by simpa) (measure_lt_top _ _))).ne
  intro a ha b hb
  let cost := (∫⁻ w in a, g w ∂μ)
  rw [rect hg ha hb]
  have l : Tendsto (fun ε => (cost + e+ ε + e+ ε) * ν b) (𝓝[>] (0:ℝ)) (𝓝 (cost * ν b)) := by
    have l' : Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using (ENNReal.Tendsto.mul_const
      ((tendsto_const_nhds (x := cost)).add l' |>.add l') (.inr (measure_ne_top ν b)))
  refine ge_of_tendsto l ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨e,g',r',he,err,h₁,h₂,h₃⟩ := split a ha ε hε
  have q : (∫⁻ w, g' w ∂μ) ≤ cost + e+ ε := by
    refine (lintegral_mono_ae h₂).trans ?_
    rw [lintegral_add_right' _ he,lintegral_indicator ha]
    exact add_le_add le_rfl err
  have qmp : Measure.QuasiMeasurePreserving x m μ :=
    Measure.quasiMeasurePreserving_fst.comp mp.quasiMeasurePreserving
  calc
    _ ≤ ∫⁻ z in φ ⁻¹' (a ×ˢ b), r' z + e (x z) ∂m :=
      lintegral_mono_ae ((ae_restrict_iff' (emb.measurable (ha.prod hb))).mpr
        (h₁.mono fun _ h hz => h hz.1))
    _ ≤ _ := by
      have m' : AEMeasurable (fun z => e (x z)) m := he.comp_quasiMeasurePreserving qmp
      rw [lintegral_add_right' _ m'.restrict, rect he ha hb, add_mul]
      exact add_le_add ((lintegral_mono' (Measure.restrict_mono (fun _ h => h.2) le_rfl) le_rfl).trans
        ((h₃ b hb).trans (mul_le_mul_left q _)))
        (mul_le_mul_left ((setLIntegral_le_lintegral _ _).trans err) _)

end OAI.NumberTheory.Langlands.BlochKato.Transverse
