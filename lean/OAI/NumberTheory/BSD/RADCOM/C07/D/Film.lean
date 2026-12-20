module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Decode
public import OAI.NumberTheory.BSD.RADCOM.C07.E.BoxProfile

/-!
# Gluing trial observations

After permanent clocks have been decoded, we have observations of the
raw phase (a quaternion; no sphericity assumption) on each box. We
package these into a common law ("film"). Adequate compatibility
hypothesis: for each subbox, mass with phase in any mask; a product
measure uniqueness argument does the rest. No disintegration needed.

To use with intensity and phase labels in a group such as `⊤`, one
can choose any measurable label preserving log-frequency ("ink").
-/

open Set MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.Trials

noncomputable section

/-- Raw phase law with prescribed marginal on log-frequency and age. -/
public structure Film where
  μ : Measure Sample
  marginal : μ.map base = volume.prod (volume.restrict (Ici 0))

namespace Film

/-! ## Crop geometry -/

@[expose] public def crop (B : Box) : Set Sample := base ⁻¹' rect B

@[expose] public def view (f : Film) (B : Box) : Measure Sample :=
  f.μ.restrict (crop B)

public lemma measurable_base : Measurable base :=
  (measurable_fst.comp measurable_fst).prodMk measurable_snd

lemma measurableSet_rect (B : Box) : MeasurableSet (rect B) :=
  measurableSet_Ioo.prod measurableSet_Ico

public lemma measurableSet_crop (B : Box) : MeasurableSet (crop B) :=
  measurableSet_rect B |>.preimage measurable_base

def half : Set (ℝ × ℝ) := univ ×ˢ Ici 0

lemma rect_half (B : Box) : rect B ⊆ half :=
  prod_mono (subset_univ _) Ico_subset_Ici_self

lemma cover : ∃ b : ℕ → Box, (⋃ n, rect (b n)) = half := by
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℚ × ℕ)
  let box (u : ℚ × ℕ) : Box :=
    ⟨Band.ofEll u.1 0.54 (by norm_num) le_rfl, u.2, Nat.cast_nonneg _⟩
  refine ⟨fun n => box (g n), subset_antisymm (iUnion_subset fun _ => rect_half _) ?_⟩
  intro x hx
  obtain ⟨q, hl, hr⟩ := exists_rat_btwn (show x.1 - 0.54 < x.1 by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt x.2
  obtain ⟨n, hn⟩ := hg (q,k)
  apply mem_iUnion.mpr
  refine ⟨n, ?_⟩
  change x ∈ rect (box (g n))
  rw [hn]
  exact ⟨⟨hr, sub_lt_iff_lt_add.mp hl⟩, hx.2, hk⟩

lemma crop_inter (A B : Box) :
    (crop A ∩ crop B) = ∅ ∨
      ∃ C, C ≤ A ∧ C ≤ B ∧ crop A ∩ crop B = crop C := by
  by_cases h : A.band.Disj B.band
  · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun _ hs =>
      disjoint_left.mp h.carrier hs.1.1 hs.2.1)
  right
  refine ⟨⟨A.band.inter B.band h, min A.h B.h, le_min A.h_nonneg B.h_nonneg⟩,
    ⟨Band.inter_le_left h, min_le_left ..⟩, ⟨Band.inter_le_right h, min_le_right ..⟩, ?_⟩
  ext
  simp only [crop, rect, mem_inter_iff, mem_preimage, mem_prod, mem_Ico,
    Band.carrier_inter, lt_min_iff]
  exact ⟨fun ⟨⟨a, z, b⟩, c, _, d⟩ => ⟨⟨a,c⟩, z,b,d⟩,
    fun ⟨⟨a,c⟩, z,b,d⟩ => ⟨⟨a, z,b⟩, c,z,d⟩⟩

/-! ## Measure uniqueness on one box -/

open MeasurableSpace in
lemma same {μ ν : Measure Sample} [IsFiniteMeasure μ] {B : Box}
    (h : ∀ ⦃A : Box⦄, A ≤ B → ∀ ⦃M : Set Zraw⦄, MeasurableSet M →
      μ (Prod.fst ⁻¹' M ∩ crop A) = ν (Prod.fst ⁻¹' M ∩ crop A)) :
    μ.restrict (crop B) = ν.restrict (crop B) := by
  have spans : IsCountablySpanning (range (Iio : ℝ → Set ℝ)) :=
    ⟨fun n => Iio (n : ℝ), fun _ => mem_range_self _,
      eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_gt x)⟩
  refine ext_of_generate_finite _
    (generateFrom_eq_prod generateFrom_measurableSet
      (borel_eq_generateFrom_Iio ℝ).symm isCountablySpanning_measurableSet spans).symm
    (isPiSystem_measurableSet.prod isPiSystem_Iio) ?_ ?_
  · rintro _ ⟨M, (hm : MeasurableSet M), _, ⟨u, rfl⟩, rfl⟩
    rw [Measure.restrict_apply (hm.prod measurableSet_Iio),
      Measure.restrict_apply (hm.prod measurableSet_Iio)]
    let A : Box := ⟨B.band, min B.h (max 0 u), le_min B.h_nonneg (le_max_left ..)⟩
    have hab : A ≤ B := ⟨le_rfl, min_le_left ..⟩
    have he : (M ×ˢ Iio u) ∩ crop B = Prod.fst ⁻¹' M ∩ crop A := by
      ext x
      simp only [crop, rect, mem_inter_iff, mem_prod, mem_preimage, mem_Iio,
        mem_Ico, base, A, lt_min_iff, lt_max_iff]
      exact ⟨fun ⟨⟨a,b⟩, c,z,d⟩ => ⟨a,c,z,d,.inr b⟩,
        fun ⟨a,c,z,d,e⟩ => ⟨⟨a, e.resolve_left (not_lt.mpr z)⟩, c,z,d⟩⟩
    rw [he]
    exact h hab hm
  · simpa using h le_rfl MeasurableSet.univ

/-! ## Cells -/

variable {C : Sheet} [C.Length]

@[expose] public def Agrees (f : Film) (c : Cell C) : Prop :=
  f.view c.box = c.law

public theorem law_crop {c : Cell C} (hc : c.Decoded) :
    ∀ᵐ s ∂c.law, s ∈ crop c.box :=
  hc.base_law.quasiMeasurePreserving.ae (ae_restrict_mem (measurableSet_rect _))

lemma overlap {c d : Cell C} (hc : c.Decoded) (hd : d.Decoded)
    (heq : ∀ ⦃A : Box⦄, A ≤ c.box → A ≤ d.box → ∀ ⦃M : Set Zraw⦄, MeasurableSet M →
      c.mass (c.mask M ⊔ c.clk A) = d.mass (d.mask M ⊔ d.clk A)) :
    c.law.restrict (crop d.box) = d.law.restrict (crop c.box) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (law_crop hc),
    ← Measure.restrict_eq_self_of_ae_mem (law_crop hd),
    Measure.restrict_restrict (measurableSet_crop _),
    Measure.restrict_restrict (measurableSet_crop _), inter_comm]
  rcases crop_inter c.box d.box with h | ⟨B,hcB,hdB,h⟩
  · rw [h, Measure.restrict_empty, Measure.restrict_empty]
  rw [h]
  have := hc.finite
  have := hd.finite
  refine same (fun A ha _ hm => ?_)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (hc.mass_clock hm (ha.trans hcB)).symm.trans
    ((heq (ha.trans hcB) (ha.trans hdB) hm).trans (hd.mass_clock hm (ha.trans hdB)))

/-- Simultaneous film from compatible observations on all boxes. -/
public theorem glue (P : Cell C → Prop)
    (exists_cell : ∀ B, ∃ c, P c ∧ c.box = B)
    (decoded : ∀ ⦃c⦄, P c → c.Decoded)
    (same_count : ∀ ⦃c d⦄, P c → P d →
      ∀ ⦃A : Box⦄, A ≤ c.box → A ≤ d.box → ∀ ⦃M : Set Zraw⦄, MeasurableSet M →
        c.mass (c.mask M ⊔ c.clk A) = d.mass (d.mask M ⊔ d.clk A)) :
    ∃ f : Film, ∀ ⦃c⦄, P c → f.Agrees c := by
  obtain ⟨b, hb⟩ := cover
  choose c hc hbox using fun n => exists_cell (b n)
  let S := disjointed (fun n => rect (b n))
  have mS (n) : MeasurableSet (S n) :=
    .disjointed (fun _ => measurableSet_rect _) n
  have sS (n) : S n ⊆ rect (c n).box := by
    rw [hbox]
    exact disjointed_subset _ _
  have dS : Pairwise (Function.onFun Disjoint S) := disjoint_disjointed _
  have uS : (⋃ n, S n) = half := iUnion_disjointed.trans hb
  let μ := Measure.sum fun n => (c n).law.restrict (base ⁻¹' S n)
  have hmarg : μ.map base = volume.prod (volume.restrict (Ici 0)) := by
    calc
      _ = Measure.sum (fun n => (volume : Measure (ℝ × ℝ)).restrict (S n)) := by
        rw [show μ = Measure.sum _ from rfl, Measure.map_sum measurable_base.aemeasurable]
        apply Measure.sum_congr
        intro n
        rw [← Measure.restrict_map measurable_base (mS n),
          (decoded (hc n)).base_law.map_eq,
          Measure.restrict_restrict_of_subset (sS n)]
      _ = (volume.prod volume).restrict half := by
        rw [← Measure.restrict_iUnion dS mS, uS]
        rfl
      _ = _ := by rw [half, ← Measure.prod_restrict, Measure.restrict_univ]
  refine ⟨⟨μ,hmarg⟩, fun d hd => ?_⟩
  change μ.restrict (crop d.box) = d.law
  calc
    _ = Measure.sum (fun n => d.law.restrict (base ⁻¹' S n)) := by
      rw [show μ = Measure.sum _ from rfl, Measure.restrict_sum_of_countable]
      apply Measure.sum_congr
      intro n
      rw [Measure.restrict_restrict (measurableSet_crop _),
        inter_comm, ← Measure.restrict_restrict ((mS n).preimage measurable_base),
        overlap (decoded (hc n)) (decoded hd) (same_count (hc n) hd)]
      exact Measure.restrict_restrict_of_subset (preimage_mono (sS n))
    _ = _ := by
      rw [← Measure.restrict_iUnion (fun _ _ ne => (dS ne).preimage _)
        (fun n => (mS n).preimage measurable_base), ← preimage_iUnion, uS]
      exact Measure.restrict_eq_self_of_ae_mem
        ((law_crop (decoded hd)).mono fun _ h => rect_half _ h)

end Film

/-! ## Phase labeling -/

@[expose] public section

/-- A measurable label in the unit quaternions. -/
structure Ink where
  g : Zraw → UQuat
  measurable_g : Measurable g

namespace Ink

variable (i : Ink)

def label (x : Zraw) : Z ⊤ := ⟨x.1, i.g x⟩

def write (s : Sample) : Z ⊤ × ℝ := (i.label s.1, s.2)

lemma measurable_label : Measurable i.label :=
  Z.measurable_mk measurable_fst i.measurable_g

lemma measurable_write : Measurable i.write :=
  (i.measurable_label.comp measurable_fst).prodMk measurable_snd

/-- Can encode any given mask. -/
lemma encodes {M : Set Zraw} (h : MeasurableSet M) :
    ∃ (i : Ink) (n : Set (Z ⊤)), MeasurableSet n ∧ i.label ⁻¹' n = M := by
  classical
  let q : UQuat := ⟨-1, QGroup.mem_top.mpr (by simp)⟩
  have hq : q ≠ 1 := by
    intro e
    have : (-1 : ℍ) = 1 := congrArg Subtype.val e
    have := congrArg (fun x => x.re) this
    norm_num at this
  refine ⟨⟨fun x => if x ∈ M then 1 else q, .ite h measurable_const measurable_const⟩,
    Z.g ⁻¹' {1}, (measurableSet_singleton _).preimage Z.measurable_g, ?_⟩
  ext x
  change ((if x ∈ M then 1 else q) = 1) ↔ x ∈ M
  simp [hq]

/-- Use decoded quaternion, replacing by 1 when it has the wrong norm. -/
def clamp : Ink where
  g x := ⟨if ‖x.2‖ = 1 then x.2 else 1, QGroup.mem_top.mpr (by
    split
    · assumption
    · exact norm_one)⟩
  measurable_g := by
    have hm : Measurable (fun x : Zraw => if ‖x.2‖ = 1 then x.2 else 1) :=
      Measurable.ite (measurableSet_eq_fun measurable_snd.norm measurable_const)
        measurable_snd measurable_const
    exact hm.subtype_mk

lemma clamp_eq {x : Zraw} (h : ‖x.2‖ = 1) : (clamp.g x : ℍ) = x.2 := ite_eq_left h

end Ink

namespace Film

def intensity (f : Film) (i : Ink) : Intensity ⊤ where
  μ := f.μ.map i.write
  marginal := by
    rw [Measure.map_map (by fun_prop) i.measurable_write]
    exact f.marginal

lemma pull_piece (i : Ink) (B : Box) {m} (hm : MeasurableSet m) :
    i.write ⁻¹' (B.profile.piece m).hypo =
      Prod.fst ⁻¹' (i.label ⁻¹' m) ∩ crop B := by
  have hyp : (B.profile.piece m).hypo =
      Prod.fst ⁻¹' m ∩ B.profile.hypo := by
    ext x
    simp only [mem_inter_iff, Profile.mem_hypo, mem_preimage, Profile.piece_apply _ hm]
    by_cases h : x.1 ∈ m
    · simp [h]
    · simp [h]
  rw [hyp, B.hypo_profile]
  rfl

variable {C : Sheet} [C.Length] {f : Film} {c : Cell C}

lemma Agrees.law_piece (h : f.Agrees c) (i : Ink) {m} (hm : MeasurableSet m) :
    (f.intensity i).μ.restrict (c.box.profile.piece m).hypo =
      (c.law.restrict (Prod.fst ⁻¹' (i.label ⁻¹' m))).map i.write := by
  change (f.μ.map _).restrict _ = _
  rw [Measure.restrict_map i.measurable_write (Profile.measurableSet_hypo _),
    pull_piece i _ hm, ← show f.μ.restrict _ = c.law from h,
    Measure.restrict_restrict ((hm.preimage i.measurable_label).preimage measurable_fst)]

lemma Agrees.m_piece (h : f.Agrees c) (i : Ink) {m} (hm : MeasurableSet m) :
    (f.intensity i).m (c.box.profile.piece m) =
      c.law.real (Prod.fst ⁻¹' (i.label ⁻¹' m)) := by
  rw [Intensity.m, Measure.real, ← Measure.restrict_apply_univ,
    h.law_piece i hm, Measure.map_apply i.measurable_write MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  rfl

end Film
end
end
end OAI.NumberTheory.BSD.RADCOM.Trials
