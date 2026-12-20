module

public import OAI.NumberTheory.BSD.C04.Box
public import OAI.NumberTheory.BSD.C09.Wave.Phase

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD

variable {G H : PhaseGroup}

namespace Band

/-- Labels in a band. -/
def zone (I : Band) (G : PhaseGroup) : Set (Z G) := Z.t ⁻¹' I.Ioo

variable {I J : Band}

theorem mem_zone {z : Z G} : z ∈ I.zone G ↔ z.t ∈ I.Ioo := Iff.rfl

theorem zone_mono (h : I ≤ J) : I.zone G ⊆ J.zone G :=
  preimage_mono (Ioo_subset.mpr h)

theorem Apart.disjoint_zone (h : I.Apart J) : Disjoint (I.zone G) (J.zone G) :=
  (disjoint_Ioo.mpr h).preimage _

theorem freq_mem_Ioo {z : Z G} (hz : z ∈ I.zone G) :
    z.freq ∈ Set.Ioo I.lower I.upper :=
  ⟨Real.exp_lt_exp.mpr hz.1, Real.exp_lt_exp.mpr hz.2⟩

variable (I G)

theorem isOpen_zone : IsOpen (I.zone G) :=
  isOpen_Ioo.preimage Z.continuous_t

theorem measurableSet_zone : MeasurableSet (I.zone G) :=
  (I.isOpen_zone G).measurableSet

theorem isBounded_zone : Bornology.IsBounded (I.zone G) :=
  (Z.isCompact_preimage_t (isCompact_Icc (a := I.lo) (b := I.hi))).isBounded.subset
    (preimage_mono Ioo_subset_Icc_self)

theorem measure_zone : κ G (I.zone G) = ENNReal.ofReal I.ell := by
  rw [zone, Z.measure_preimage_t, Ioo, Real.volume_Ioo]; rfl

theorem measureReal_zone : (κ G).real (I.zone G) = I.ell := by
  rw [Measure.real, measure_zone, ENNReal.toReal_ofReal I.ell_pos.le]

variable {G}

theorem mem_shift_zone (z x : Z G) :
    z ∈ (I.shift x.t).zone G ↔ z / x ∈ I.zone G := by
  simp [mem_zone, Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add]

end Band

namespace Z

/-- Change angle labels. -/
def remap (f : G → H) (z : Z G) : Z H := mk z.t (f z.g)

@[simp] theorem t_remap (f : G → H) (z : Z G) : (remap f z).t = z.t := rfl
@[simp] theorem g_remap (f : G → H) (z : Z G) : (remap f z).g = f z.g := rfl

@[fun_prop] theorem measurable_remap {f : G → H} (hf : Measurable f) :
    Measurable (remap f) :=
  measurable_mk continuous_t.measurable (hf.comp continuous_g.measurable)

/-- Forget the angle label on label × age space. -/
def base (x : Z G × ℝ) : ℝ × ℝ := (x.1.t, x.2)

@[fun_prop] theorem continuous_base : Continuous (base (G := G)) :=
  (continuous_t.comp continuous_fst).prodMk continuous_snd

@[fun_prop] theorem measurable_base : Measurable (base (G := G)) :=
  continuous_base.measurable

end Z

namespace Box

/-- Labeled box. -/
def region (B : Box) (G : PhaseGroup) : Set (Z G × ℝ) :=
  B.band.zone G ×ˢ Ioo 0 B.h

theorem preimage_base (B : Box) (G : PhaseGroup) :
    Z.base ⁻¹' (B.band.Ioo ×ˢ Ioo 0 B.h) = B.region G := rfl

theorem isOpen_region (B : Box) (G : PhaseGroup) : IsOpen (B.region G) :=
  (B.band.isOpen_zone G).prod isOpen_Ioo

theorem measurableSet_region (B : Box) (G : PhaseGroup) :
    MeasurableSet (B.region G) :=
  (B.isOpen_region G).measurableSet

theorem region_mono {B C : Box} (h : B ≤ C) : B.region G ⊆ C.region G :=
  prod_mono (Band.zone_mono h.1) (Ioo_subset_Ioo_right h.2)

end Box

/-- Joint law on labels and ages, with Lebesgue marginal on log frequency × positive age. -/
@[ext]
structure LayerLaw (G : PhaseGroup) where
  μ : Measure (Z G × ℝ)
  marginal : μ.map Z.base =
    (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))

namespace LayerLaw

/-- Joint law with independent Haar angle. -/
def haar (G : PhaseGroup) : LayerLaw G where
  μ := (κ G).prod (volume.restrict (Ioi (0 : ℝ)))
  marginal :=
    (Z.measurePreserving_t.prod (MeasurePreserving.id (volume.restrict _))).map_eq

instance : Inhabited (LayerLaw G) := ⟨haar G⟩

variable (L : LayerLaw G)

/-- Relabel angles. -/
def map (f : G → H) (hf : Measurable f) : LayerLaw H where
  μ := L.μ.map (Prod.map (Z.remap f) id)
  marginal := by
    rw [Measure.map_map Z.measurable_base ((Z.measurable_remap hf).prodMap measurable_id)]
    exact L.marginal

instance : IsFiniteMeasureOnCompacts L.μ where
  lt_top_of_isCompact K hK := by
    have h := hK.image Z.continuous_base
    refine (measure_mono (subset_preimage_image Z.base K)).trans_lt ?_
    rw [← Measure.map_apply Z.measurable_base h.measurableSet, L.marginal]
    exact h.measure_lt_top

theorem marginal_region (B : Box) :
    (L.μ.restrict (B.region G)).map Z.base =
      volume.restrict (B.band.Ioo ×ˢ Ioo 0 B.h) := by
  rw [← Box.preimage_base, Band.Ioo, ← Measure.restrict_map Z.measurable_base
    (measurableSet_Ioo.prod measurableSet_Ioo), L.marginal]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]

theorem measure_region (B : Box) : L.μ (B.region G) = ENNReal.ofReal B.m := by
  rw [← B.preimage_base, Band.Ioo,
    ← Measure.map_apply Z.measurable_base (measurableSet_Ioo.prod measurableSet_Ioo),
    L.marginal, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo,
    Real.volume_Ioo, sub_zero, Box.m, ENNReal.ofReal_mul B.pos.le, mul_comm]
  rfl

end LayerLaw

/-! ## Gluing consistent box laws -/

theorem Band.exists_t_interior (t : ℝ) : ∃ I : Band, t ∈ I.Ioo :=
  ⟨⟨t - 0.25, t + 0.25, by linarith, by linarith⟩,
   sub_lt_self _ (by norm_num), lt_add_of_pos_right _ (by norm_num)⟩

theorem Box.exists_nat_cover_plane :
    ∃ b : ℕ → Box,
      ⋃ i, (b i).band.Ioo ×ˢ Ioo 0 (b i).h = univ ×ˢ Ioi (0 : ℝ) := by
  let U (B : Box) := B.band.Ioo ×ˢ Ioo 0 B.h
  have cover : ⋃ B, U B = univ ×ˢ Ioi (0 : ℝ) := by
    refine subset_antisymm (iUnion_subset fun B _ h => ⟨trivial, h.2.1⟩) ?_
    rintro ⟨t, r⟩ ⟨-, hr : 0 < r⟩
    obtain ⟨I, hI⟩ := Band.exists_t_interior t
    obtain ⟨h, hh⟩ := exists_gt r
    exact mem_iUnion.mpr ⟨⟨I, h, hr.trans hh⟩, hI, hr, hh⟩
  obtain ⟨s, hs, heq⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun _ => isOpen_Ioo.prod isOpen_Ioo)
  rw [cover] at heq
  obtain ⟨i, hi, -⟩ := mem_iUnion₂.mp (show (0, 1) ∈ ⋃ B ∈ s, U B by rw [heq]; simp)
  obtain ⟨b, rfl⟩ := hs.exists_eq_range ⟨i, hi⟩
  exact ⟨b, by simpa using heq⟩

theorem Box.exists_region_inter {B C : Box}
    (h : (B.region G ∩ C.region G).Nonempty) :
    ∃ D ≤ B, D ≤ C ∧ D.region G = B.region G ∩ C.region G := by
  obtain ⟨x, hB, hC⟩ := h
  have hlt : max B.band.lo C.band.lo < min B.band.hi C.band.hi :=
    (max_lt hB.1.1 hC.1.1).trans (lt_min hB.1.2 hC.1.2)
  let I : Band := ⟨_, _, hlt,
    (sub_le_sub (min_le_left ..) (le_max_left ..)).trans B.band.short⟩
  refine ⟨⟨I, min B.h C.h, lt_min B.pos C.pos⟩,
    ⟨⟨le_max_left .., min_le_left ..⟩, min_le_left ..⟩,
    ⟨⟨le_max_right .., min_le_right ..⟩, min_le_right ..⟩, ?_⟩
  rw [← Box.preimage_base, ← B.preimage_base, ← C.preimage_base,
    ← preimage_inter, prod_inter_prod, Set.Ioo_inter_Ioo, max_self]
  rw [Band.Ioo, Band.Ioo, Band.Ioo, Set.Ioo_inter_Ioo]

theorem LayerLaw.glue (m : Box → Measure (Z G × ℝ))
    (hm : ∀ B, (m B).map Z.base = volume.restrict (B.band.Ioo ×ˢ Ioo 0 B.h))
    (hc : ∀ B C : Box, B ≤ C → (m C).restrict (B.region G) = m B) :
    ∃ L : LayerLaw G, ∀ B, L.μ.restrict (B.region G) = m B := by
  obtain ⟨b, hb⟩ := Box.exists_nat_cover_plane
  let S := disjointed (fun i => (b i).band.Ioo ×ˢ Ioo 0 (b i).h)
  have hS : ⋃ i, S i = univ ×ˢ Ioi (0 : ℝ) := iUnion_disjointed.trans hb
  have hSmeas : ∀ i, MeasurableSet (S i) :=
    MeasurableSet.disjointed (fun _ => measurableSet_Ioo.prod measurableSet_Ioo)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := disjoint_disjointed _
  let T (i : ℕ) := (Z.base (G := G)) ⁻¹' S i
  have hTmeas i : MeasurableSet (T i) := Z.measurable_base (hSmeas i)
  have hTdisj : Pairwise (Function.onFun Disjoint T) :=
    fun _ _ h => (hSdisj h).preimage _
  let μ := Measure.sum (fun i => (m (b i)).restrict (T i))
  have hμ : μ.map Z.base = (volume : Measure ℝ).prod (volume.restrict (Ioi 0)) := by
    calc
      _ = Measure.sum (fun i => volume.restrict (S i)) := by
        unfold μ T
        rw [Measure.map_sum Z.measurable_base.aemeasurable]
        refine Measure.sum_congr fun i => ?_
        rw [← Measure.restrict_map Z.measurable_base (hSmeas i), hm]
        exact Measure.restrict_restrict_of_subset (disjointed_le _ i)
      _ = _ := by
        rw [← Measure.restrict_iUnion hSdisj hSmeas, hS, Measure.volume_eq_prod,
          ← Measure.prod_restrict, Measure.restrict_univ]
  refine ⟨⟨μ, hμ⟩, fun B => ?_⟩
  change μ.restrict _ = _
  have hB : B.region G ⊆ ⋃ i, T i := by
    unfold T
    rw [← preimage_iUnion, hS]
    exact fun _ h => ⟨trivial, h.2.1⟩
  rw [← hc B B le_rfl, ← Measure.restrict_restrict_of_subset hB (μ := m B),
    Measure.restrict_iUnion hTdisj hTmeas]
  unfold μ
  rw [Measure.restrict_sum _ (B.measurableSet_region G),
    Measure.restrict_sum _ (B.measurableSet_region G)]
  refine Measure.sum_congr fun i => ?_
  rw [Measure.restrict_restrict (B.measurableSet_region G),
    Measure.restrict_restrict (B.measurableSet_region G)]
  rcases (B.region G ∩ T i).eq_empty_or_nonempty with he | he
  · rw [he, Measure.restrict_empty, Measure.restrict_empty]
  have hs : B.region G ∩ T i ⊆ B.region G ∩ (b i).region G :=
    inter_subset_inter_right _ (preimage_mono (disjointed_le _ i))
  obtain ⟨D, hd, hd', hi⟩ := Box.exists_region_inter (he.mono hs)
  rw [← hi] at hs
  rw [← Measure.restrict_restrict_of_subset hs, hc _ _ hd',
    ← Measure.restrict_restrict_of_subset hs (μ := m B), hc _ _ hd]

end OAI.NumberTheory.BSD
