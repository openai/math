module
public import OAI.NumberTheory.BSD.C02.Packet.Input
public import OAI.NumberTheory.BSD.C02.Tent.Plane

import OAI.NumberTheory.RankCircuits.Cash

/-!
# Sector moments

The first moment of homogeneous momentum on an axial band and
inside a sector equals the log length times the Gaussian axial
sector mass. Also, that mass is given by the sector slope probability
under the tilt law.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Packet.Sector

open BSD.C02.Plane
open RankCircuits Momentum Scene MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable (B : Sector)

lemma measurableSet_region : MeasurableSet B.region := by
  simp only [region, ofPred_and, ofPred_forall]
  apply (measurableSet_lt measurable_const (by fun_prop)).inter
  apply MeasurableSet.biInter B.normals.countable_toSet
  intro n _
  exact measurableSet_lt (by fun_prop) measurable_const

lemma mass_nonneg : 0 ≤ B.mass := by
  apply mul_nonneg (Real.sqrt_nonneg _)
  exact setIntegral_nonneg B.measurableSet_region fun q hq => hq.1.le

lemma smul_mem_region {c : ℝ} (hc : 0 < c) (q : Plane) :
    c • q ∈ B.region ↔ q ∈ B.region := by
  change (0 < c * q.fst ∧ _) ↔ (0 < q.fst ∧ _)
  have neg (z : ℝ) : c*z < 0 ↔ z < 0 := by constructor <;> intro <;> cash
  simp only [mul_pos_iff_of_pos_left hc, inner_smul_right,
             neg]

def slopes : Set ℝ := {y | xy 1 y ∈ B.region}

lemma measurableSet_slopes : MeasurableSet B.slopes :=
  B.measurableSet_region.preimage (f := xy 1) (by fun_prop)


private lemma lambda_restrict_region {s : Set ℝ} (hs : MeasurableSet s) (pos : s ⊆ Ioi 0) :
    (Λ Plane).restrict (B.region ∩ {q | q.fst ∈ s}) =
      ((rayLaw.restrict s).prod (tiltLaw.restrict B.slopes)).map
        (fun x => xy x.1 (|x.1| * x.2)) := by
  rw [lambda_eq, Measure.restrict_map (by fun_prop)
    (B.measurableSet_region.inter
      (show MeasurableSet {q : Plane | q.fst ∈ s} from
        hs.preimage (f := fun q : Plane => q.fst) (by fun_prop)))]
  congr 1
  rw [Measure.prod_restrict]
  congr 1
  ext ⟨r,y⟩
  change (xy r (|r| * y) ∈ B.region ∧ r ∈ s) ↔ (r ∈ s ∧ xy 1 y ∈ B.region)
  by_cases hr : r ∈ s
  · have rp : 0 < r := pos hr
    simp only [hr, and_true, true_and]
    rw [← B.smul_mem_region rp (xy 1 y), abs_of_pos rp]
    rw [show r • (xy 1 y : Plane) = xy r (r * y) by
      apply WithLp.ofLp_injective
      exact Prod.ext (mul_one _) rfl]
  · simp [hr]

private lemma mass_eq_tail : B.mass =
    (Λ Plane).real (B.region ∩ {q | q.fst ∈ Ioi 1}) := by
  let c := Real.sqrt (2 * Real.pi)
  have cp : 0 < c := by unfold c; positivity
  let S : Set Plane := B.region ∩ {q | q.fst ∈ Ioi 1}
  have ms : MeasurableSet S :=
    B.measurableSet_region.inter
      (measurableSet_Ioi.preimage (f := fun q : Plane => q.fst) (by fun_prop))
  have nz : S ⊆ {0}ᶜ := by
    rintro _ h rfl
    exact (not_lt_of_ge (le_refl (0:ℝ))) h.1.1
  let g (p : Plane × ℝ) := scaleInv p.2 • p.1
  have mg : Measurable g := by unfold g scaleInv; fun_prop
  change c * (∫ q in B.region, q.fst ∂stdGaussian Plane) = _
  rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae _
    (by fun_prop), ← lintegral_indicator B.measurableSet_region]
  swap
  · filter_upwards [ae_restrict_mem B.measurableSet_region] with _ h
    exact mul_nonneg cp.le h.1.le
  unfold Measure.real
  congr 1
  change _ = Λ Plane S
  rw [Λ, Measure.restrict_apply ms, inter_eq_left.mpr nz,
    Measure.map_apply mg ms, Measure.prod_apply (ms.preimage mg)]
  refine lintegral_congr fun q => ?_
  rw [Measure.restrict_apply ((ms.preimage mg).preimage (by fun_prop))]
  have e (t : ℝ) (h : 0 < t) :
      t ∈ (Prod.mk q ⁻¹' (g ⁻¹' S)) ↔ q ∈ B.region ∧ t < c * q.fst := by
    change ((c/t) • q ∈ B.region ∧ 1 < (c/t) * q.fst) ↔ _
    rw [B.smul_mem_region (div_pos cp h), div_mul_eq_mul_div, lt_div_iff₀ h, one_mul]
  by_cases hq : q ∈ B.region
  · rw [indicator_of_mem hq]
    rw [show (Prod.mk q ⁻¹' (g ⁻¹' S)) ∩ Ioi 0 = Ioo 0 (c * q.fst) by
      ext t; rw [mem_inter_iff, mem_Ioo, mem_Ioi]
      by_cases h : 0 < t
      · rw [e _ h]; simp [hq, h]
      · simp [h]]
    rw [Real.volume_Ioo, sub_zero]
  · rw [indicator_of_notMem hq]
    rw [show (Prod.mk q ⁻¹' (g ⁻¹' S)) ∩ Ioi 0 = ∅ by
      exact eq_empty_iff_forall_notMem.mpr fun t ht => hq ((e t ht.2).mp ht.1).1]
    rw [measure_empty]

private lemma integral_fst_set {s : Set ℝ} (hs : MeasurableSet s) (pos : s ⊆ Ioi 0)
    (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ q in B.region ∩ {q | q.fst ∈ s}, f q.fst ∂Λ Plane =
      tiltLaw.real B.slopes * ∫ r in s, f r ∂rayLaw := by
  rw [B.lambda_restrict_region hs pos,
      integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  change (∫ x : ℝ × ℝ, f x.1 ∂_) = _
  rw [integral_fun_fst, smul_eq_mul]
  rw [measureReal_def, Measure.restrict_apply_univ]
  rfl

/-- Sector mass is the probability of its slope set. -/
lemma mass_eq_tiltLaw : B.mass = tiltLaw.real B.slopes := by
  have h := B.integral_fst_set (s := Ioi 1) measurableSet_Ioi
    (Ioi_subset_Ioi zero_le_one) (fun _ => 1) measurable_const
  simpa [B.mass_eq_tail, setIntegral_const, rayLaw_real_Ioi one_pos] using h

lemma integral_fst_band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ q in B.region ∩ {q | q.fst ∈ Ioo a b}, q.fst ∂Λ Plane =
      B.mass * Real.log (b/a) := by
  rw [B.mass_eq_tiltLaw, ← rayLaw_setIntegral_id ha hab]
  exact B.integral_fst_set measurableSet_Ioo (fun _ h => ha.trans h.1) _ measurable_id

lemma mem_slopes {q} (h : q ∈ B.region) : q.snd / q.fst ∈ B.slopes := by
  have e : q.fst • xy 1 (q.snd / q.fst) = q := by
    apply WithLp.ofLp_injective
    exact Prod.ext (mul_one _) (mul_div_cancel₀ _ h.1.ne')
  exact (B.smul_mem_region h.1 _).mp (e.symm ▸ h)

end OAI.NumberTheory.BSD.C02.Packet.Sector

namespace OAI.NumberTheory.BSD.C02.Angle

open BSD.C02 Packet Plane
open MeasureTheory RankCircuits.Scene Set
open scoped RealInnerProductSpace Classical

/-! Track partitions. -/

private def normal (c : ℝ) : Plane := xy c (-1)

private lemma normal_ne (c : ℝ) : 0 ≠ normal c := by
  intro h
  have e : (0:ℝ) = -1 := congrArg (fun q : Plane => q.snd) h
  norm_num at e

private lemma normal_inner (c : ℝ) (q : Plane) :
    ⟪normal c,q⟫ = c * q.fst - q.snd := by
  rw [WithLp.prod_inner_apply, Real.inner_apply, Real.inner_apply]
  change c * q.fst + -1 * q.snd = _
  ring

/-- Open wedge between two slopes. -/
@[no_expose] def wedge (l h : ℝ) : Sector where
  normals := {normal l, -(normal h)}
  nz := by simp [normal_ne, (normal_ne _).symm]

lemma mem_wedge {l h : ℝ} {q} :
    q ∈ (wedge l h).region ↔
      0 < q.fst ∧ l * q.fst < q.snd ∧ q.snd < h * q.fst := by
  simp only [Sector.region, wedge, mem_ofPred, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq,
    inner_neg_left, normal_inner, neg_sub, sub_neg]

lemma slopes_wedge (l h : ℝ) : (wedge l h).slopes = Ioo l h := by
  ext y
  rw [Sector.slopes, mem_ofPred, mem_wedge]
  change (0 < (1:ℝ) ∧ l*1 < y ∧ y < h*1) ↔ _
  simp

private def left (h : ℝ) : Sector where
  normals := {-(normal h)}
  nz := by simp [(normal_ne _).symm]

private def right (l : ℝ) : Sector where
  normals := {normal l}
  nz := by simp [normal_ne]

private lemma slopes_left (h : ℝ) : (left h).slopes = Iio h := by
  ext y
  simp [Sector.slopes, Sector.region, left, normal]

private lemma slopes_right (l : ℝ) : (right l).slopes = Ioi l := by
  ext y
  simp [Sector.slopes, Sector.region, right, normal]

private def trackPiece (p : ℕ) (b : ℕ → ℝ) : (Fin p ⊕ Bool) → Sector
  | .inl i => wedge (b i) (b (i+1 : ℕ))
  | .inr false => left (b 0)
  | .inr true => right (b p)

variable {b : ℕ → ℝ}

private lemma disjoint_trackPiece (p : ℕ) (hb : Monotone b) :
    Pairwise fun i j => Disjoint (trackPiece p b i).region (trackPiece p b j).region := by
  intro i j ne
  rw [disjoint_left]
  intro q hq kq
  have h := (trackPiece _ _ _).mem_slopes hq
  have k := (trackPiece _ _ _).mem_slopes kq
  clear hq kq
  have bound (i : Fin p) (y : ℝ) (hy : y ∈ Ioo (b i) (b (i+1 : ℕ))) :
      b 0 < y ∧ y < b p :=
    ⟨(hb (Nat.zero_le i)).trans_lt hy.1, hy.2.trans_le (hb i.isLt)⟩
  apply ne
  rcases i with i|(_|_) <;> rcases j with j|(_|_)
    <;> simp only [trackPiece, slopes_left, slopes_right, slopes_wedge, mem_Iio, mem_Ioi] at h k
  · congr
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with e|e|e
    · exact ((hb (show i.val+1 ≤ j.val from e)).not_gt (k.1.trans h.2)).elim
    · exact e
    · exact ((hb (show j.val+1 ≤ i.val from e)).not_gt (h.1.trans k.2)).elim
  · exact (lt_asymm k (bound i _ h).1).elim
  · exact (lt_asymm k (bound i _ h).2).elim
  · exact (lt_asymm h (bound j _ k).1).elim
  · rfl
  · exact ((hb (Nat.zero_le p)).not_gt (k.trans h)).elim
  · exact (lt_asymm h (bound j _ k).2).elim
  · exact ((hb (Nat.zero_le p)).not_gt (h.trans k)).elim
  · rfl

/-- Extend adjoining wedges to a sector partition, at cost two
extra jobs (the leftmost and rightmost intervals). -/
lemma wedge_partition (p : ℕ) (hb : Monotone b) :
    ∃ s : (Fin p ⊕ Bool) → Sector,
      (∀ i, s (.inl i) = wedge (b i) (b (i+1 : ℕ))) ∧ Partition s := by
  refine ⟨trackPiece p b, fun _ => rfl, disjoint_trackPiece p hb, ?_⟩
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, trackPiece,
    Sector.mass_eq_tiltLaw, slopes_wedge, slopes_left, slopes_right]
  rw [measureReal_congr Iio_ae_eq_Iic, ← compl_Ioi,
      measureReal_compl measurableSet_Ioi, probReal_univ]
  have e (i) : tiltLaw.real (Ioo (b i) (b (i+1))) =
      tiltLaw.real (Ioi (b i)) - tiltLaw.real (Ioi (b (i+1))) := by
    rw [measureReal_congr Ioo_ae_eq_Ioc, ← Ioi_sdiff_Ioi,
      measureReal_sdiff (Ioi_subset_Ioi (hb (Nat.le_succ i))) measurableSet_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => tiltLaw.real (Ioo (b i) (b (i+1))))]
  simp only [e]
  rw [Finset.sum_range_sub' (fun i => tiltLaw.real (Ioi (b i)))]
  ring

end OAI.NumberTheory.BSD.C02.Angle
