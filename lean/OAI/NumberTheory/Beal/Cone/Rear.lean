module
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.Geometry

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open MeasureTheory Filter Topology
variable {I J : Sector} {S T : Finset Plane} {r : ℝ}

/-- Rear sites at scale r. -/
@[expose] def tail (I : Sector) (r : ℝ) := I.rear.image (r • ·)

theorem mem_tail (I : Sector) (r : ℝ) : up (-r) ∈ tail I r :=
  Finset.mem_image.mpr ⟨_,Finset.mem_insert_self ..,by rw [← up_mul]; simp⟩

private theorem rear_ne (I : Sector) : I.rear.Nonempty :=
  Finset.insert_nonempty ..

theorem tail_ne (I : Sector) (r : ℝ) : (tail I r).Nonempty := ⟨_,mem_tail I r⟩

private theorem top_union (hs : S.Nonempty) (ht : T.Nonempty) (s) :
    topTemp (S ∪ T) s = max (topTemp S s) (topTemp T s) := by
  simp only [topTemp,dite_eq_left hs,dite_eq_left ht,dite_eq_left (hs.mono (Finset.subset_union_left
    (s₂ := T))),Finset.sup'_union hs ht]

private theorem top_smul (hr : 0 ≤ r) (hs : S.Nonempty) (s) :
    topTemp (S.image (r • ·)) s = r * topTemp S s := by
  rw [topTemp,topTemp,dite_eq_left hs,dite_eq_left (hs.image _),Finset.sup'_image,
    Finset.mul₀_sup' hr]
  simp

private theorem neg_tail (I : Sector) (r : ℝ) :
    (tail I r).image (-·) = (I.rear.image (-·)).image (r • ·) := by
  simp only [tail, Finset.image_image, Function.comp_def, smul_neg]

theorem width_smul (hr : 0 ≤ r) (hs : S.Nonempty) :
    Flat.width (S.image (r • ·)) = r * Flat.width S := by
  have e : (S.image (r • ·)).image (-·) = (S.image (-·)).image (r • ·) := by
    simp only [Finset.image_image, Function.comp_def, smul_neg]
  rw [width_eq_integral_add,width_eq_integral_add,e,
    funext (top_smul hr hs),funext (top_smul hr (hs.image (-·))),
    integral_const_mul,integral_const_mul,mul_add]

theorem width_zero_tail (hr : 0 ≤ r) :
    Flat.width (insert 0 (tail I r)) = r * Flat.width (insert 0 I.rear) := by
  simpa [tail] using width_smul hr (Finset.insert_nonempty 0 I.rear)

theorem width_mono (hs : S.Nonempty) (h : S ⊆ T) : Flat.width S ≤ Flat.width T := by
  rw [width_eq_integral_add,width_eq_integral_add]
  exact add_le_add
    (integral_mono (integrable_topTemp _) (integrable_topTemp _) (topTemp_mono hs h))
    (integral_mono (integrable_topTemp _) (integrable_topTemp _)
      (topTemp_mono (hs.image _) (Finset.image_subset_image h)))

/-! ### Rear support values -/

private def x (u : ℝ) := (1 + max u 0)⁻¹

private theorem xpos (u : ℝ) : 0 < x u := by unfold x; positivity

private theorem xanti : Antitone x :=
  fun _ _ h => inv_anti₀ (by positivity) (add_le_add le_rfl (max_le_max h le_rfl))

private def high (s u : ℝ) := (s-u) * x u
private def low (s u : ℝ) := -(s+1) * x u + 1

private theorem hi_eq (s u : ℝ) :
    high s u = (s+1 + max 0 (-u)) * x u + (-1) := by
  have he : max 0 (-u) = max u 0 - u := by rw [← max_sub_sub_right]; simp
  rw [he]
  have k : (1 + max u 0) * x u = 1 := mul_inv_cancel₀ (by positivity)
  unfold high; linear_combination -k

private theorem x_bound (u : ℝ) : x u - 1 ≤ -u * x u := by
  have k := hi_eq 0 u
  unfold high at k
  linear_combination -k + mul_nonneg (le_max_left 0 (-u)) (xpos u).le

/-- Antitonicity up to cutoff. -/
private theorem clipped {f : ℝ → ℝ} (hf : Antitone f) {u v : ℝ} (h : u ≤ v) (c : ℝ) :
    f v * x v + c ≤ max c (f u * x u + c) := by
  rcases le_total (f v) 0 with hn|hp
  · exact le_max_of_le_left (add_le_of_nonpos_left
      (mul_nonpos_of_nonpos_of_nonneg hn (xpos v).le))
  · exact le_max_of_le_right (add_le_add
      (mul_le_mul (hf h) (xanti h) (xpos v).le (hp.trans (hf h))) le_rfl)

private theorem high_le {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    high s v ≤ max (-1) (high s u) := by
  rw [hi_eq,hi_eq]
  exact clipped (f := fun u => s+1 + max 0 (-u))
    (fun _ _ e => add_le_add le_rfl (max_le_max le_rfl (neg_le_neg e))) h _

private theorem low_le {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    low s v ≤ max 1 (low s u) :=
  clipped (f := fun _ => -(s+1)) (fun _ _ _ => le_rfl) h _

private theorem top_up (I : Sector) (s : ℝ) :
    topTemp I.rear s = max (-1) (max (high s I.hi) (high (-s) (-I.lo))) := by
  have e (d u : ℝ) : topTemp (Sector.rearSide d u) s = high (d*s) u := by
    rw [Sector.rearSide,topTemp_pair]
    simp [temp, show (1 + max u 0)⁻¹ = x u from rfl]
    rw [max_eq_right (by linarith [x_bound u])]
    unfold high; ring
  have hn (d u : ℝ) : (Sector.rearSide d u).Nonempty := Finset.insert_nonempty ..
  rw [Sector.rear,topTemp_insert ((hn ..).mono Finset.subset_union_left),
    top_union (hn ..) (hn ..),e,e,temp_up,one_mul,neg_one_mul]

private theorem top_down (I : Sector) (s : ℝ) :
    topTemp (I.rear.image (-·)) s = max 1 (max (low s I.hi) (low (-s) (-I.lo))) := by
  have e (d u : ℝ) : topTemp ((Sector.rearSide d u).image (-·)) s = low (d*s) u := by
    rw [Sector.rearSide,Finset.image_insert,Finset.image_singleton,topTemp_pair,temp_neg,temp_neg]
    simp [temp, show (1 + max u 0)⁻¹ = x u from rfl]
    rw [max_eq_left (by linarith [x_bound u])]
    unfold low; ring
  have hn (d u : ℝ) : ((Sector.rearSide d u).image (-·)).Nonempty :=
    Finset.Nonempty.image (Finset.insert_nonempty ..) _
  rw [Sector.rear, Finset.image_insert, Finset.image_union,
    topTemp_insert ((hn ..).mono Finset.subset_union_left),
    top_union (hn ..) (hn ..),e,e,temp_neg,temp_up,neg_neg,one_mul,neg_one_mul]

private theorem packed {c u u' v v' : ℝ} (h : u ≤ max c u') (k : v ≤ max c v') :
    max c (max u v) ≤ max c (max u' v') :=
  max_le (le_max_left ..) (max_le
    (h.trans (max_le_max le_rfl (le_max_left ..)))
    (k.trans (max_le_max le_rfl (le_max_right ..))))

/-- Nested sectors: the larger sector's rear sites add no width to
the smaller sector's rear sites. -/
theorem width_tail_union (hr : 0 ≤ r) (h : I ≤ J) :
    Flat.width (tail I r ∪ tail J r) = Flat.width (tail I r) := by
  obtain ⟨l,u⟩ := Sector.le_iff.mp h
  have v := neg_le_neg l
  have e : topTemp (tail I r ∪ tail J r) = topTemp (tail I r) := by
    funext s
    rw [top_union (tail_ne ..) (tail_ne ..)]
    apply max_eq_left
    rw [tail,tail,top_smul hr (rear_ne J),top_smul hr (rear_ne I),top_up,top_up]
    exact mul_le_mul_of_nonneg_left (packed (high_le u _) (high_le v _)) hr
  have e' : topTemp ((tail I r ∪ tail J r).image (-·)) =
      topTemp ((tail I r).image (-·)) := by
    funext s
    rw [Finset.image_union, top_union ((tail_ne ..).image _) ((tail_ne ..).image _)]
    apply max_eq_left
    rw [neg_tail,neg_tail,top_smul hr ((rear_ne J).image _),top_smul hr ((rear_ne I).image _),
      top_down,top_down]
    exact mul_le_mul_of_nonneg_left (packed (low_le u _) (low_le v _)) hr
  rw [width_eq_integral_add,width_eq_integral_add,e,e']

/-! ### Width increment -/

private theorem sign_up (I : Sector) : ∀ᵐ s ∂slopeVol,
    (s ∈ I → topTemp I.rear s < 0) ∧ (s ∉ I → 0 < topTemp I.rear s) := by
  have k (u : ℝ) : ∀ᵐ s ∂slopeVol, s ≠ u := by simp [ae_iff]
  filter_upwards [k I.lo,k I.hi] with s l u
  rw [top_up]
  unfold high
  constructor
  · rintro ⟨hl,hu⟩
    exact max_lt (by norm_num) (max_lt
      (mul_neg_of_neg_of_pos (sub_neg.mpr (hu.lt_of_ne u)) (xpos _))
      (mul_neg_of_neg_of_pos (sub_neg.mpr (neg_lt_neg (hl.lt_of_ne l.symm))) (xpos _)))
  · intro h
    refine lt_max_of_lt_right ?_
    by_cases hl : I.lo ≤ s
    · exact lt_max_of_lt_left (mul_pos (sub_pos.mpr (lt_of_not_ge (fun e => h ⟨hl,e⟩))) (xpos _))
    · exact lt_max_of_lt_right (mul_pos (sub_pos.mpr (neg_lt_neg (lt_of_not_ge hl))) (xpos _))

private theorem top_limit {B : Finset Plane} (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : B.Nonempty) {W : Set ℝ} (hw : MeasurableSet W)
    (h : ∀ᵐ s ∂slopeVol, (s ∈ W → topTemp B s < 0) ∧ (s ∉ W → 0 < topTemp B s)) :
    Tendsto (fun r : ℝ =>
        (∫ s, topTemp (S ∪ B.image (r • ·)) s ∂slopeVol) -
        (∫ s, topTemp (T ∪ B.image (r • ·)) s ∂slopeVol))
      atTop (𝓝 ((∫ s in W, topTemp S s ∂slopeVol) - ∫ s in W, topTemp T s ∂slopeVol)) := by
  rw [← integral_sub (integrable_topTemp S).restrict (integrable_topTemp T).restrict,
    ← integral_indicator hw]
  simp_rw [← integral_sub (integrable_topTemp _) (integrable_topTemp _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => |topTemp S s - topTemp T s|)
    (.of_forall fun r => ((integrable_topTemp _).sub (integrable_topTemp _)).aestronglyMeasurable)
    ?_ ((integrable_topTemp S).sub (integrable_topTemp T)).abs ?_
  · refine .of_forall fun r => .of_forall fun s => ?_
    rw [Real.norm_eq_abs,top_union hs (hb.image _), top_union ht (hb.image _)]
    exact abs_max_sub_max_le_abs ..
  · filter_upwards [h] with s k
    simp only [top_union hs (hb.image _), top_union ht (hb.image _)]
    refine tendsto_const_nhds.congr' ?_
    have hr : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
    by_cases hmem : s ∈ W
    · rw [Set.indicator_of_mem hmem]
      have hr := hr.atTop_mul_const_of_neg (k.1 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_le_atBot (topTemp S s),
        hr.eventually_le_atBot (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_left h₁,max_eq_left h₂]
    · rw [Set.indicator_of_notMem hmem]
      have hr := hr.atTop_mul_const (k.2 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_ge_atTop (topTemp S s),
        hr.eventually_ge_atTop (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_right h₁,max_eq_right h₂,sub_self]

theorem width_tail_sub (I : Sector) (hs : S.Nonempty) (ht : T.Nonempty) :
    Tendsto (fun r => Flat.width (S ∪ tail I r) - Flat.width (T ∪ tail I r))
      atTop (𝓝 (I.w S - I.w T)) := by
  have k : ∀ᵐ s ∂slopeVol, (s ∈ (∅ : Set ℝ) → topTemp (I.rear.image (-·)) s < 0) ∧
      (s ∉ (∅ : Set ℝ) → 0 < topTemp (I.rear.image (-·)) s) := by
    refine .of_forall fun s => ⟨fun h => h.elim,fun _ => ?_⟩
    rw [top_down]
    exact lt_max_of_lt_left one_pos
  have h := (top_limit hs ht (rear_ne I) I.measurableSet (sign_up I)).add
    (top_limit (hs.image (-·)) (ht.image (-·)) ((rear_ne I).image _) MeasurableSet.empty k)
  rw [setIntegral_empty,setIntegral_empty,sub_zero,add_zero] at h
  refine h.congr (fun r => ?_)
  rw [width_eq_integral_add,width_eq_integral_add,Finset.image_union,Finset.image_union,
    neg_tail,add_sub_add_comm]
  rfl

end OAI.NumberTheory.Beal.Cone.Proof
