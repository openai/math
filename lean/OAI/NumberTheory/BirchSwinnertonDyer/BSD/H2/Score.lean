module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Threshold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Indicator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex

/-!
## Recognition by flags

We identify a complete tight loose based cone with all L² scores on its indicator
length lattice. Thanks to flag calculus available for unbounded scores, we can
deduce surjectivity directly from projection onto the image:
the image contains all indicators and translations. The projection inequality implies
degree domination and equality of traces by testing against these elements. Hence
it implies pairing domination against every score, so the point equals its projection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology CAT SharedCat MeasureTheory P2

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w : X} {r s t : ℝ}

variable [CAT0 X] [Zero X] [IsCone X] [Based X] [CompleteSpace X]

private lemma tendsto_size (x : X) {l : Filter ℝ} [l.IsCountablyGenerated]
    {S : Set ℝ} (mS : MeasurableSet S) (h : ∀ a, ∀ᶠ t in l, t ≤ a ↔ a ∈ S) :
    Tendsto (fun t => size (threshold t x)) l (𝓝 ((disp 0 x).real S)) := by
  have k : Tendsto (fun t => ∫ a, (Ici t).indicator (fun _ => (1:ℝ)) a ∂disp 0 x)
      l (𝓝 (∫ a, S.indicator (fun _ => (1:ℝ)) a ∂disp 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun t => aestronglyMeasurable_const.indicator measurableSet_Ici)
      (Eventually.of_forall fun t => Eventually.of_forall fun a => ?_) (integrable_const _)
      (Eventually.of_forall fun a => tendsto_const_nhds.congr' ?_)
    · simp [indicator]; split <;> norm_num
    · exact (h a).mono fun t ht => by
        dsimp only
        by_cases hy : a ∈ S
        · rw [indicator_of_mem hy, indicator_of_mem (mem_Ici.mpr (ht.mpr hy))]
        · rw [indicator_of_notMem hy, indicator_of_notMem (mt (mem_Ici.trans ht).mp hy)]
  simpa only [size_threshold,integral_indicator_const _ measurableSet_Ici,
    integral_indicator_const _ mS,smul_eq_mul,mul_one] using k

lemma valid_threshold (x : X) : Score.Valid (fun t => threshold t x) := by
  refine Score.valid_of_limits (antitone_threshold x) ?_ ?_ ?_
  · intro a
    have h : Tendsto (fun t => size (threshold t x)) (𝓝[<] a) (𝓝 (size (threshold a x))) := by
      rw [size_threshold]
      refine tendsto_size x measurableSet_Ici (fun b => ?_)
      simp only [mem_Ici]
      rcases lt_or_ge b a with h|h
      · exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds h)).mono
          fun _ ht => iff_of_false ht.not_ge h.not_ge
      · exact (eventually_mem_nhdsWithin).mono fun _ ht => iff_of_true ((mem_Iio.mp ht).le.trans h) h
    have k := h.sub_const (size (threshold a x))
    rw [sub_self] at k
    exact tendsto_iff_dist_tendsto_zero.mpr (k.congr' (eventually_mem_nhdsWithin.mono
      fun _ ht => (dist_eq_size_sub (antitone_threshold x (mem_Iio.mp ht).le)).symm))
  · rw [tendsto_iff_dist_tendsto_zero]
    have h := tendsto_size x MeasurableSet.univ (l := atBot)
      (fun a => by simpa using eventually_le_atBot a)
    simpa [dist_comm _ ⊤,dist_eq_size_sub le_top] using h.const_sub (mass X)
  · rw [tendsto_iff_dist_tendsto_zero]
    simpa using tendsto_size x MeasurableSet.empty (l := atTop)
      (fun a => by simpa using eventually_gt_atTop a)

def score (x : X) : Score (Inds X) := Score.ofValid _ (valid_threshold x)

theorem level_score (x : X) (t : ℝ) : (score x).level t = threshold t x := rfl

@[simp] theorem score_zero : score (0:X) = 0 := Score.ext threshold_zero

theorem score_mono : Monotone (score (X := X)) :=
  fun _ _ h _ => threshold_mono le_rfl h

@[simp] theorem score_shift (t : ℝ) (x : X) :
    score (shift t x) = (score x).shift t :=
  Score.ext fun a => threshold_shift a t x

theorem score_scalar (t : ℝ) : score (shift t (0:X)) = Score.const t := by simp

@[simp] theorem score_scale (t : ℝ) (x : X) :
    score (scale t x) = (score x).scale t := by
  rcases lt_or_ge 0 t with h|h
  · exact Score.ext fun a => by rw [Score.level_scale _ h]; exact threshold_scale _ h _
  · rw [scale_nonpos h, Score.scale_of_nonpos _ h, score_zero]

@[simp] theorem score_ind (u : Inds X) : score u.val = Score.ind u :=
  Score.ext (threshold_ind u)

@[simp] theorem law_score (x : X) : (score x).law = disp 0 x :=
  Score.ext_real_Ici fun _ => by rw [Score.law_Ici,level_score,size_threshold]

@[simp] theorem score_l2 (x : X) : (score x).L2 := by
  rw [Score.L2,law_score]
  exact disp_memLp ..

@[simp] theorem score_l1 (x : X) : (score x).L1 := (score_l2 x).l1

@[simp] theorem trace_score (x : X) : (score x).trace = vol x := by
  rw [Score.trace,law_score,disp_zero_mean]

variable [Tight X]

@[simp] theorem score_inf (x y : X) : score (x ⊓ y) = score x ⊓ score y :=
  Score.ext fun _ => threshold_inf ..

@[simp] theorem score_sup (x y : X) : score (x ⊔ y) = score x ⊔ score y :=
  Score.ext fun _ => threshold_sup ..

@[simp] theorem excess_score (x y : X) (t : ℝ) :
    (score x).excess (score y) t = gap x (shift t y) := by
  rw [Score.excess, ← score_shift, ← score_sup,trace_score,trace_score,gap]

theorem d₁_score (x y : X) :
    (score x).d₁ (score y) = vol (x ⊔ y) - vol (x ⊓ y) := by
  rw [Score.d₁_trace (score_l1 _) (score_l1 _),← score_sup, ← score_inf,trace_score,trace_score]

theorem disp_eq_pair' (x y : X) :
    disp y x = ((score x).pair (score y)).map (fun p => p.1-p.2) :=
  disp_eq_map (((score_l1 x).fst _).sub ((score_l1 y).snd _))
    (fun t => (Score.excess_pair (score_l1 x) (score_l1 y) t).symm.trans (excess_score x y t))

theorem disp_eq_pair (x y : X) :
    disp x y = ((score x).pair (score y)).map (fun p => p.2-p.1) := by
  rw [disp_eq_pair', ← Score.pair_swap, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

@[simp] theorem d₂_score (x y : X) : (score x).d₂ (score y) = dist x y := by
  rw [← sq_eq_sq₀ (Score.d₂_nonneg ..) dist_nonneg, Score.d₂_sq, dist_comm,
    ← (near y x).disp_sq, disp_eq_pair', integral_map (by fun_prop) (by fun_prop)]

theorem score_injective : Function.Injective (score (X := X)) := by
  intro x y h
  rw [← dist_eq_zero, ← d₂_score, h, Score.d₂_self]

@[simp] theorem score_inj : score x = score y ↔ x = y := score_injective.eq_iff

@[simp] theorem score_le_score : score x ≤ score y ↔ x ≤ y := by
  rw [← inf_eq_left, ← score_inf, score_inj, inf_eq_left]

@[simp] theorem score_nonneg : 0 ≤ score x ↔ 0 ≤ x := by rw [← score_zero,score_le_score]
@[simp] theorem score_nonpos : score x ≤ 0 ↔ x ≤ 0 := by rw [← score_zero,score_le_score]
@[simp] theorem score_eq_zero : score x = 0 ↔ x = 0 := by rw [← score_zero,score_inj]

@[simp] theorem score_le_const : score x ≤ Score.const t ↔ x ≤ shift t 0 := by
  rw [← score_scalar,score_le_score]
@[simp] theorem const_le_score : Score.const t ≤ score x ↔ shift t 0 ≤ x := by
  rw [← score_scalar,score_le_score]

@[simp] theorem bounded_score : (score x).Bounded ↔ Bound 0 x := by
  simp only [Score.Bounded,score_le_const,const_le_score]
  exact ⟨by rintro ⟨_,_,h,k⟩; exact Bound.of_window h k,
    by rintro ⟨_,-,h,k⟩; exact ⟨_,_,h,k⟩⟩

theorem inner_self_score (x : X) : (score x).inner (score x) = dist 0 x ^ 2 := by
  rw [Score.inner_self,law_score,(near 0 x).disp_sq]

@[simp] theorem inner_score (x y : X) : (score x).inner (score y) = pair x y := by
  have h := Score.d₂_sq_inner (score_l2 x) (score_l2 y)
  rw [d₂_score,inner_self_score,inner_self_score] at h
  unfold pair
  linarith only [h]

@[simp] theorem deg_score (x : X) (u : Inds X) :
    (score x).deg u = pair x u.val := by
  rw [← Score.inner_ind (score_l2 x), ← score_ind, inner_score]

@[simp] theorem score_plus (x y : X) : score (plus x y) = score x + score y := by
  symm
  rw [Score.add_eq_iff_inner (score_l2 x) (score_l2 y) (score_l2 _)]
  simp only [inner_score,pair_self,dist_zero_plus_sq,pair_plus_same]
  rw [plus_comm, pair_plus_same, CAT.pair_comm y x]
  exact le_of_eq (by ring)

theorem score_mix (ht : t ∈ Icc (0:ℝ) 1) (x y : X) :
    score (mix t x y) = (score x).scale (1-t) + (score y).scale t := by
  rw [mix_eq_plus ht,score_plus,score_scale,score_scale]

variable {f : Score (Inds X)}

theorem lipschitz_d₂_score (hf : f.L2) :
    LipschitzWith 1 (fun x => (score x).d₂ f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,abs_sub_le_iff,NNReal.coe_one,one_mul]
  constructor
  · rw [sub_le_iff_le_add, ← d₂_score]
    exact Score.d₂_triangle (score_l2 _) (score_l2 _) hf
  · rw [sub_le_iff_le_add,dist_comm, ← d₂_score]
    exact Score.d₂_triangle (score_l2 _) (score_l2 _) hf

private theorem exists_proj (hf : f.L2) :
    ∃ z, ∀ x, (score z).d₂ f ^ 2 + dist z x ^ 2 ≤ (score x).d₂ f ^ 2 :=
  exists_strong_min ((lipschitz_d₂_score hf).continuous.pow 2)
    ⟨0,by rintro _ ⟨_,rfl⟩; exact sq_nonneg _⟩ fun x y t ht => by
      simpa only [score_mix ht,d₂_score] using Score.cat (score_l2 x) (score_l2 y) hf ht

/-- Recognition. Every L² score arises. -/
theorem exists_score (hf : f.L2) : ∃ x : X, score x = f := by
  obtain ⟨z,hz⟩ := exists_proj hf
  let g := score z
  have hg := score_l2 z
  have hp (x) :
      f.inner (score x) - g.inner (score x) ≤ f.inner g - g.inner g := by
    have h := hz x
    rw [← d₂_score, Score.d₂_comm (score z) f, Score.d₂_comm (score x) f,
      Score.d₂_sq_inner hf hg, Score.d₂_sq_inner hg (score_l2 _),
      Score.d₂_sq_inner hf (score_l2 _)] at h
    unfold g
    linarith only [h]
  have he : f.inner g - g.inner g = 0 := by
    apply le_antisymm
    · have h := hp (scale 2 z)
      rw [score_scale, Score.inner_scale _ _ (by norm_num),
        Score.inner_scale _ _ (by norm_num)] at h
      change 2*f.inner g - 2*g.inner g ≤ _ at h
      linarith only [h]
    · simpa only [score_zero, Score.inner_zero, sub_self] using hp 0
  have hi (x) : f.inner (score x) ≤ g.inner (score x) :=
    sub_nonpos.mp ((hp x).trans_eq he)
  have hd (u : Inds X) : f.deg u ≤ g.deg u := by
    rw [← Score.inner_ind hf, ← Score.inner_ind hg, ← score_ind]
    exact hi _
  have ht : f.trace = g.trace := by
    apply le_antisymm
    · simpa only [Score.deg_top] using hd ⊤
    · simpa using hi (shift (-1) 0)
  have hh : f.inner f ≤ g.inner f := by
    rw [Score.inner_layer hf hf, Score.inner_layer hg hf]
    refine integral_mono (hf.integrable_layer hf) (hg.integrable_layer hf) fun t => ?_
    exact sub_le_sub (hd _) (by rw [ht])
  suffices f = g from ⟨z,this.symm⟩
  refine Score.eq_of_inner hf hg ?_
  linarith only [he,hh,Score.inner_comm f g]

theorem exists_score_bounded (hf : f.Bounded) :
    ∃ x : X, score x = f ∧ Bound 0 x := by
  obtain ⟨x,rfl⟩ := exists_score hf.l2
  exact ⟨x,rfl,bounded_score.mp hf⟩

/-- Identification with L² scores. -/
def scoreEquiv (X : Type*) [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [CAT0 X]
    [Zero X] [IsCone X] [Based X] [CompleteSpace X] [Tight X] :
    X ≃o {f : Score (Inds X) // f.L2} where
  toFun x := ⟨score x,score_l2 x⟩
  invFun f := (exists_score f.property).choose
  left_inv x := score_injective (exists_score (score_l2 x)).choose_spec
  right_inv f := Subtype.ext (exists_score f.property).choose_spec
  map_rel_iff' := score_le_score

@[simp] lemma scoreEquiv_apply (x : X) :
    scoreEquiv X x = ⟨score x,score_l2 x⟩ := rfl

@[simp] lemma score_symm (f : {f : Score (Inds X) // f.L2}) :
    score ((scoreEquiv X).symm f) = f.val :=
  congrArg Subtype.val ((scoreEquiv X).apply_symm_apply f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
