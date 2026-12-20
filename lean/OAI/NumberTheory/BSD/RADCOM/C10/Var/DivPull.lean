module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivLip
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak divergence pullback along affine maps

For a lifted field `F = L ∘ G`, pull back the divergence bound to `G ∘ g`
along `g y = a + L y`. No rank restriction on L.
Prove a divergence bound on products by Fubini; then test near the graph.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.DivBound
open Set Topology Filter MeasureTheory

variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω : Set E} {s : Set Y} {F : E → E} {G : E → Y} {c : E → ℝ}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]

section
variable [MeasurableSpace E] [MeasurableSpace Y] [BorelSpace E] [BorelSpace Y]
  (μ : Measure E) (ν : Measure Y) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

/-- Divergence bound on the product. -/
private lemma prod_weak (h : DivBound Ω F c) (hG : ContinuousOn G Ω)
    {ψ : Y × E → ℝ} (hψ : Test ((univ : Set Y) ×ˢ Ω) ψ) :
    let p := pairing ψ (fun q => (G q.2, F q.2)) (c ∘ Prod.snd)
    Integrable p (ν.prod μ) ∧ 0 ≤ ∫ q, p q ∂ν.prod μ := by
  let p₁ := pairing ψ (fun q => (G q.2, 0)) (fun _ => 0)
  let p₂ := pairing ψ (fun q => (0, F q.2)) (c ∘ Prod.snd)
  have hmap : MapsTo Prod.snd ((univ : Set Y) ×ˢ Ω) Ω := fun _ hq => hq.2
  have hi₁ : Integrable p₁ (ν.prod μ) :=
    hψ.integrable ((hG.comp continuousOn_snd hmap).prodMk continuousOn_const) continuousOn_const
  have hi₂ : Integrable p₂ (ν.prod μ) :=
    hψ.integrable (continuousOn_const.prodMk (h.continuousOn.comp continuousOn_snd hmap))
      (h.cost.comp continuousOn_snd hmap)
  intro p
  have : p = fun q => p₁ q + p₂ q := by
    funext q
    simp only [p, p₁, p₂, pairing, mul_zero, add_zero, ← add_assoc, ← map_add]
    simp
  rw [this]
  refine ⟨hi₁.add hi₂, ?_⟩
  have hd := hψ.smooth.differentiable one_ne_zero
  rw [integral_add hi₁ hi₂, integral_prod_symm _ hi₁, integral_prod _ hi₂]
  apply add_nonneg <;> apply integral_nonneg
  · intro x
    let i (y : Y) := (y,x)
    have hi : Isometry i := by intro a b; simp [i, Prod.edist_eq]
    have ht : Test univ (ψ ∘ i) :=
      ⟨hψ.smooth.comp (contDiff_id.prodMk contDiff_const), fun _ => hψ.nonneg _,
        hψ.compact.comp_isClosedEmbedding hi.isClosedEmbedding, by simp⟩
    have he : (fun y => p₁ (y,x)) = pairing (ψ ∘ i) (fun _ => G x) (fun _ => 0) := by
      funext y
      have hd' := (hd (i y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const x y))
      unfold i pairing
      rw [hd'.fderiv]; rfl
    dsimp only
    rw [he]
    exact (const (G x)).weak ht ν
  · intro y
    let i (x : E) := (y,x)
    have hi : Isometry i := by intro a b; simp [i, Prod.edist_eq]
    have ht : Test Ω (ψ ∘ i) := by
      refine ⟨hψ.smooth.comp (contDiff_const.prodMk contDiff_id), fun _ => hψ.nonneg _,
        hψ.compact.comp_isClosedEmbedding hi.isClosedEmbedding, ?_⟩
      intro x hx
      have hloc := hψ.loc (tsupport_comp_subset_preimage ψ hi.continuous hx)
      rw [interior_prod_eq] at hloc
      exact hloc.2
    have he : (fun x => p₂ (y,x)) = pairing (ψ ∘ i) F c := by
      funext x
      have hd' := (hd (i x)).hasFDerivAt.comp x
        ((hasFDerivAt_const y x).prodMk (hasFDerivAt_id x))
      unfold i pairing
      rw [hd'.fderiv]; rfl
    dsimp only
    rw [he]
    exact h.weak ht μ

/-- Test with a bump around the affine graph. -/
private lemma graph_weak {L : Y →L[ℝ] E} {g : Y → E} {φ : Y → ℝ} {k : E → ℝ} {u : Set E}
    (h : DivBound Ω (fun x => L (G x)) c) (hG : ContinuousOn G Ω)
    (hg : ContDiff ℝ 1 g) (hd : ∀ y, HasFDerivAt g L y) (hφ : Test s φ) (hk : Test u k)
    (hu : ∀ z ∈ u, ∀ y ∈ tsupport φ, z + g y ∈ interior Ω) :
    0 ≤ ∫ z, k z * (∫ y, pairing φ (fun y => G (z + g y)) (fun y => c (z + g y)) y ∂ν) ∂μ := by
  let ψ := fun q : Y × E => k (q.2 - g q.1) * φ q.1
  let e := fun q : Y × E => (q.1, q.2 + g q.1)
  have hψ : Test ((univ : Set Y) ×ˢ Ω) ψ := by
    have hK : IsCompact (e '' (tsupport φ ×ˢ tsupport k)) :=
      (IsCompact.prod hφ.compact hk.compact).image
        (continuous_fst.prodMk (continuous_snd.add (hg.continuous.comp continuous_fst)))
    have hsub : Function.support ψ ⊆ e '' (tsupport φ ×ˢ tsupport k) := by
      rintro ⟨y,x⟩ hne
      obtain ⟨hk, hφ⟩ := mul_ne_zero_iff.mp hne
      exact ⟨(y, x - g y),
        ⟨subset_tsupport _ hφ, subset_tsupport _ hk⟩, by simp [e]⟩
    refine ⟨(hk.smooth.comp (contDiff_snd.sub (hg.comp contDiff_fst))).mul
      (hφ.smooth.comp contDiff_fst), fun q => mul_nonneg (hk.nonneg _) (hφ.nonneg _),
      .of_support_subset_isCompact hK hsub, ?_⟩
    rw [interior_prod_eq, interior_univ]
    refine (closure_minimal hsub hK.isClosed).trans ?_
    rintro _ ⟨⟨y,z⟩, hy, rfl⟩
    exact ⟨mem_univ _, hu z (hk.subset hy.2) y hy.1⟩
  let p := pairing ψ (fun q => (G q.2, L (G q.2))) (c ∘ Prod.snd)
  obtain ⟨hi : Integrable p (ν.prod μ), hp : 0 ≤ ∫ q, p q ∂ν.prod μ⟩ :=
    prod_weak μ ν h hG hψ
  have he : MeasurePreserving e (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun y z => z + g y)
      (continuous_snd.add (hg.continuous.comp continuous_fst)).measurable
      (Eventually.of_forall fun y => (measurePreserving_add_right μ (g y)).map_eq)
  rw [← he.map_eq, integral_map he.measurable.aemeasurable
      (by rw [he.map_eq]; exact hi.aestronglyMeasurable),
      integral_prod_symm (fun x => p (e x)) ((he.integrable_comp hi.aestronglyMeasurable).mpr hi)] at hp
  refine hp.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => ?_)))
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let i (y : Y) := (y, z + g y)
  have hei : ψ ∘ i = fun y => k z * φ y := by ext; simp [i, ψ]
  have hdi : HasFDerivAt i ((ContinuousLinearMap.id ℝ Y).prod L) y :=
    (hasFDerivAt_id y).prodMk ((hd y).const_add z)
  have hh := ((hψ.smooth.differentiable one_ne_zero (i y)).hasFDerivAt.comp y hdi).fderiv
  rw [hei, fderiv_const_mul (hφ.smooth.differentiable one_ne_zero y)] at hh
  dsimp only
  unfold p pairing
  rw [mul_add, ← mul_assoc]
  exact congrArg₂ (· + ·)
    (DFunLike.congr_fun hh.symm (G (z + g y)))
    (congrArg (· * c (z + g y)) (congrFun hei y))

end

lemma nonneg (h : DivBound Ω (fun _ => 0) c) {x : E} (hx : x ∈ interior Ω) :
    0 ≤ c x := by
  borelize E
  by_contra! hneg
  obtain ⟨r, hr, hr'⟩ := exists_between hneg
  let s := Ω ∩ c ⁻¹' Iio r
  have hΩ := mem_interior_iff_mem_nhds.mp hx
  have hs : interior s ∈ 𝓝 x :=
    interior_mem_nhds.mpr (inter_mem hΩ ((h.cost.continuousAt hΩ) (gt_mem_nhds hr)))
  obtain ⟨k, hk, hc, hd, hnn, hkx⟩ := exists_contDiff_tsupport_subset (n := 1) hs
  have ht : Test s k := ⟨hd, fun x => (hnn (mem_range_self x)).1, hc, hk⟩
  let μ : Measure E := .addHaar
  have hp : 0 < ∫ y, k y ∂μ := integral_pos_of_integrable_nonneg_nonzero hd.continuous
    (hd.continuous.integrable_of_hasCompactSupport hc) ht.nonneg (by rw [hkx]; exact one_ne_zero)
  have hs' : DivBound s (fun _ => 0) (fun _ => r) :=
    (h.restrict inter_subset_left).mono continuousOn_const (fun _ hy => le_of_lt hy.2)
  have hw := hs'.weak ht μ
  simp only [pairing, map_zero, zero_add, integral_mul_const] at hw
  exact (mul_neg_of_pos_of_neg hp hr').not_ge hw

/-- Affine pullback when the field lifts. -/
lemma pull (h : DivBound Ω F c) (a : E) (L : Y →L[ℝ] E)
    (hG : ContinuousOn G Ω) (hlift : ∀ x ∈ Ω, L (G x) = F x)
    (hmap : MapsTo (fun y => a + L y) s (interior Ω)) :
    DivBound s (fun y => G (a + L y)) (fun y => c (a + L y)) := by
  let g y := a + L y
  have hg : ContDiff ℝ 1 g := contDiff_const.add L.contDiff
  have hd y : HasFDerivAt g L y := L.hasFDerivAt.const_add a
  have hm : MapsTo g s Ω := fun _ hy => interior_subset (hmap hy)
  replace h : DivBound Ω (fun x => L (G x)) c :=
    h.congr (fun x hx => (hlift x hx).symm) (fun _ _ => rfl)
  refine ⟨hG.comp hg.continuous.continuousOn hm, h.cost.comp hg.continuous.continuousOn hm, ?_⟩
  intro φ hφ _ _ ν _
  have hcg : Continuous (fun p : E × Y => p.1 + g p.2) :=
    continuous_fst.add (hg.continuous.comp continuous_snd)
  obtain ⟨u,v,hu,_,h0,hv,hm'⟩ := generalized_tube_lemma (s := {(0 : E)})
    isCompact_singleton hφ.compact (isOpen_interior.preimage hcg)
    (n := (fun p => p.1 + g p.2) ⁻¹' interior Ω)
    (by rintro ⟨z,y⟩ ⟨rfl,hy⟩; simpa using hmap (hφ.subset hy))
  let i z y := pairing φ (fun y => G (z + g y)) (fun y => c (z + g y)) y
  have hi : DivBound u (fun _ => 0) (fun z => ∫ y, i z y ∂ν) := by
    refine ⟨continuousOn_const, continuousOn_integral_of_compact_support hφ.compact ?_
      (fun z y _ hy => pair_out hy), ?_⟩
    · intro p hp
      apply ContinuousAt.continuousWithinAt
      by_cases hy : p.2 ∈ tsupport φ
      · have hm'' : Ω ∈ 𝓝 (p.1 + g p.2) := mem_interior_iff_mem_nhds.mp (hm' ⟨hp.1, hv hy⟩)
        exact ((((hφ.smooth.continuous_fderiv one_ne_zero).comp continuous_snd).continuousAt)
          |>.clm_apply ((hG.continuousAt hm'').comp_of_eq hcg.continuousAt (x := p) rfl)).add
            ((hφ.smooth.continuous.comp continuous_snd).continuousAt.mul
              ((h.cost.continuousAt hm'').comp_of_eq hcg.continuousAt (x := p) rfl))
      · refine continuousAt_const (y := (0:ℝ)) |>.congr ?_
        filter_upwards [(continuous_snd.continuousAt.eventually
          ((isClosed_tsupport φ).isOpen_compl.eventually_mem hy))] with q hq
        dsimp only [Function.uncurry, i]
        exact (pair_out hq).symm
    · intro k hk _ _ μ _
      simp only [pairing, map_zero, zero_add]
      exact graph_weak μ ν h hG hg hd hφ hk (fun z hz y hy => @hm' (z,y) ⟨hz,hv hy⟩)
  have hu0 : 0 ∈ interior u := by rw [hu.interior_eq]; exact h0 rfl
  simpa only [i, zero_add, g] using hi.nonneg hu0

private lemma at_flat (h : DivBound Ω F c) {x : E} (hx : x ∈ interior Ω)
    (hz : F x = 0) (hd : HasFDerivAt F (0 : E →L[ℝ] E) x) : 0 ≤ c x := by
  let s := Metric.ball (0 : E) 1
  let l := 𝓝[>] (0 : ℝ)
  have hs : (0 : E) ∈ interior s := by simp [s, Metric.isOpen_ball.interior_eq]
  have hmap : ∀ᶠ t in l, MapsTo (fun y : E => x + t • y) s (interior Ω) := by
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    intro y hy
    apply hr'
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    have : ‖y‖ < 1 := by simpa [s] using hy
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht.1.le this.le) ht.2
  have he : ∀ᶠ t in l, DivBound s (fun y => t⁻¹ • F (x + t • y)) (fun y => c (x + t • y)) := by
    filter_upwards [hmap, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    exact h.pull x (t • ContinuousLinearMap.id ℝ E) (G := fun z => t⁻¹ • F z)
      (continuousOn_const.smul h.continuousOn) (fun z _ => smul_inv_smul₀ ht'.ne' _) ht
  have ht y : Tendsto (fun p => x + p.1 • p.2) (l ×ˢ 𝓝[s] y) (𝓝 x) := by
    have hf : Tendsto Prod.fst (l ×ˢ 𝓝[s] y) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hg : Tendsto Prod.snd (l ×ˢ 𝓝[s] y) (𝓝 y) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    simpa using (hf.smul hg).const_add x
  refine nonneg (c := fun _ => c x) (of_tendsto he ?_ (fun y _ =>
    (h.cost.continuousAt (mem_interior_iff_mem_nhds.mp hx)).tendsto.comp (ht y))) hs
  intro y _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(ht y).eventually (hd.isLittleO.def hε),
    prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin]
  rintro ⟨t,z⟩ hp ⟨ht : 0 < t,hz'⟩
  have hb : ‖F (x + t • z)‖ ≤ ε * (t * ‖z‖) := by
    simpa [hz, norm_smul, Real.norm_of_nonneg ht.le] using hp
  change dist (t⁻¹ • F (x + t • z)) 0 < ε
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht]
  refine hb.trans_lt ?_
  rw [mul_comm t ε]
  exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right ht (by simpa [s] using hz')) hε

/-- Weak bound implies pointwise bound at any differentiability point. -/
lemma le (h : DivBound Ω F c) {x : E} (hx : x ∈ interior Ω)
    {t : ℝ} (hd : HasDivAt F t x) : t ≤ c x := by
  let L := fderiv ℝ F x
  let G y := F x + L (y-x)
  have hG y : HasFDerivAt G L y := by
    exact (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_add (F x)
  have hbd : DivBound Ω (fun y => -G y) (fun _ => -t) :=
    of_contDiff (contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))).neg
      continuousOn_const (fun y _ => HasDivAt.neg (by
        rw [← hd.trace]
        exact .of_hasFDerivAt (hG y)))
  rw [← sub_nonneg, sub_eq_add_neg]
  refine (h.add hbd).at_flat hx (by simp [G]) ?_
  change HasFDerivAt (F + -G) _ _
  simpa [L] using hd.differentiableAt.hasFDerivAt.add (hG x).neg

/-! Locality of the divergence bound. -/

lemma of_local (hF : ContinuousOn F Ω) (hc : ContinuousOn c Ω)
    (h : ∀ x ∈ interior Ω, ∃ s ∈ 𝓝 x, DivBound s F c) :
    DivBound Ω F c := by
  classical
  refine ⟨hF, hc, ?_⟩
  intro φ hφ _ _ μ _
  have he (x : interior Ω) :
      ∃ (s : Set E) (b : ContDiffBump x.val), DivBound s F c ∧ tsupport b ⊆ interior s := by
    obtain ⟨s,hs,hd⟩ := h x x.prop
    obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (interior_mem_nhds.mpr hs)
    exact ⟨s, ⟨r/2,r,half_pos hr,half_lt_self hr⟩, hd,
      by rw [ContDiffBump.tsupport_eq]; exact hr'⟩
  choose s b hd hb using he
  let U (x : interior Ω) := Metric.ball x.val (b x).rIn
  have hcvr : tsupport φ ⊆ ⋃ x, U x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hφ.loc hx⟩, Metric.mem_ball_self (b _).rIn_pos⟩
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover hφ.compact _ (fun _ => Metric.isOpen_ball) hcvr
  clear hcvr
  induction t using Finset.induction_on generalizing φ with
  | empty =>
    rw [show pairing φ F c = 0 from funext fun x =>
      pair_out (fun hx => by simpa using ht hx)]
    simp
  | @insert x t _ ih =>
    let ψ y := φ y * b x y
    let χ y := φ y * (1 - b x y)
    have hψ : Test (s x) ψ := ⟨hφ.smooth.mul (b x).contDiff,
      fun y => mul_nonneg (hφ.nonneg y) (b x).nonneg, hφ.compact.mul_right,
      tsupport_mul_subset_right.trans (hb x)⟩
    have hχ : Test Ω χ := ⟨hφ.smooth.mul (contDiff_const.sub (b x).contDiff),
      fun y => mul_nonneg (hφ.nonneg y) (sub_nonneg.mpr (b x).le_one), hφ.compact.mul_right,
      tsupport_mul_subset_left.trans hφ.loc⟩
    have eq : pairing φ F c = fun y => pairing ψ F c y + pairing χ F c y := by
      funext y
      unfold pairing
      rw [show φ = ψ + χ by ext; simp [ψ, χ, mul_sub],
        fderiv_add (hψ.smooth.differentiable one_ne_zero y)
          (hχ.smooth.differentiable one_ne_zero y),
        Pi.add_apply, add_apply, add_mul]
      abel
    rw [eq, integral_add (hψ.integrable (hd x).continuousOn (hd x).cost)
      (hχ.integrable hF hc)]
    refine add_nonneg ((hd x).weak hψ μ) (ih hχ ?_)
    intro y hy
    have hy' := ht (tsupport_mul_subset_left hy)
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hy'
    refine hy'.resolve_left (fun hu => ?_)
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
    filter_upwards [(b x).eventuallyEq_one_of_mem_ball hu] with z hz
    simp [χ, hz]

lemma of_local_add (hF : ContinuousOn F Ω) (hc : ContinuousOn c Ω)
    (h : ∀ x ∈ interior Ω, ∀ ε > (0:ℝ), ∃ s ∈ 𝓝 x, DivBound s F (fun y => c y + ε)) :
    DivBound Ω F c := by
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), DivBound Ω F (fun y => c y + ε) :=
    eventually_mem_nhdsWithin.mono fun ε hε =>
      of_local hF (hc.add continuousOn_const) (fun x hx => h x hx ε hε)
  refine of_tendsto he (fun x hx => (hF x hx).tendsto.comp tendsto_snd) (fun x hx => ?_)
  rw [← add_zero (c x)]
  exact ((hc x hx).tendsto.comp tendsto_snd).add (tendsto_fst.mono_right nhdsWithin_le_nhds)

end OAI.NumberTheory.BSD.RADCOM.DivBound
