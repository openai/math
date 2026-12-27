module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Heat.Maximum

/-! # Proximal iteration and naturality: conclusion

The essential estimate against the trial limit gives a uniform Cauchy bound
between sweeps at different small radii. Thus the sweep limit exists, is
Lipschitz, and agrees a.e. with the trial limit. By the lower semicontinuity
argument in Trial, this identifies it as the minimizer. Since the sweep
did not depend on the level or ball, we have minimality among all regular
fields. Then the standard CAT proximal inequality gives the EVI.

Finally, the uniform Cauchy bound allows extending the construction
naturally to pointwise limits with a common Lipschitz constant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular.Heat
open scoped UpperHalfPlane MatrixGroups

def rate (L : ℝ≥0) (r : ℝ) := Real.sqrt (3000*r*L^2)

lemma rate_zero (L : ℝ≥0) : Tendsto (rate L) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous (rate L) := by unfold rate; fun_prop
  simpa [rate] using (this.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto

variable {r : ℝ} {L : ℝ≥0}
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
  {f g : ℍ → X}

def Fast (L : ℝ≥0) (f : ℍ → X) : Prop :=
  ∀ ⦃r s⦄, Tiny r → Tiny s → ∀ z, dist (sweep r f z) (sweep s f z) ≤ rate L r + rate L s

lemma Box.fast (u : Box X) : Fast u.L u.f := by
  obtain ⟨T⟩ := exists_trial u
  intro r s hr hs z
  have hc := (sweep_lip hr u.lip).continuous.dist (sweep_lip hs u.lip).continuous
  have hae : ∀ᵐ z, dist (sweep r u.f z) (sweep s u.f z) ≤ rate u.L r + rate u.L s := by
    filter_upwards [T.estimate hr,T.estimate hs] with z hz hz'
    exact (dist_triangle_left ..).trans
      (add_le_add (Real.le_sqrt_of_sq_le hz) (Real.le_sqrt_of_sq_le hz'))
  exact (isClosed_le hc continuous_const).closure_subset (Measure.dense_of_ae hae z)

lemma Fast.tendsto (h : Fast L f) (z) :
    Tendsto (fun r ↦ sweep r f z) (𝓝[>] 0) (𝓝 (step f z)) := by
  have hc : Cauchy (map (fun r ↦ sweep r f z) (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨by infer_instance,fun ε hε ↦ ?_⟩
    have he := tiny_often.and ((rate_zero L).eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨_, image_mem_map he, ?_⟩
    rintro _ ⟨r,⟨hr,hr'⟩,rfl⟩ _ ⟨s,⟨hs,hs'⟩,rfl⟩
    exact (h hr hs z).trans_lt ((add_lt_add hr' hs').trans_eq (add_halves _))
  obtain ⟨x,hx⟩ := CompleteSpace.complete hc
  rw [step_eq hx]
  exact hx

lemma Fast.step_lip (h : Fast L f) (hl : LipschitzWith L f) :
    LipschitzWith (2*L) (step f) :=
  lip_limit (tiny_often.mono fun _ hr ↦ sweep_lip hr hl) h.tendsto

lemma Fast.dist_step (h : Fast L f) (hr : Tiny r) (z) :
    dist (step f z) (sweep r f z) ≤ rate L r := by
  simpa using le_of_tendsto_of_tendsto ((h.tendsto z).dist tendsto_const_nhds)
    ((rate_zero L).add tendsto_const_nhds) (tiny_often.mono fun _ hs ↦ h hs hr z)

lemma Box.step_ok (u : Box X) : Eligible u (step u.f) := by
  refine eligible_lip u (u.fast.step_lip u.lip) (fun γ hγ z ↦ ?_) (fun z ↦ ?_)
  · exact tendsto_nhds_unique_of_eventuallyEq (u.fast.tendsto _) (u.fast.tendsto _)
      (tiny_often.mono fun _ hr ↦ sweep_period hr u.lip u.period γ hγ z)
  · exact le_of_tendsto ((u.fast.tendsto z).dist tendsto_const_nhds)
      (tiny_often.mono fun _ hr ↦ sweep_bound u hr z)

lemma Trial.ae_step {u : Box X} (t : Trial u) : t.x =ᵐ[volume] step u.f := by
  obtain ⟨r,hr,ht⟩ := exists_seq_forall_of_frequently tiny_often.frequently
  filter_upwards [ae_all_iff.mpr (fun n ↦ t.estimate (ht n))] with z hz
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.dist ((u.fast.tendsto z).comp hr)) ((rate_zero u.L).comp hr)
    (fun n ↦ Real.le_sqrt_of_sq_le (hz n)))

omit [CAT0 X] [CompleteSpace X] [WSpace X] in
lemma exists_box (hl : LipschitzWith L f) (hf : arena.Reg f) (hg : arena.Reg g) :
    ∃ u : Box X, f = u.f ∧ L = u.L ∧ Eligible u g := by
  obtain ⟨K,hn,hfin,pf,pg⟩ := hf.per.both hg.per
  obtain ⟨B,hB⟩ := (hf.bound.union hg.bound).subset_closedBall (f (Classical.arbitrary ℍ))
  exact ⟨⟨K,hn,hfin,_,B,f,L,pf,fun z ↦ hB (.inl (mem_range_self z)),hl⟩,
    rfl,rfl,hg,pg,fun z ↦ hB (.inr (mem_range_self z))⟩

lemma fast_reg (hl : LipschitzWith L f) (hf : arena.Reg f) : Fast L f := by
  obtain ⟨u,rfl,rfl,_⟩ := exists_box hl hf hf
  exact u.fast

lemma step_reg (hl : LipschitzWith L f) (hf : arena.Reg f) : arena.Reg (step f) := by
  obtain ⟨u,rfl,rfl,_⟩ := exists_box hl hf hf
  exact u.step_ok.reg

lemma step_min (hl : LipschitzWith L f) (hf : arena.Reg f) (hg : arena.Reg g) :
    cost f (step f) ≤ cost f g := by
  obtain ⟨u,rfl,rfl,hg'⟩ := exists_box hl hf hg
  obtain ⟨t⟩ := exists_trial u
  exact t.minimal u.step_ok t.ae_step hg'

lemma step_energy (hl : LipschitzWith L f) (hf : arena.Reg f) :
    arena.J (step f) ≤ arena.J f := by
  have hm := step_min hl hf hf
  rw [cost,cost,d2sq_self,add_zero] at hm
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_right (d2sq_nonneg ..)).trans hm) coeff_pos

lemma step_variational (hl : LipschitzWith L f) (hf : arena.Reg f) (hg : arena.Reg g) :
    d2sq (step f) g + cost f (step f) ≤ cost f g := by
  have hs := step_reg hl hf
  let w (t : ℝ) := (1-t) * d2sq (step f) g + cost f (step f)
  have ht : Tendsto w (𝓝[>] 0) (𝓝 (d2sq (step f) g + cost f (step f))) := by
    have hc : Continuous w := by unfold w; fun_prop
    simpa [w] using (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  apply le_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hm := (step_min hl hf (hs.mix hg (.const t))).trans
    (cost_mix (Ioc_subset_Icc_self ht) hf hs hg)
  apply le_of_mul_le_mul_left _ ht.1
  unfold w
  linear_combination hm

lemma prox_ok (hl : LipschitzWith L f) (hf : arena.Reg f) (T : ℕ) :
    LipschitzWith (2^T * L) (prox T f) ∧ arena.Reg (prox T f) := by
  induction T with
  | zero => simpa [hf]
  | succ T ih =>
    rw [prox_succ,pow_succ',mul_assoc]
    exact ⟨(fast_reg ih.1 ih.2).step_lip ih.1,step_reg ih.1 ih.2⟩

namespace Proof

lemma prox_reg (hl : LipschitzWith L f) (hf : arena.Reg f) (T : ℕ) :
    arena.Reg (prox T f) :=
  (prox_ok hl hf T).2

lemma cool_finite (hl : LipschitzWith L f) (hf : arena.Reg f) : Cool f := by
  refine ⟨⟨_,hl⟩, fun T z ↦ ?_⟩
  obtain ⟨hl',hf'⟩ := prox_ok hl hf T
  rw [prox_succ]
  exact (fast_reg hl' hf').tendsto z

lemma prox_evi (hl : LipschitzWith L f) (hf : arena.Reg f) (hg : arena.Reg g) (T : ℕ) :
    d2sq (prox T f) g + coeff * T * arena.J (prox T f) ≤
      d2sq f g + coeff * T * arena.J g := by
  induction T with
  | zero => simp
  | succ T ih =>
    obtain ⟨hl',hf'⟩ := prox_ok hl hf T
    have h := step_variational hl' hf' hg
    unfold cost at h
    have := coeff_pos
    rw [prox_succ,Nat.cast_succ]
    linear_combination ih + h + coeff * (T:ℝ) * step_energy hl' hf' +
      d2sq_nonneg (prox T f) (step (prox T f))

end Proof

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℍ → X}

lemma fast_limit (h : ∀ᶠ i in l, LipschitzWith L (F i) ∧ arena.Reg (F i))
    (ht : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) : Fast L f := by
  intro r s hr hs z
  exact le_of_tendsto ((sweep_limit hr (h.mono fun _ ↦ And.left) ht z).dist
    (sweep_limit hs (h.mono fun _ ↦ And.left) ht z))
    (h.mono fun _ hi ↦ fast_reg hi.1 hi.2 hr hs z)

lemma step_limit (h : ∀ᶠ i in l, LipschitzWith L (F i) ∧ arena.Reg (F i))
    (ht : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) (z) :
    Tendsto (fun i ↦ step (F i) z) l (𝓝 (step f z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨r,hr,hr'⟩ := (tiny_often.and ((rate_zero L).eventually (gt_mem_nhds hε'))).exists
  filter_upwards [h,Metric.tendsto_nhds.mp
    (sweep_limit hr (h.mono fun _ ↦ And.left) ht z) _ hε'] with i hi hi'
  apply (dist_triangle _ (sweep r (F i) z) _).trans_lt
  apply (add_le_add ((fast_reg hi.1 hi.2).dist_step hr z)
    (dist_triangle_right _ _ (sweep r f z))).trans_lt
  change rate L r < ε/3 at hr'
  linarith [(fast_limit h ht).dist_step hr z]

lemma Proof.cool_limit (h : ∀ᶠ i in l, LipschitzWith L (F i) ∧ arena.Reg (F i))
    (ht : ∀ z, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) :
    Cool f ∧ ∀ T z, Tendsto (fun i ↦ prox T (F i) z) l (𝓝 (prox T f z)) := by
  have hp T := h.mono fun _ hi ↦ prox_ok hi.1 hi.2 T
  have he T z : Tendsto (fun i ↦ prox T (F i) z) l (𝓝 (prox T f z)) := by
    induction T generalizing z with
    | zero => exact ht z
    | succ T ih =>
      simp_rw [prox_succ]
      exact step_limit (hp T) ih z
  refine ⟨⟨⟨_,lip_limit (h.mono fun _ ↦ And.left) ht⟩,fun T z ↦ ?_⟩,he⟩
  rw [prox_succ]
  exact (fast_limit (hp T) (he T)).tendsto z

end Modular.Heat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
