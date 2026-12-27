module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Resolve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirMirror

/-!
# Closed energy inequalities

Sampling handles radial and paired estimates. Local stationary property
then extends right up to the boundary via clamping and lower semicontinuity.
For uniqueness, we include an argument detecting scalar constancy:
via two-hole paint, Dirichlet energy must be positive on a nonconstant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
variable {f g : S → X}

lemma constant_cost (o : X) : energy (fun _ : S => o) = 0 :=
  (constant_resolution (fun h => lower h) o).2

section
variable [MeasurableSpace S] [BorelSpace S]

def surplus (o : X) (f : S → X) :=
  energy f - ((dir ℝ).mass (fun z => dist (f z) o)).real univ

lemma surplus_mix (hf : ∀ z, NiceAt f z) (o : X)
    {t : S → ℝ} (ht : ∀ z, NiceAt t z) (h : ∀ z, t z ∈ dom) :
    surplus o (fun z => mix (t z) (f z) o) ≤ surplus o f := by
  have hg z := (ht z).mix (hf z) (niceAt_const (y:=o))
  exact le_of_tendsto_of_tendsto'
    ((cost_limit hg).sub (scalar_limit fun z => (hg z).dist niceAt_const))
    ((cost_limit hf).sub (scalar_limit fun z => (hf z).dist niceAt_const))
    (fun s => j_radial s.H _ o (t:=t ∘ s.center) (fun _ => h _))

lemma surplus_const (o x : X) : surplus o (fun _ : S => x) = 0 := by
  simp [surplus,constant_cost,dir_const]

namespace Impl

lemma dir_dist_le_energy (hf : ∀ z, NiceAt f z) (o : X) :
    ((dir ℝ).mass (fun z => dist (f z) o)).real univ ≤ energy f := by
  have h := surplus_mix hf o (t:=fun _ => 1) (fun _ => niceAt_const)
    (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [mix_one,surplus_const] at h
  exact sub_nonneg.mp h

lemma energy_le_radial (hf : ∀ z, NiceAt f z) (o : X) :
    energy f ≤ 2 * ((dir X).mass f).real univ -
      ((dir ℝ).mass (fun z => dist (f z) o)).real univ := by
  rw [← (resolved hf).reflection]
  have h := dir_dist_le_energy (mirror_nice hf) o
  rw [measureReal_def, ← dir_mass_mirror]
  exact le_sub_iff_add_le.mpr (add_le_add le_rfl h)

lemma energy_pair (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    {t : S → ℝ} (ht : ∀ z, NiceAt t z) (ht' : ∀ z, t z ∈ Icc (0:ℝ) 1) :
    energy (fun z => mix (t z) (f z) (g z)) +
      energy (fun z => mix (t z) (g z) (f z)) ≤
      energy f + energy g +
        ( ((dir ℝ).mass (fun z => (1 - 2 * t z) * dist (f z) (g z))).real univ -
          ((dir ℝ).mass (fun z => dist (f z) (g z))).real univ ) / 2 :=
  have hd z := (hf z).dist (hg z)
  le_of_tendsto_of_tendsto'
    ((cost_limit fun z => (ht z).mix (hf z) (hg z)).add
      (cost_limit fun z => (ht z).mix (hg z) (hf z)))
    (((cost_limit hf).add (cost_limit hg)).add
      (((scalar_limit fun z =>
        (niceAt_const.sub (niceAt_const.mul (ht z))).mul (hd z)).sub
          (scalar_limit hd)).div_const _))
    (fun s => j_pair s.H _ _ (t:=t ∘ s.center) (fun _ => ht' _))

lemma energy_swap (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    {θ : S → ℝ} (hθ : ∀ z, NiceAt θ z) :
    energy (fun z => mix ((1 - Real.cos (θ z)) / 2) (f z) (g z)) +
      energy (fun z => mix ((1 - Real.cos (θ z)) / 2) (g z) (f z)) ≤
      energy f + energy g +
        (∫ z, dist (f z) (g z) ^ 2 ∂((dir ℝ).mass θ)) / 2 := by
  apply (energy_pair hf hg (t:=fun z => (1 - Real.cos (θ z)) / 2)
    (fun z => by
      simp_rw [div_eq_mul_inv]
      exact (niceAt_const.sub (hθ z).cos).mul niceAt_const)
    (fun z => ⟨by linarith [Real.cos_le_one (θ z)], by linarith [Real.neg_one_le_cos (θ z)]⟩)).trans
  simp_rw [show ∀ c : ℝ, 1 - 2 * ((1-c)/2) = c from fun _ => by ring]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr ?_) (by norm_num))
  rw [← setIntegral_univ, ← dir_cos_real MeasurableSet.univ isCompact_univ
    (fun z _ => (hf z).dist (hg z)) (fun z _ => hθ z)]
  exact le_add_of_nonneg_right measureReal_nonneg

end Impl
end

namespace Impl

lemma energy_min (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    {u : Set S} (h : On f u) (he : EqOn f g uᶜ) :
    energy f ≤ energy g := by
  borelize S
  let d z := dist (f z) (g z)
  let t ε z := 1 - ε / max ε (d z)
  let G ε z := mix (t ε z) (g z) (f z)
  have hd z : NiceAt d z := (hf z).dist (hg z)
  have main (ε : ℝ) (hε : 0 < ε) : (∀ z, NiceAt (G ε) z) ∧
      energy (G ε) ≤ energy g ∧ ∀ z, dist (f z) (G ε z) ≤ ε := by
    have pos z := hε.trans_le (le_max_left ε (d z))
    have ht z : NiceAt (t ε) z := by
      have hl := ((LipschitzWith.const ε).max LipschitzWith.id).lipAt.comp_nice (hd z)
      have hc : ContDiffAt ℝ 1 (fun x => 1 - ε/x) (max ε (d z)) := by
        fun_prop (disch := exact (pos z).ne')
      exact hc.lipAt.comp_nice (f:=fun z => max ε (d z)) hl
    have ht' z : t ε z ∈ dom :=
      ⟨sub_nonneg.mpr ((div_le_one (pos z)).mpr (le_max_left ..)),
        sub_le_self _ (div_nonneg hε.le (pos z).le)⟩
    have hs z (hz : d z ≤ ε) : t ε z = 0 := by
      simp [t,max_eq_left hz,hε.ne']
    let F z := mix (t ε z) (f z) (g z)
    have low : energy f ≤ energy F := by
      refine energy_stationary hf (fun z => (ht z).mix (hf z) (hg z))
        ((isClosed_le continuous_const (continuous_of_nice hd)).isCompact
         : IsCompact {z | ε ≤ d z}) (fun z hz => h z ?_) ?_
      · exact of_not_not fun hz' => (dist_pos.mp (hε.trans_le hz)) (he hz')
      · intro z hz
        change ¬ ε ≤ d z at hz
        simp [F,hs z (not_le.mp hz).le]
    have eq z : (1 - 2*t ε z)*d z = ε - |ε - d z| := by
      rcases le_total (d z) ε with hz|hz
      · rw [hs z hz,abs_of_nonneg (sub_nonneg.mpr hz)]; ring
      unfold t
      rw [max_eq_right hz,abs_of_nonpos (sub_nonpos.mpr hz)]
      have := hε.trans_le hz
      field_simp
      ring
    refine ⟨fun z => (ht z).mix (hg z) (hf z), ?_, ?_⟩
    · apply le_of_add_le_add_left (a:=energy f)
      apply (add_le_add low le_rfl).trans
      refine (energy_pair hf hg ht ht').trans
        (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by norm_num)))
      refine ENNReal.toReal_mono (dir_finite hd).ne
        (dir_le' MeasurableSet.univ (fun z _ => hd z) ?_)
      intro x _ y _
      change dist ((1 - 2*t ε x)*d x) ((1 - 2*t ε y)*d y) ≤ dist (d x) (d y)
      rw [eq,eq]
      simp only [Real.dist_eq,sub_sub_sub_cancel_left]
      simpa using abs_abs_sub_abs_le_abs_sub (ε - d y) (ε - d x)
    · intro z
      unfold G
      rw [dist_comm,dist_mix_right (ht' z),dist_comm]
      change (1 - (1 - ε / max ε (d z))) * d z ≤ ε
      rw [sub_sub_cancel, div_mul_eq_mul_div, div_le_iff₀ (pos z)]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) hε.le
  by_contra! hc
  have hu : TendstoUniformly G f tiny := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [tiny_Ioo hε] with δ hδ z using ((main δ hδ.1).2.2 z).trans_lt hδ.2
  have hl := energy_lsc (l:=tiny) (eventually_mem_nhdsWithin.mono fun ε he => (main ε he).1) hf hu hc
  obtain ⟨ε,he,hlt⟩ := (eventually_mem_nhdsWithin.and hl).exists
  exact hlt.not_ge (main ε he).2.1

end Impl

/-! ## Constancy -/

lemma paint_bool (H : Config S Bool) (d : Bool → ℝ) (h₀ : d false = 0)
    (h₁ : 0 < d true) : 0 < H.P d := by
  by_contra! h
  have hs : H.slope d true = 0 := by
    simpa [Config.P, finsum_eq_sum_of_fintype,h₀,h₁.ne',Real.pi_ne_zero]
      using h.antisymm (H.P_nonneg d)
  let f := H.paint d
  let b := d true
  let c := (H.hole true).map
  have le : f ≤ fun _ => b := by
    rw [← H.paint_const]
    exact H.paint_mono (by rintro (_|_); exact h₀.le.trans h₁.le; exact le_rfl)
  obtain ⟨t,ht,hr⟩ := H.exists_room_exp
  have cap (z : ℂ) (hz : ‖z‖ ≤ Real.exp t) : f (c z) = b := by
    rcases le_total ‖z‖ 1 with hz'|hz'
    · exact H.paint_disk d true ⟨z,mem_closedBall_zero_iff.mpr hz',rfl⟩
    have he := Real.exp_log (zero_lt_one.trans_le hz')
    have m := mean_paint (Real.log_nonneg hz') (hr.mono (he.le.trans hz)) d true
    rw [he,hs,mul_zero,add_zero] at m
    refine (le _).antisymm (le_of_not_gt fun hlt => ?_)
    have h := circleAverage_lt m.continuousOn (continuousOn_const (c:=b))
      (fun _ _ => le _) ⟨z,by simp,hlt⟩
    rw [m.eqn, Real.circleAverage_const] at h
    exact lt_irrefl _ h
  have low {p} (hp : p ∈ (H.hole false).disk) : f p ≠ b :=
    ((H.paint_disk _ _ hp).trans h₀).trans_lt h₁ |>.ne
  have op : IsOpen {p | f p = b} := by
    refine isOpen_iff_mem_nhds.mpr (fun p hp => ?_)
    change f p = b at hp
    by_cases h : p ∈ (H.hole true).disk
    · have ha := c.isOpen_image isOpen_ball (ball_subset_closedBall.trans (hr.domain true))
      have hm : p ∈ c '' ball 0 (Real.exp t) :=
        image_mono (closedBall_subset_ball (Real.one_lt_exp_iff.mpr ht)) h
      exact mem_of_superset (ha.mem_nhds hm) (by
        rintro _ ⟨z,hz,rfl⟩
        exact cap z (mem_ball_zero_iff.mp hz).le)
    have hf : p ∈ H.free := H.mem_free.mpr (by
      rintro (_|_)
      · exact fun hz => low hz hp
      exact h)
    exact ((H.paint_harm d _ hf).1.eq_of_max
      (.of_forall fun z => (le z).trans hp.ge)).mono fun _ he => he.trans hp
  have all := IsClopen.eq_univ ⟨isClosed_eq (H.paint_continuous d) continuous_const,op⟩
    ⟨_, H.paint_disk d true (H.hole true).center_disk⟩
  exact low (H.hole false).center_disk (Set.eq_univ_iff_forall.mp all _)

lemma dir_pos [MeasurableSpace S] [BorelSpace S] {v : S → ℝ}
    (hv : ∀ z, NiceAt v z) {x y} (h : v x < v y) :
    0 < ((dir ℝ).mass v).real univ := by
  obtain ⟨a,hx,h⟩ := exists_between h
  obtain ⟨b,hb,hy⟩ := exists_between h
  let l (s : ℝ) := max 0 (min (b-a) (s-a))
  have lip : LipschitzWith 1 l := by
    simpa [l] using (LipschitzWith.const 0).max ((LipschitzWith.const (b-a)).min
      ((LipschitzWith.id (α:=ℝ)).sub (LipschitzWith.const a)))
  obtain ⟨c,hc,-,hca⟩ := exists_chart_ball _ 1
    ((hv x).continuousAt.preimage_mem_nhds (ge_mem_nhds hx))
  obtain ⟨d,hd,-,hdb⟩ := exists_chart_ball _ 1
    ((hv y).continuousAt.preimage_mem_nhds (le_mem_nhds hy))
  let hole : Bool → Hole S
    | false => ⟨c,hc⟩
    | true => ⟨d,hd⟩
  let g (i : Bool) := if i then b-a else 0
  have he (i) (p) (hp : p ∈ (hole i).disk) : l (v p) = g i := by
    cases i
    · exact max_eq_left (le_trans (min_le_right ..) (sub_nonpos.mpr (hca hp)))
    · have : b ≤ v p := hdb hp
      simp [l,g,min_eq_left (sub_le_sub_right this a),max_eq_right (sub_nonneg.mpr hb.le)]
  have inj : Function.Injective g := by
    have hne : g false ≠ g true := (sub_pos.mpr hb).ne
    rintro (_|_) (_|_) hh
    · rfl
    · exact (hne hh).elim
    · exact (hne hh.symm).elim
    · rfl
  let H : Config S Bool := ⟨hole,fun i j hij =>
    disjoint_left.mpr fun p hp hp' => hij (inj ((he i p hp).symm.trans (he j p hp')))⟩
  refine (paint_bool H g rfl (sub_pos.mpr hb)).trans_le
    ((H.P_le_dir g (fun z => lip.lipAt.comp_nice (hv z)) he).trans ?_)
  exact ENNReal.toReal_mono (dir_finite hv).ne
    (dir_le' MeasurableSet.univ (fun z _ => hv z) (fun z _ w _ => by
      simpa using lip.dist_le_mul (v z) (v w)))

namespace Impl
variable {ι : Type} [Finite ι] [Nonempty ι]

lemma eq_solve_of_energy_le (hf : ∀ z, NiceAt f z)
    (H : Config S ι) (x : ι → X) (he : ∀ i, ∀ z ∈ (H.hole i).disk, f z = x i)
    (hle : energy f ≤ energy (solve H x)) :
    f = solve H x := by
  borelize S
  let g := solve H x
  let m z := mix (1/2) (f z) (g z)
  have hg z : NiceAt g z := by
    obtain ⟨_,h⟩ := solve_lip H x
    exact h.lipAt.niceAt
  have eq (i) (p) (hp : p ∈ (H.hole i).disk) : f p = g p :=
    (he i p hp).trans (solve_disk H x i hp).symm
  have hl : energy g ≤ energy m := by
    refine energy_min hg (fun z => niceAt_const.mix (hf z) (hg z)) (on_solve H x) ?_
    intro p hp
    rw [mem_compl_iff,H.mem_free] at hp
    push Not at hp
    obtain ⟨i,hp⟩ := hp
    simp [m,eq i p hp]
  have pair := energy_pair hf hg (fun _ => niceAt_const) (fun _ => in_half)
  rw [show (fun z => mix (1/2) (g z) (f z)) = m from funext fun z => mid_comm ..,
    show (1:ℝ) - 2 * (1/2) = 0 from by norm_num] at pair
  simp [dir_const,-one_div] at pair
  funext p
  by_contra h
  let i := Classical.arbitrary ι
  let q := (H.hole i).center
  have hd : dist (f q) (g q) < dist (f p) (g p) := by
    rw [eq i q (H.hole i).center_disk,dist_self]
    exact dist_pos.mpr h
  change energy f ≤ energy g at hle
  change energy m + energy m ≤ _ at pair
  linarith only [pair,hl,hle,dir_pos (fun z => (hf z).dist (hg z)) hd]

end Impl
end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
