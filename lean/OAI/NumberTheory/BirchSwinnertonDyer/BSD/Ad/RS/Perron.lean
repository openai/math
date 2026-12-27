module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.PaintCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Disk

/-! # Existence by Perron's method
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real


lemma HarmOn.harnack {f : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hf : HarmOn f (ball c R))
    (hc : ContinuousOn f (closedBall c R))
    (hn : ∀ z ∈ sphere c R, 0 ≤ f z)
    (hw : w ∈ ball c (R/2)) : f w ≤ 4 * f c := by
  rw [mem_ball] at hw
  have hr : 0 < R := by linarith [@dist_nonneg ℂ _ w c]
  have hw' : w ∈ ball c R := by rw [mem_ball]; linarith
  have hg := hc.mono sphere_subset_closedBall
  rw [hf.eq_poisson hc hg (fun _ _ ↦ rfl) (ball_subset_closedBall hw'),
    Poisson.real_extend hg hw', ← hf.average hc hr, ← smul_eq_mul, ← Real.circleAverage_smul]
  refine Real.circleAverage_mono
    (((Poisson.ker_continuousOn hw').mul hg).circleIntegrable hr.le)
    ((continuousOn_const.smul hg).circleIntegrable hr.le) ?_
  rw [abs_of_pos hr]
  intro z hz
  refine mul_le_mul_of_nonneg_right ?_ (hn z hz)
  rw [mem_sphere] at hz
  have h : R/2 < dist z w := by linarith [dist_triangle z w c]
  rw [poissonKernel_def, sub_sub_sub_cancel_right, ← dist_eq_norm,hz,
    ← dist_eq_norm, ← dist_eq_norm, div_le_iff₀ (sq_pos_of_pos ((half_pos hr).trans h))]
  nlinarith

namespace Config

variable {X : Type} [MetricSpace X] [Surface X] {ι : Type}
    (H : Config X ι) (d : ι → ℝ)

namespace Perron

structure Lower (v : X → ℝ) : Prop where
  continuous : Continuous v
  sub : SubOn v H.free
  bound (i) : ∀ x ∈ (H.hole i).disk, v x ≤ d i

def envelope (x : X) : ℝ := sSup ((· x) '' {v | Lower H d v})

variable {H d} {v w : X → ℝ}

lemma Lower.max (hv : Lower H d v) (hw : Lower H d w) : Lower H d (fun x ↦ max (v x) (w x)) :=
  ⟨hv.continuous.max hw.continuous,hv.sub.max hw.sub,
    fun i _ hx ↦ max_le (hv.bound i _ hx) (hw.bound i _ hx)⟩

lemma exists_lower (H) (d) [Finite ι] : ∃ v, Lower (X:=X) (ι:=ι) H d v := by
  obtain ⟨b,hb⟩ := (finite_range d).bddBelow
  exact ⟨fun _ ↦ b,continuous_const,subOn_const, fun i _ _ ↦ hb (mem_range_self i)⟩

variable [CompactSpace X] [ConnectedSpace X] [Finite ι] [Nonempty ι]

lemma Lower.compare (hv : Lower H d v) (hw : Lower H (-d) w) : v ≤ -w := by
  intro x
  have h := H.exterior_max' (hv.continuous.add hw.continuous) (hv.sub.add hw.sub) (by
    intro i y hy
    exact (add_le_add (hv.bound i y hy) (hw.bound i y hy)).trans_eq (add_neg_cancel _)) x
  rw [Pi.neg_apply]; rw [Pi.add_apply] at h; linarith


variable (H d)
lemma bdd (x) : BddAbove ((· x) '' {v | Lower H d v}) := by
  obtain ⟨w,hw⟩ := exists_lower H (-d)
  exact ⟨-w x, by rintro _ ⟨v,hv,rfl⟩; exact Lower.compare hv hw x⟩

omit [CompactSpace X] [ConnectedSpace X] [Nonempty ι] in
lemma envelope_le {x} {a} (h : ∀ v, Lower H d v → v x ≤ a) : envelope H d x ≤ a := by
  obtain ⟨v,hv⟩ := exists_lower H d
  exact csSup_le ⟨_,v,hv,rfl⟩ (by rintro _ ⟨w,hw,rfl⟩; exact h w hw)

variable {H d}
lemma Lower.le (hv : Lower H d v) : v ≤ envelope H d :=
  fun x ↦ le_csSup (bdd H d x) ⟨v,hv,rfl⟩

variable (H d)
omit [CompactSpace X] [ConnectedSpace X] [Nonempty ι] in
lemma barrier (i : ι) : ∃ v, Lower H d v ∧ ∀ x ∈ (H.hole i).disk, v x = d i := by
  obtain ⟨b,hb⟩ := (finite_range d).bddBelow
  have hb (j) := hb (mem_range_self j)
  obtain ⟨r,hr,h⟩ := H.exists_room_exp
  let C := (d i-b)/r
  let f (z : ℂ) := max b (d i - C * Real.log (max 1 ‖z‖))
  have hf : Continuous f := continuous_const.max (continuous_const.sub
    (continuous_const.mul ((continuous_const.max continuous_norm).log (fun _ ↦ by positivity))))
  let p := (H.hole i).map
  let K := closedBall (0:ℂ) (Real.exp r)
  have hr' : 1 ≤ Real.exp r := Real.one_le_exp_iff.mpr hr.le
  have hconf : p.Confined f (fun _ ↦ b) K := by
    refine ⟨h.domain i,isCompact_closedBall ..,fun z hz ↦ max_eq_left ?_⟩
    have hz : Real.exp r ≤ ‖z‖ :=
      le_of_not_ge (fun he ↦ hz.2 (mem_closedBall_zero_iff.mpr he))
    have hl := Real.log_le_log (Real.exp_pos r) (hz.trans (le_max_right 1 ‖z‖))
    rw [Real.log_exp] at hl
    have he := mul_le_mul_of_nonneg_left hl (show 0 ≤ C from div_nonneg
      (sub_nonneg.mpr (hb i)) hr.le)
    rw [show C*r = _ from div_mul_cancel₀ _ hr.ne'] at he
    linarith
  let v := p.paste f (fun _ ↦ b)
  have hi : ∀ x ∈ (H.hole i).disk, v x = d i := by
    rintro _ ⟨z,hz,rfl⟩
    refine (p.paste_apply f _ ((H.hole i).domain hz)).trans ?_
    simp [f,max_eq_left (mem_closedBall_zero_iff.mp hz), hb]
  refine ⟨v,⟨hconf.continuous (fun _ _ ↦ hf.continuousAt) continuous_const,?_,?_⟩,hi⟩
  · intro x hx
    by_cases hx' : x ∈ p '' K
    · obtain ⟨z,hz,rfl⟩ := hx'
      have hz' : 1 < ‖z‖ := lt_of_not_ge fun he ↦ H.mem_free.mp hx i
        ⟨z,mem_closedBall_zero_iff.mpr he,rfl⟩
      have hf : SubAt f z := by
        refine subAt_const.max ?_
        refine ((harmAt_const (r:=d i)).fun_sub
          ((harmAt_log_norm (norm_pos_iff.mp (zero_lt_one.trans hz'))).mul C)).subAt.congr ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with y hy
        rw [max_eq_right (show 1 < ‖y‖ from hy).le]
      have hz0 := hconf.source hz
      rw [← p.left_inv hz0] at hf
      exact (hf.comp (p.symm.holAt (p.map_source hz0))).congr
        (p.paste_eventually _ _ (p.map_source hz0)).symm
    · exact subAt_const.congr (hconf.eventually hx').symm
  · intro j x hx
    by_cases hij : i=j
    · subst j; exact (hi x hx).le
    · refine (hconf.eq ?_).trans_le (hb j)
      rintro ⟨z,hz,rfl⟩
      exact h.ne_other hr' (mem_closedBall_zero_iff.mp hz) hij hx

lemma disk (i) (x) (hx : x ∈ (H.hole i).disk) :
    envelope H d x = d i ∧ ContinuousAt (envelope H d) x := by
  obtain ⟨v,hv,he⟩ := barrier H d i
  obtain ⟨w,hw,he'⟩ := barrier H (-d) i
  have he' : (-w) x = d i := by simp [he' x hx]
  have h : envelope H d ≤ -w := fun y ↦ envelope_le H d (fun _ hu ↦ hu.compare hw y)
  have heq := le_antisymm ((h x).trans_eq he') ((he x hx).ge.trans (hv.le x))
  refine ⟨heq,?_⟩
  rw [ContinuousAt,heq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hv.le h
  · rw [← he x hx]; exact hv.continuous.continuousAt
  · rw [← he']; exact hw.continuous.neg.continuousAt

variable {H d} (p : Chart X) {R : ℝ}
  (hp : closedBall 0 R ⊆ p.source)
  (hm : MapsTo p (closedBall 0 R) H.free)
include hp hm

omit [CompactSpace X] [ConnectedSpace X] [Nonempty ι] in
lemma Lower.lift (hv : Lower H d v) :
    ∃ w, Lower H d w ∧ v ≤ w ∧ HarmOn w (p '' ball 0 R) := by
  let f := v ∘ p
  let g z := (Poisson.extend 0 R f z).re
  have hf : SubOn f (closedBall 0 R) := hv.sub.comp (fun _ hz ↦ p.holAt (hp hz)) hm
  have hc := hf.continuousOn.mono sphere_subset_closedBall
  have he : EqOn g f (ball 0 R)ᶜ := by
    intro z hz
    unfold g Poisson.extend
    rw [_root_.ite_eq_right (show z ∉ ball 0 R from hz),Complex.ofReal_re]
  have hconf : p.Confined g v (closedBall 0 R) :=
    ⟨hp,isCompact_closedBall ..,fun _ hz ↦ he (fun hb ↦ hz.2 (ball_subset_closedBall hb))⟩
  let w := p.paste g v
  have hw : Continuous w := by
    refine hconf.continuous ?_ hv.continuous
    intro z hz
    by_cases h : z ∈ ball 0 R
    · exact (Poisson.harmonic hc z h).continuousAt
    · apply ContinuousWithinAt.continuousAt ((Poisson.continuousOn_real hc z hz).union
        ((hf z hz).continuousAt.continuousWithinAt.congr (fun _ hy ↦ he hy) (he h)))
      exact mem_of_superset univ_mem (fun y _ ↦ by
        by_cases hy : y ∈ ball 0 R
        · exact Or.inl (ball_subset_closedBall hy)
        · exact Or.inr hy)
  have hew : EqOn w v (p '' ball 0 R)ᶜ := by
    intro x hx
    by_cases hx' : x ∈ p '' closedBall 0 R
    · obtain ⟨z,hz,rfl⟩ := hx'
      exact (p.paste_apply g v (hp hz)).trans (he (fun hf ↦ hx ⟨_,hf,rfl⟩))
    · exact hconf.eq hx'
  have hle : v ≤ w := by
    intro x
    by_cases hx : x ∈ p '' ball 0 R
    · obtain ⟨z,hz,rfl⟩ := hx
      exact ((hf.mono ball_subset_closedBall).le_poisson hf.continuousOn hc
        (fun _ _ ↦ le_rfl) (ball_subset_closedBall hz)).trans_eq
          (p.paste_apply g v (hp (ball_subset_closedBall hz))).symm
    · exact (hew hx).ge
  have wh : HarmOn w (p '' ball 0 R) := by
    rintro _ ⟨z,hz,rfl⟩
    have h := Poisson.harmonic hc z hz
    have hz0 := hp (ball_subset_closedBall hz)
    rw [← p.left_inv hz0] at h
    exact (h.comp (p.symm.holAt (p.map_source hz0))).congr
      (p.paste_eventually _ _ (p.map_source hz0)).symm
  refine ⟨w,⟨hw,subOn_of_test H.open_free (fun x hx ↦ ?_),?_⟩,hle,wh⟩
  · by_cases hx' : x ∈ p '' ball 0 R
    · exact (wh x hx').subAt.testAt
    · exact (hv.sub x hx).touch (.of_forall fun _ ↦ hw.continuousAt)
        (hew hx').symm (.of_forall hle)
  · intro i x hx
    refine (hew ?_).trans_le (hv.bound i x hx)
    rintro ⟨z,hz,rfl⟩
    exact H.mem_free.mp (hm (ball_subset_closedBall hz)) i hx

variable (d)

lemma harm_center (hr : 0 < R) : HarmAt (envelope H d) (p 0) := by
  let s := p '' ball 0 (R/2)
  have hr' : ball (0:ℂ) (R/2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hs : IsOpen s := p.isOpen_image isOpen_ball
    (hr'.trans (ball_subset_closedBall.trans hp))
  have approx : ∀ ε : ℝ, 0 < ε → ∃ v, HarmOn v s ∧
      ∀ x ∈ s, dist (envelope H d x) (v x) ≤ ε := by
    intro ε hε
    have hex : ∃ v, Lower H d v ∧ envelope H d (p 0) - ε/4 < v (p 0) := by
      by_contra! hn
      linarith [envelope_le H d hn]
    obtain ⟨v₀,hv₀,hv₀'⟩ := hex
    obtain ⟨v,hv,hv',vh⟩ := hv₀.lift p hp hm
    refine ⟨v,vh.mono (image_mono hr'),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hv.le _)), sub_le_iff_le_add]
    refine envelope_le _ _ (fun w hw ↦ ?_)
    obtain ⟨u,hu,hu',uh⟩ := (hv.max hw).lift p hp hm
    have hf : HarmOn ((u-v) ∘ p) (ball 0 R) :=
      (uh.sub vh).comp (fun _ hz ↦ p.holAt (hp (ball_subset_closedBall hz))) (mapsTo_image ..)
    have h := hf.harnack
      ((hu.continuous.sub hv.continuous).comp_continuousOn (p.continuousOn.mono hp))
      (fun _ _ ↦ sub_nonneg.mpr (le_trans (le_max_left ..) (hu' _))) hz
    simp only [Function.comp_apply,Pi.sub_apply] at h
    refine (le_max_right _ _).trans ((hu' _).trans ?_)
    linarith [hu.le (p 0), hv' (p 0)]
  choose! v hv he using approx
  have ht : TendstoUniformlyOn v (envelope H d) (𝓝[>] 0) s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ x hx using (he δ hδ.1 x hx).trans_lt hδ.2
  have h0 : p 0 ∈ s := mem_image_of_mem _ (mem_ball_self (half_pos hr))
  constructor
  · exact subOn_of_limit (l:=𝓝[>] (0:ℝ)) hs
      (eventually_mem_nhdsWithin.mono fun δ hδ ↦ (hv δ hδ).subOn)
      ht.tendstoLocallyUniformlyOn _ h0
  · exact subOn_of_limit (l:=𝓝[>] (0:ℝ)) hs
      (eventually_mem_nhdsWithin.mono fun δ hδ ↦ (hv δ hδ).neg.subOn)
      ht.neg.tendstoLocallyUniformlyOn _ h0

end Perron

lemma exists_paint [CompactSpace X] [ConnectedSpace X] [Finite ι] [Nonempty ι] :
    ∃ u, H.IsPaint d u := by
  have hh : HarmOn (Perron.envelope H d) H.free := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := exists_chart_zero x
    obtain ⟨R,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem (p.source_mem_nhds hp) ((p.continuousAt hp) (H.open_free.mem_nhds hx)))
    exact Perron.harm_center d p (h.trans inter_subset_left) (fun _ hz ↦ (h hz).2) hr
  refine ⟨_,?_,hh,fun i x hx ↦ (Perron.disk H d i x hx).1⟩
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ H.free
  · exact (hh x hx).continuousAt
  · rw [H.mem_free] at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact (Perron.disk H d i x hi).2

end Config
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
