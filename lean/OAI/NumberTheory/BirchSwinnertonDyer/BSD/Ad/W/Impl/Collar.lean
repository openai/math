module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Ring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.HarmonicBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Disk

/-!
# Solutions and barriers

First maximum principle comparisons.
Stencil solutions approach the prescribed data uniformly at the edge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W.Impl

section
variable {S : Type} [MetricSpace S] [Surface S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]

omit [CompactSpace S] [ConnectedSpace S] [Finite ι] [Nonempty ι] in
lemma free_or_hole (H : Config S ι) (z : S) :
    z ∈ H.free ∨ ∃ i, z ∈ (H.hole i).disk :=
  or_iff_not_imp_right.mpr fun h => H.mem_free.mpr (fun i hi => h ⟨i,hi⟩)

lemma free_max (H : Config S ι) {f : S → ℝ} (hc : Continuous f) (hf : SubOn f H.free)
    {d} (he : ∀ i, ∀ z ∈ (H.hole i).disk, f z ≤ d) (z : S) : f z ≤ d := by
  rcases free_or_hole H z with hz|⟨i,hi⟩
  · refine SubOn.le_of_frontier (by rwa [H.interior_outside]) hc.continuousOn
      H.compact_outside H.outside_ne_univ ?_ z (H.free_subset hz)
    rw [H.frontier_outside]
    exact fun y hy => (mem_iUnion.mp hy).elim (fun i hi => he i y ((H.hole i).edge_subset hi))
  · exact he i z hi

end
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]
variable {R : Type} [TopologicalSpace R] [Surface R]

lemma solve_continuous (H : Config S ι) (x : ι → X) :
    Continuous (solve H x) := (solve_lip H x).choose_spec.continuous

lemma on_solve (H : Config S ι) (x : ι → X) :
    On (solve H x) H.free := by
  intro z hz
  filter_upwards [H.open_free.mem_nhds hz] with w hw
  refine ⟨(solve_continuous H x).continuousAt, ?_⟩
  rintro _ _ _ _ _ _ _ _ _ G y p q z hp rfl hq hq'
  exact WSpace.comparison H G x y p q z hp hw hq hq'

lemma at_const (x : X) (r : R) :
    At (fun _ => x) r := by
  let s := stencil 0
  have h := on_solve s.H (fun _ => x) (s.map 0) (s.clean (by simp [disk]))
  rw [solve_const] at h
  exact h.comp (p:=fun _ => s.map 0) (holAt_const (x:=r))

lemma dist_solve {f : R → X} (H : Config S ι) (x : ι → X)
    {p : R → S} {r} (hf : At f r) (hp : HolAt p r) (hz : p r ∈ H.free) :
    SubAt (fun z => dist (f z) (solve H x (p z))) r := by
  filter_upwards [hf, hp.eventually, hp.continuousAt.eventually (H.open_free.mem_nhds hz)]
    with r hf hp hz
  refine ⟨hf.continuousAt.dist ((solve_continuous ..).continuousAt.comp hp.continuousAt), ?_⟩
  rintro q z hq rfl
  exact (hf.test H x q _ z hq rfl (hp.comp hq) hz).testAt.test holAt_id rfl

lemma solve_close (H : Config S ι) {x y : ι → X} {d : ℝ} (h : ∀ i, dist (x i) (y i) ≤ d)
    (z : S) :
    dist (solve H x z) (solve H y z) ≤ d := by
  refine free_max H ((solve_continuous H x).dist (solve_continuous H y))
    (fun z hz => dist_solve H y (on_solve H x z hz) holAt_id hz) ?_ z
  intro i z hz
  rw [solve_disk _ _ _ hz, solve_disk _ _ _ hz]
  exact h i

lemma eq_solve (H : Config S ι) (x : ι → X) {f : S → X} (hc : Continuous f)
    (hf : On f H.free) (he : ∀ i, ∀ z ∈ (H.hole i).disk, f z = x i) :
    f = solve H x := by
  funext z
  refine dist_le_zero.mp (free_max H (hc.dist (solve_continuous H x))
    (fun z hz => dist_solve H x (hf z hz) holAt_id hz) ?_ z)
  intro i z hz
  rw [solve_disk _ _ _ hz, he i z hz, dist_self]

lemma j_solve_le {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
  {κ : Type} [Finite κ] [Nonempty κ]
    (H : Config S ι) (G : Config T κ) (x : κ → ι → X)
    {d : ℝ} (h : ∀ a, j H (x a) ≤ d) (z : T) :
    j H (fun i => solve G (fun a => x a i) z) ≤ d := by
  refine free_max G ((j_continuous H).comp (continuous_pi
    (fun i => solve_continuous G (fun a => x a i)))) (fun z hz => WSpace.jensen H G _ z hz) ?_ z
  intro a z hz
  simpa only [Function.comp_apply, solve_disk _ _ _ hz] using h a

lemma j_nonneg (H : Config S ι) (x : ι → X) : 0 ≤ j H x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let e : Unit ↪ ι := ⟨fun _ => i, Function.injective_of_subsingleton _⟩
  exact (j_const (H.reindex e) (x i)).ge.trans (j_reindex_le H e x)

/-! Annular barrier -/

private lemma log_harm {z c : ℂ} (h : z ≠ c) :
    HarmAt (fun w => Real.log (dist w c)) z := by
  simp only [dist_eq_norm_sub]
  exact (holAt_id.fun_sub holAt_const).log_norm (sub_ne_zero.mpr h)

/-- Log barrier on an annulus with subharmonicity imposed only above threshold.
For use on domains with further holes. -/
lemma annulus_barrier {c : ℂ} {r t ε K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    {f : ℂ → ℝ}
    (hc : ContinuousOn f (closedBall c t \ ball c r))
    (hf : ∀ z, r < dist z c → dist z c < t → ε < f z → SubAt f z)
    (hi : ∀ z ∈ sphere c r, f z ≤ ε)
    (ho : ∀ z ∈ sphere c t, f z ≤ ε + K * (Real.log t - Real.log r))
    {z} (hz : r ≤ dist z c) (hz' : dist z c ≤ t) :
    f z ≤ ε + K * (Real.log (dist z c) - Real.log r) := by
  let s := closedBall c t \ ball c r
  have hs : IsCompact s := (isCompact_closedBall ..).diff isOpen_ball
  let g (w) := ε + K * (Real.log (dist w c) - Real.log r)
  have hg : HarmOn g s := by
    intro w hw
    exact harmAt_const.fun_add (((log_harm (dist_pos.mp (hr.trans_le (not_lt.mp hw.2)))).fun_sub
      harmAt_const).mul K)
  refine sub_nonpos.mp (compact_max hs hs.ne_univ (hc.sub hg.continuousOn)
    (M:=0) ?_ z ⟨hz', not_lt.mpr hz⟩)
  intro w hw h
  have hw₁ : r ≤ dist w c := not_lt.mp hw.2
  have hw₂ : dist w c ≤ t := hw.1
  have h : g w < f w := sub_pos.mp h
  have hε : ε < f w :=
    lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hK
      (sub_nonneg.mpr (Real.log_le_log hr hw₁)))) h
  have hw₁' := hw₁.lt_of_ne (fun he => hε.not_ge (hi w he.symm))
  have hw₂' := hw₂.lt_of_ne (by rintro rfl; exact h.not_ge (ho w rfl))
  exact ⟨((continuousAt_id.dist (continuousAt_const (y:=c))).eventually
    (Icc_mem_nhds hw₁' hw₂')).mono (fun _ hw => ⟨hw.2, not_lt.mpr hw.1⟩),
    ((hf w hw₁' hw₂' hε).sub (hg _ hw)).eq_of_max⟩

lemma disk_barrier {c : ℂ} {r t u ε K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hru : r ≤ u) (hut : u ≤ t)
    {f : ℂ → ℝ}
    (hc : ContinuousOn f (closedBall c t))
    (hf : ∀ z, dist z c < t → ε < f z → SubAt f z)
    (hi : ∀ z ∈ closedBall c r, f z ≤ ε)
    (ho : ∀ z ∈ sphere c t, f z ≤ ε + K * (Real.log t - Real.log r))
    {z} (hz : dist z c ≤ u) :
    f z ≤ ε + K * (Real.log u - Real.log r) := by
  rcases le_total (dist z c) r with h|h
  · exact (hi z h).trans (le_add_of_nonneg_right (mul_nonneg hK
      (sub_nonneg.mpr (Real.log_le_log hr hru))))
  · refine (annulus_barrier hr hK (hc.mono sdiff_subset) (fun z _ => hf z)
      (fun z hz => hi z (sphere_subset_closedBall hz)) ho h (hz.trans hut)).trans ?_
    gcongr
    exact hr.trans_le h

private lemma collar_bound {η ε K t : ℝ} {s : Stencil}
    (hs : Collar η s) (hη : 0 < η) (hη' : 9*η ≤ t) (ht : t ≤ 1) (hK : 0 ≤ K)
    {b : ℂ → X} {x} (hx : x ∈ edge)
    (hi : ∀ z ∈ edge, dist x z ≤ 2*t → dist (b x) (b z) ≤ ε)
    (ho : ∀ z ∈ edge, dist (b x) (b z) ≤ ε + K * (Real.log t - Real.log η)) :
    dist (b x) (s.apply b x) ≤ ε + K * Real.log 6 := by
  obtain ⟨c,hc,hcov⟩ := hs.cover x hx
  have hball : closedBall c t ⊆ closedBall 0 4 := by
    refine closedBall_subset_closedBall' ?_
    rw [mem_sphere] at hx
    linarith [dist_triangle c x 0, dist_comm x c]
  have hh := hs.hol.mono hball
  let y := b ∘ s.pick
  let f z := dist (b x) (s.apply b z)
  have hcont : ContinuousOn f (closedBall c t) :=
    (continuous_const.dist (solve_continuous s.H y)).comp_continuousOn hh.continuousOn
  have small z (hz : z ∈ closedBall c t) (h : s.map z ∉ s.H.free) : f z ≤ ε := by
    obtain ⟨i, hi'⟩ := (free_or_hole s.H _).resolve_left h
    change dist (b x) (solve _ _ _) ≤ ε
    rw [solve_disk _ _ _ hi']
    refine hi _ (s.picks i) ?_
    have hn := hs.near i (mem_closedBall_zero_iff.mp (hball hz)) hi'
    exact (dist_triangle4 x c z _).trans (by rw [dist_comm c z]; linarith [mem_closedBall.mp hz])
  rw [← show Real.log (6*η) - Real.log η = Real.log 6 by
    rw [Real.log_mul (by norm_num) hη.ne', add_sub_cancel_right]]
  refine disk_barrier hη hK (by linarith) (by linarith) hcont ?_ ?_ ?_ hc
  · intro z hz he
    exact dist_solve _ y (at_const (b x) z) (hh z hz.le)
      (by_contra fun h => he.not_ge (small z hz.le h))
  · intro z hz
    exact small z (closedBall_subset_closedBall (by linarith) hz) (hcov hz)
  · intro z _
    have h := solve_close (x:=fun _ => b x) (y:=y) s.H (fun i => ho _ (s.picks i)) (s.map z)
    rwa [solve_const] at h

lemma stencil_edge {b : ℂ → X} (hb : ContinuousOn b edge) :
    TendstoUniformlyOn (fun n => (stencil n).apply b) b atTop edge := by
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  have hc : IsCompact edge := isCompact_sphere ..
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp (hc.image_of_continuousOn hb).isBounded
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hb) _ (half_pos hε)
  let t := min (δ/3) 1
  have ht : 0 < t := lt_min (by positivity) zero_lt_one
  have ht' : 2*t < δ := by linarith [show t ≤ δ/3 from min_le_left ..]
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  obtain ⟨K,hK,hK'⟩ := exists_between (div_pos (half_pos hε) h6)
  have hl := Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨spacing_tendsto, .of_forall spacing_pos⟩)
  filter_upwards [spacing_tendsto.eventually (ge_mem_nhds (show 0 < t/9 by positivity)),
    hl.eventually (eventually_le_atBot (Real.log t - D/K))] with n hn hl x hx
  have hη' : 9*spacing n ≤ t := by linarith
  have hl' : D ≤ K * (Real.log t - Real.log (spacing n)) :=
    (div_le_iff₀' hK).mp (by rw [le_sub_comm]; exact hl)
  exact (collar_bound (stencil_collar n) (spacing_pos n) hη' (min_le_right ..) hK.le hx
    (fun _ hz hd => (h _ hx _ hz (hd.trans_lt ht')).le)
    (fun _ hz => (hD (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)).trans (by linarith))).trans_lt
      (by linarith [(lt_div_iff₀ h6).mp hK'])

lemma stencil_disk (s : Stencil) (b : ℂ → X) :
    IsDisk (s.apply b) := by
  have h : On (s.apply b) disk := (on_solve s.H _).comp s.hol s.clean
  exact ⟨h.continuousOn, h.mono ball_subset_closedBall⟩

lemma stencil_compare {f : ℂ → X} (hf : IsDisk f) (s : Stencil) {b : ℂ → X} {d}
    (he : ∀ z ∈ edge, dist (f z) (s.apply b z) ≤ d) :
    ∀ z ∈ disk, dist (f z) (s.apply b z) ≤ d := by
  refine SubOn.disk_max (f:=fun z => dist (f z) (s.apply b z)) ?_
    (continuous_dist.comp_continuousOn (hf.continuousOn.prodMk (stencil_disk s b).continuousOn)) he
  intro z hz
  have hz' := ball_subset_closedBall hz
  exact dist_solve _ _ (hf.on z hz) (s.hol z hz') (s.clean hz')

lemma stencil_tendsto_disk {f b : ℂ → X} (hf : IsDisk f) (hb : ContinuousOn b edge)
    (he : EqOn f b edge) :
    TendstoUniformlyOn (fun n => (stencil n).apply b) f atTop disk := by
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (stencil_edge hb) _ (half_pos hε)]
    with n hn z hz
  exact (stencil_compare hf _ (fun z hz => by rw [he hz]; exact (hn z hz).le) z hz).trans_lt
    (half_lt_self hε)

lemma stencil_converges {b : ℂ → X} (hb : ContinuousOn b edge) :
    ∃ f, TendstoUniformlyOn (fun n => (stencil n).apply b) f atTop disk ∧ EqOn f b edge := by
  have hc : UniformCauchySeqOn (fun n => (stencil n).apply b) atTop disk := by
    refine Metric.uniformCauchySeqOn_iff.mpr (fun ε hε => ?_)
    obtain ⟨n,hn⟩ := Metric.uniformCauchySeqOn_iff.mp
      (stencil_edge hb).uniformCauchySeqOn _ (half_pos hε)
    exact ⟨n, fun _ hi _ hj z hz =>
      (stencil_compare (stencil_disk ..) _ (fun _ hw => (hn _ hi _ hj _ hw).le) z hz).trans_lt
        (half_lt_self hε)⟩
  have : Nonempty X := ⟨b 0⟩
  have h := hc.tendstoUniformlyOn_of_tendsto
    (f:=fun z => atTop.limUnder fun i => (stencil i).apply b z)
    (fun _ hz => (hc.cauchySeq hz).tendsto_limUnder)
  exact ⟨_, h, fun _ hz => tendsto_nhds_unique (h.tendsto_at (sphere_subset_closedBall hz))
    ((stencil_edge hb).tendsto_at hz)⟩

end W.Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
