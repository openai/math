module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Impl.Collar
public import OAI.NumberTheory.BirchSwinnertonDyer.Project
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Disk

/-!
# Disk extension, comparison and Jensen
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W.Impl
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]
variable {R : Type} [TopologicalSpace R] [Surface R]

private lemma sub_limit {α : Type*} {l : Filter α} [NeBot l] {f : α → ℂ → ℝ} {g u}
    (hu : IsOpen u) (hf : ∀ᶠ i in l, SubOn (f i) u) (h : TendstoUniformlyOn f g l u) :
    SubOn g u := by
  exact subOn_of_limit hu hf h.tendstoLocallyUniformlyOn

private lemma sub_mean {f : ℂ → ℝ} (hf : SubOn f inner) (hc : ContinuousOn f disk) :
    f 0 ≤ Real.circleAverage f 0 1 := by
  exact hf.le_average hc zero_lt_one

lemma tendsto_dist {Y : Type*} [MetricSpace Y] {α β : Type*} {l : Filter α}
    {f : α → β → Y} {g s} (hf : TendstoUniformlyOn f g l s) (h : β → Y) :
    TendstoUniformlyOn (fun i z => dist (f i z) (h z)) (fun z => dist (g z) (h z)) l s := by
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf ε hε] with i hi z hz
  exact (abs_dist_sub_le ..).trans_lt (hi z hz)

lemma on_limit {α : Type*} {l : Filter α} [NeBot l] {f : α → R → X} {g u}
    (hu : IsOpen u) (hf : ∀ᶠ i in l, On (f i) u) (h : TendstoUniformlyOn f g l u) :
    On g u := by
  have hc := h.continuousOn (hf.mono (fun _ hi => hi.continuousOn)).frequently
  intro r hr
  filter_upwards [hu.mem_nhds hr] with r hr
  refine ⟨hc.continuousAt (hu.mem_nhds hr), ?_⟩
  rintro _ _ _ _ _ _ _ _ _ H x p q z hp rfl hq hz
  obtain ⟨v,hv,hvo,hzv⟩ := _root_.mem_nhds_iff.mp
    ((hp.continuousAt.eventually (hu.mem_nhds hr)).and (hp.eventually.and
      (hq.eventually.and (hq.continuousAt.eventually (H.open_free.mem_nhds hz)))))
  have h' : TendstoUniformlyOn (fun i => f i ∘ p) (g ∘ p) l v :=
    fun s hs => (h s hs).mono fun _ hi z hz => hi _ (hv hz).1
  refine sub_limit hvo ?_ (tendsto_dist h' _) z hzv
  filter_upwards [hf] with i hi z hz
  obtain ⟨hz,hp,hq,hz'⟩ := hv hz
  exact (hi _ hz).testAt.test H x p q z hp rfl hq hz'

lemma isDisk_limit {α : Type*} {l : Filter α} [NeBot l] {f : α → ℂ → X} {g}
    (hf : ∀ᶠ i in l, IsDisk (f i)) (h : TendstoUniformlyOn f g l disk) :
    IsDisk g :=
  ⟨h.continuousOn (hf.mono (fun _ hi => hi.1)).frequently,
    on_limit isOpen_ball (hf.mono fun _ hi => hi.2) (h.mono ball_subset_closedBall)⟩

lemma extend_spec {b : ℂ → X} (hb : ContinuousOn b edge) :
    IsDisk (extend b) ∧ EqOn (extend b) b edge := by
  obtain ⟨f,h,he⟩ := stencil_converges hb
  exact Classical.epsilon_spec (p:=fun g => IsDisk g ∧ EqOn g b edge)
    ⟨f, isDisk_limit (.of_forall fun _ => stencil_disk ..) h, he⟩

lemma extend_isDisk {b : ℂ → X} (hb : ContinuousOn b edge) :
    IsDisk (extend b) := (extend_spec hb).1

lemma extend_edge {b : ℂ → X} (hb : ContinuousOn b edge) :
    EqOn (extend b) b edge := (extend_spec hb).2

lemma stencil_tendsto {b : ℂ → X} (hb : ContinuousOn b edge) :
    TendstoUniformlyOn (fun n => (stencil n).apply b) (extend b) atTop disk :=
  stencil_tendsto_disk (extend_isDisk hb) hb (extend_edge hb)

lemma stencil_disk_self {f : ℂ → X} (hf : IsDisk f) :
    TendstoUniformlyOn (fun n => (stencil n).apply f) f atTop disk :=
  stencil_tendsto_disk hf (hf.continuousOn.mono sphere_subset_closedBall) (fun _ _ => rfl)

/-! Comparison -/

lemma zi : 0 ∈ inner := by simp [inner]
lemma zd : 0 ∈ disk := ball_subset_closedBall zi

lemma disk_dist {f g : ℂ → X} (hf : IsDisk f) (hg : IsDisk g) :
    SubOn (fun z => dist (f z) (g z)) inner := by
  refine sub_limit isOpen_ball (.of_forall fun i z hz => ?_)
    (tendsto_dist ((stencil_disk_self hf).mono ball_subset_closedBall) g)
  have hz' := ball_subset_closedBall hz
  refine (dist_solve _ (f ∘ (stencil i).pick) (hg.on z hz)
    ((stencil i).hol z hz') ((stencil i).clean hz')).congr (.of_forall fun _ => dist_comm ..)

lemma disk_dist_le {f g : ℂ → X} (hf : IsDisk f) (hg : IsDisk g) {d : ℝ}
    (hb : ∀ z ∈ edge, dist (f z) (g z) ≤ d) :
    ∀ z ∈ disk, dist (f z) (g z) ≤ d :=
  (disk_dist hf hg).disk_max
    (continuous_dist.comp_continuousOn (hf.continuousOn.prodMk hg.continuousOn)) hb

lemma center_dist {a b : ℂ → X} (ha : ContinuousOn a edge) (hb : ContinuousOn b edge) :
    dist (center a) (center b) ≤ Real.circleAverage (fun z => dist (a z) (b z)) 0 1 := by
  have fa := extend_isDisk ha
  have fb := extend_isDisk hb
  refine (sub_mean (disk_dist fa fb)
    (continuous_dist.comp_continuousOn (fa.continuousOn.prodMk fb.continuousOn))).trans_eq
      (Real.circleAverage_congr_sphere ?_)
  rw [abs_one]
  exact fun _ hz => congrArg₂ dist (extend_edge ha hz) (extend_edge hb hz)

lemma extend_nice {b : ℂ → X} {L} (hb : LipschitzOnWith L b edge) :
    ∀ z ∈ inner, NiceAt (extend b) z := by
  have h := extend_isDisk hb.continuousOn
  intro z hz
  have hl : LipschitzOnWith L (extend b) edge := by
    intro x hx y hy
    rw [extend_edge hb.continuousOn hx, extend_edge hb.continuousOn hy]
    exact hb hx hy
  refine move_nice hl ?_ hz
  intro a ha b hb d he
  simpa using disk_dist_le (h.move ha) (h.move hb) he 0 zd

lemma plot_disk {f : R → X} {p : ℂ → R}
    (hp : HolOn p disk) (hf : ∀ z ∈ disk, At f (p z)) :
    IsDisk (f ∘ p) := by
  have h : On (f ∘ p) disk := fun z hz => (hf z hz).comp (hp z hz)
  exact ⟨h.continuousOn, h.mono ball_subset_closedBall⟩

lemma sub_local {f : R → ℝ} {r} {u : Set R} (hu : u ∈ 𝓝 r)
    (h : ∀ p : ℂ → R, HolOn p disk → MapsTo p disk u → SubOn (f ∘ p) inner) :
    SubAt f r := by
  obtain ⟨p,hp,rfl,hm⟩ := exists_chart_ball r 1 hu
  have h := h p (p.hol.mono hp) (mapsTo_iff_image_subset.mpr hm)
  have hr := p.map_source (hp zd)
  exact ((h _ (by rw [p.left_inv (hp zd)]; exact zi)).comp (p.symm.holAt hr)).congr
    ((p.right_eventually hr).mono fun _ he => congrArg f he)

lemma at_dist {f g : R → X} {r} (hf : At f r) (hg : At g r) :
    SubAt (fun z => dist (f z) (g z)) r :=
  sub_local (hf.eventually.and hg.eventually) (fun _ hp hm =>
    disk_dist (plot_disk hp (fun _ hz => (hm hz).1)) (plot_disk hp (fun _ hz => (hm hz).2)))

lemma center_eq {f b : ℂ → X} (hf : IsDisk f) (he : EqOn f b edge) :
    center b = f 0 := by
  have hb := (hf.continuousOn.mono sphere_subset_closedBall).congr he.symm
  exact dist_le_zero.mp (disk_dist_le (extend_isDisk hb) hf
    (fun _ hz => dist_le_zero.mpr ((extend_edge hb hz).trans (he hz).symm)) _ zd)

lemma at_of_center {f : R → X} {r} {U : Set R} (hr : U ∈ 𝓝 r) (hc : ContinuousOn f U)
    (hm : ∀ p : ℂ → R, HolOn p disk → MapsTo p disk U → center (f ∘ p) = f (p 0)) :
    At f r := by
  obtain ⟨p,hp,rfl,hU⟩ := exists_chart_ball r 1 hr
  have hp' := p.hol.mono hp
  have hU' := mapsTo_iff_image_subset.mpr hU
  have b := (hc.comp hp'.continuousOn hU').mono sphere_subset_closedBall
  have he : EqOn (extend (f ∘ p)) (f ∘ p) inner := by
    intro z hz
    have h₁ := hm (p ∘ move z) (hp'.comp (move_hol hz) (move_disk hz)) (hU'.comp (move_disk hz))
    have h₂ : EqOn (extend (f ∘ p) ∘ move z) (f ∘ p ∘ move z) edge :=
      fun _ hw => extend_edge b (move_edge hz hw)
    simpa using ((center_eq ((extend_isDisk b).move hz) h₂).symm.trans h₁)
  have h := (extend_isDisk b).on.congr isOpen_ball he.symm
  have ht := p.map_source (hp zd)
  exact ((h _ (by rw [p.left_inv (hp zd)]; exact zi)).comp (p.symm.holAt ht)).congr
    ((p.right_eventually ht).mono fun _ he => congrArg f he)

/-! Jensen -/

lemma disk_j (H : Config S ι) {f : ι → ℂ → X} (hf : ∀ i, IsDisk (f i)) :
    SubOn (fun z => j H (fun i => f i z)) inner := by
  let := Fintype.ofFinite ι
  let F n z i := (stencil n).apply (f i) z
  have hF : TendstoUniformlyOn F (fun z i => f i z) atTop disk := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    filter_upwards [eventually_all.mpr (fun i =>
      Metric.tendstoUniformlyOn_iff.mp (stencil_disk_self (hf i)) _ hε)]
      with n hn z hz using (dist_pi_lt_iff hε).mpr (fun i => hn i z hz)
  refine sub_limit (l:=atTop) (f:=fun n z => j H (F n z)) isOpen_ball ?_ ?_
  · refine .of_forall (fun n z hz => ?_)
    have hz' := ball_subset_closedBall hz
    exact (WSpace.jensen H (stencil n).H (fun i => f i ∘ (stencil n).pick) _
      ((stencil n).clean hz')).comp ((stencil n).hol z hz')
  · have hc := (isCompact_closedBall ..).image_of_continuousOn
      (continuousOn_pi.mpr (fun i => (hf i).continuousOn))
    exact fun s hs => (hF _ (hc.uniformContinuousAt_of_continuousAt (j H)
      (fun _ _ => (j_continuous H).continuousAt) hs)).mono (fun _ h z hz =>
      h z (ball_subset_closedBall hz) (mem_image_of_mem _ (ball_subset_closedBall hz)))

lemma at_j (H : Config S ι) {f : ι → R → X} {r} (h : ∀ i, At (f i) r) :
    SubAt (fun z => j H (fun i => f i z)) r :=
  sub_local (eventually_all.mpr (fun i => (h i).eventually)) (fun _ hp hm =>
    disk_j H (fun i => plot_disk hp (fun _ hz => hm hz i)))

lemma j_center_le (H : Config S ι) (b : ℂ → ι → X)
    (hb : ContinuousOn b edge) :
    j H (fun i => center (fun z => b z i)) ≤
      Real.circleAverage (fun z => j H (b z)) 0 1 := by
  have h i := extend_isDisk (continuousOn_pi.mp hb i)
  refine (sub_mean (disk_j H h) ((j_continuous H).comp_continuousOn
    (continuousOn_pi.mpr (fun i => (h i).continuousOn)))).trans_eq
      (Real.circleAverage_congr_sphere ?_)
  rw [abs_one]
  exact fun _ hz => congrArg (j H) (funext fun i => extend_edge (continuousOn_pi.mp hb i) hz)

/-! Harmonic chords and convexity -/

lemma isDisk_const (x : X) : IsDisk (fun _ => x) :=
  ⟨continuousOn_const, fun _ _ => at_const _ _⟩

lemma center_bound {f : ℂ → X} (hc : ContinuousOn f edge) {φ : ℂ → ℝ}
    (h : HarmOn φ disk) (x : X) (he : ∀ z ∈ edge, dist x (f z) ≤ φ z) :
    dist x (center f) ≤ φ 0 := by
  have hf := extend_isDisk hc
  refine (disk_dist (isDisk_const x) hf).disk_compare
    ((continuous_const.dist continuous_id).comp_continuousOn hf.continuousOn)
    (h.mono ball_subset_closedBall) h.continuousOn ?_ 0 zd
  intro z hz
  rw [extend_edge hc hz]
  exact he z hz

lemma at_mix {x y : X} {φ : R → ℝ} {r} (h : HarmAt φ r)
    (hφ : ∀ᶠ z in 𝓝 r, φ z ∈ Icc (0:ℝ) 1) :
    At (fun z => mix (φ z) x y) r := by
  let u := {z | HarmAt φ z ∧ φ z ∈ Icc (0:ℝ) 1}
  have hu : HarmOn φ u := fun _ h => h.1
  have hc : ContinuousOn (fun z => mix (φ z) x y) u :=
    (continuous_id.catMix continuous_const continuous_const).comp_continuousOn hu.continuousOn
  refine at_of_center (h.eventually.and hφ) hc ?_
  intro p hp hm
  have hi := hu.comp hp hm
  have he := (hc.comp hp.continuousOn hm).mono sphere_subset_closedBall
  refine IsMix.eq_mix ⟨?_,?_⟩ (hm zd).2
  · rw [mul_comm]
    refine center_bound he (hi.mul _) x ?_
    intro z hz
    rw [Function.comp_apply, dist_mix_left (hm (sphere_subset_closedBall hz)).2, mul_comm]
    exact le_rfl
  · rw [dist_comm, mul_comm]
    refine center_bound he (((harmOn_const (r:=1)).sub hi).mul _) y ?_
    intro z hz
    rw [dist_comm, Function.comp_apply, dist_mix_right (hm (sphere_subset_closedBall hz)).2, mul_comm]
    exact le_rfl

lemma affine_bound {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ z : ℂ, z.re ∈ Ioo (0:ℝ) 1 → SubAt (f ∘ Complex.re) z)
    {t} (ht : t ∈ Icc (0:ℝ) 1) :
    f t ≤ (1-t) * f 0 + t * f 1 := by
  let g s := f s - (f 0 + (f 1 - f 0)*s)
  have hg : Continuous g := by unfold g; fun_prop
  suffices g t ≤ 0 by unfold g at this; linarith
  refine compact_max isCompact_Icc isCompact_Icc.ne_univ hg.continuousOn ?_ t ht
  intro s hs he
  have hs' : s ∈ Ioo (0:ℝ) 1 := by
    rcases hs.1.eq_or_lt with e|hl
    · simp [g, ← e] at he
    rcases hs.2.eq_or_lt with e|hr
    · unfold g at he
      rw [e] at he
      linarith
    exact ⟨hl,hr⟩
  refine ⟨Icc_mem_nhds hs'.1 hs'.2, fun hm => ?_⟩
  have hh : SubAt (g ∘ Complex.re) (s:ℂ) :=
    (h _ hs').fun_sub (harmAt_const.fun_add (holAt_id.re.mul _))
  exact Complex.continuous_ofReal.continuousAt.eventually
    (hh.eq_of_max ((Complex.continuous_re.tendsto (s:ℂ)).eventually hm))

lemma j_mix (H : Config S ι) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x y : ι → X) :
    j H (fun i => mix t (x i) (y i)) ≤ (1-t) * j H x + t * j H y := by
  let f s := j H (fun i => mix s (x i) (y i))
  have hc : Continuous f := (j_continuous H).comp (by fun_prop)
  have h z (hz : Complex.re z ∈ Ioo (0:ℝ) 1) : SubAt (f ∘ Complex.re) z :=
    at_j H (fun i => at_mix holAt_id.re
      ((Complex.continuous_re.tendsto z).eventually (Icc_mem_nhds hz.1 hz.2)))
  simpa only [f, mix_zero, mix_one] using affine_bound hc h ht

/-! Stable sets -/

lemma sub_of_mean {u : Set R} (hu : IsOpen u) {f : R → ℝ} (hc : ContinuousOn f u)
    (hm : ∀ p : ℂ → R, HolOn p disk → MapsTo p disk u →
      f (p 0) ≤ Real.circleAverage (f ∘ p) 0 1) :
    SubOn f u := by
  intro r hr
  filter_upwards [hu.mem_nhds hr] with r hr
  refine ⟨hc.continuousAt (hu.mem_nhds hr), ?_⟩
  rintro p z hp rfl
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (hp.eventually.and (hp.continuousAt.eventually (hu.mem_nhds hr)))
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hd w (hw : w ∈ disk) : dist (t * w + z) z < δ := by
    rw [dist_eq_norm_sub, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_right ht.1.le (mem_closedBall_zero_iff.mp hw)).trans_lt ht.2
  rw [Real.circleAverage_eq_circleAverage_zero_one]
  simpa [Function.comp_def] using hm (fun w => p (t * w + z))
    (fun w hw => (h (hd w hw)).1.comp (f:=fun w => t * w + z)
      ((holAt_const.fun_mul holAt_id).fun_add holAt_const))
    (fun w hw => (h (hd w hw)).2)

lemma sub_project {s : Set X} (hs : Stable s) (hne : s.Nonempty)
    {u : Set R} (hu : IsOpen u) {f : R → X} (hf : On f u) :
    SubOn (fun z => dist (f z) (project s (f z))) u := by
  have h : Region s := ⟨hs.closed, hs.mix, hne⟩
  have hc := h.project_lipschitz.continuous
  refine sub_of_mean hu ((continuous_id.dist hc).comp_continuousOn hf.continuousOn) ?_
  intro p hp hm
  have hD := plot_disk hp (fun _ hz => hf _ (hm hz))
  have hb := hD.continuousOn.mono sphere_subset_closedBall
  have hb' := hc.comp_continuousOn hb
  have hle := center_dist hb hb'
  rw [center_eq hD (fun _ _ => rfl)] at hle
  exact ((h.nearest_project _).dist_le (hs.center_mem hb' (fun _ _ => h.project_mem _))).trans hle

lemma solve_mem {s : Set X} (hs : Stable s)
    (H : Config S ι) {x : ι → X} (hx : ∀ i, x i ∈ s) (z : S) :
    solve H x z ∈ s := by
  have h : Region s := ⟨hs.closed, hs.mix, ⟨_, hx (Classical.ofNonempty)⟩⟩
  have he : solve H x z = project s (solve H x z) := by
    refine dist_le_zero.mp (free_max H
      ((solve_continuous H x).dist (h.project_lipschitz.continuous.comp (solve_continuous H x)))
      (sub_project hs h.nonempty H.open_free (on_solve H x)) ?_ z)
    intro i z hz
    rw [Function.comp_apply, solve_disk _ _ _ hz, project_eq_self (hx i), dist_self]
  rw [he]
  exact h.project_mem _

end W.Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
