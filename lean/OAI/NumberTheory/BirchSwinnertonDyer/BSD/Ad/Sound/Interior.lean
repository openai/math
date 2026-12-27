module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Protocol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Positive.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Surface

/-!
# Positive families on compact sets, interior plot tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Set Metric
variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {X : Type} [MetricSpace X] [Surface X]

/-- Test disks used to specify positivity. -/
def plot (K : Set X) (d : ℂ → K) : Prop :=
  HolOn (fun z => (d z : X)) W.disk ∧ MapsTo (fun z => (d z : X)) W.disk (interior K)

variable {K : Set X}

lemma diskUpper_propagate {v : K → ℝ} (hv : DiskUpper (plot K) v)
    {d : ℂ → K} (hd : plot K d) {f : ℂ → ℝ} (hf : HarmOn f W.disk)
    (hle : ∀ z ∈ W.edge, v (d z) ≤ f z)
    (he : f 0 ≤ v (d 0)) : f 1 ≤ v (d 1) := by
  by_contra! hlt
  have h1 : (1:ℂ) ∈ W.edge := by simp [W.edge]
  have hc := hf.continuousOn.mono sphere_subset_closedBall
  have hcw := (hf 1 (sphere_subset_closedBall h1)).continuousAt
  have hcd : ContinuousAt d 1 := tendsto_subtype_rng.mpr
    (hd.1 1 (sphere_subset_closedBall h1)).continuousAt
  have hu := (UpperSemicontinuousAt.comp (hv.1 _) hcd).add hcw.neg.upperSemicontinuousAt
  have heu : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ z ∈ ball (1 : ℂ) r, v (d z) + r ≤ f z := by
    obtain ⟨a, ha, ha'⟩ := exists_between (show v (d 1) + -f 1 < 0 by linarith)
    obtain ⟨b,hb,h⟩ := Metric.eventually_nhds_iff.mp (hu _ ha)
    let r := min b (min (1/2) (-a))
    refine ⟨r, lt_min hb (lt_min (by norm_num) (by linarith)), ?_, ?_⟩
    · have : r ≤ 1/2 := (min_le_right ..).trans (min_le_left ..)
      linarith
    intro z hz
    have hw : v (d z) + -f z < a := h ((mem_ball.mp hz).trans_le (min_le_left ..))
    have : r ≤ -a := (min_le_right ..).trans (min_le_right ..)
    linarith
  obtain ⟨r,hr,hr',hrv⟩ := heu
  let g z := f z - max (r - dist z 1) 0
  have gc : ContinuousOn g W.edge := hc.sub (by fun_prop)
  have g0 : g 0 = f 0 := by simp [g, hr'.le]
  have ge : ∀ z ∈ W.edge, v (d z) ≤ g z := by
    intro z hz
    dsimp [g]
    rcases lt_or_ge (dist z 1) r with h|h
    · rw [max_eq_left (by linarith)]
      linarith [hrv z h, dist_nonneg (x:=z) (y:=1)]
    · rw [max_eq_right (by linarith), sub_zero]
      exact hle z hz
  have hlt : Real.circleAverage g 0 1 < Real.circleAverage f 0 1 := by
    apply circleAverage_lt <;> rw [abs_one]
    · exact gc
    · exact hc
    · exact fun _ _ => sub_le_self _ (le_max_right ..)
    · exact ⟨1,h1, by simp [g,hr]⟩
  rw [(hf.mono ball_subset_closedBall).average hf.continuousOn one_pos, ← g0] at hlt
  refine hlt.not_ge (le_average_of_compare gc one_pos ?_)
  intro u ua h
  obtain ⟨z,hz,hu⟩ := hv.2 d hd u (fun z hz =>
    (ua _ (mem_closedBall_zero_iff.mpr hz)).differentiableAt)
  have hz' : z ∈ W.edge := by simpa [W.edge]
  linarith [ge z hz', h z hz']

/-- Holder of compactness/properness. -/
structure Venue (K : Set X) : Prop where
  compact : IsCompact K
  proper : K ≠ univ

lemma venue_disk : Venue W.disk :=
  ⟨isCompact_closedBall .., fun h =>
    (show ¬ (2:ℂ) ∈ W.disk by norm_num [W.disk]) (h.symm ▸ mem_univ _)⟩

lemma venue_outside {ι : Type} [Nonempty ι] [CompactSpace X] (H : Config X ι) :
    Venue H.outside :=
  ⟨H.compact_outside,H.outside_ne_univ⟩

lemma Venue.diskUpper [PreconnectedSpace X] (Kc : Venue K)
    {v : K → ℝ} (hv : DiskUpper (plot K) v)
    {h : X → ℝ} (hc : ContinuousOn h K) (hh : HarmOn h (interior K))
    (x : K) : ∃ y : K, (y:X) ∈ frontier K ∧ v x - h x ≤ v y - h y := by
  classical
  have := isCompact_iff_compactSpace.mp Kc.compact
  let F := fun x : K => v x - h x
  have Fu : UpperSemicontinuous F := by
    simp only [F, sub_eq_add_neg]
    exact hv.1.add hc.domRestrict.neg.upperSemicontinuous
  obtain ⟨a,-,ha⟩ := (Fu.upperSemicontinuousOn univ).exists_isMaxOn
    ⟨x, mem_univ _⟩ isCompact_univ
  let S := Subtype.val '' (F ⁻¹' Ici (F a))
  have hs : S ⊆ K := by rintro _ ⟨z,-,rfl⟩; exact z.property
  have hc : IsClosed S :=
    ((Fu.isClosed_preimage _).isCompact.image continuous_subtype_val).isClosed
  by_contra! hlo
  suffices IsOpen S by
    have hall := IsClopen.eq_univ (show IsClopen S from ⟨hc,this⟩) ⟨_,a,le_refl (F a),rfl⟩
    exact Kc.proper (eq_univ_of_univ_subset (hall ▸ hs))

  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz : F a ≤ F z,rfl⟩
  have hi : (z:X) ∈ interior K := by
    by_contra hn
    exact (hlo z ⟨subset_closure z.property,hn⟩).not_ge ((ha (mem_univ x)).trans hz)
  obtain ⟨p,hp,he,hout⟩ := exists_chart_ball z.val 1 (isOpen_interior.mem_nhds hi)
  rw [← he, ← p.map_nhds_eq (hp (by simp))]
  refine mem_map.mpr (mem_of_superset (ball_mem_nhds _ one_pos) ?_)
  intro u hu
  let d (w : ℂ) : K := if h : p (u*w) ∈ K then ⟨_,h⟩ else z
  have hw (w) (hw : w ∈ W.disk) : u*w ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hw)).trans_lt
      (mem_ball_zero_iff.mp hu)
  have hd {w} (h : u*w ∈ ball (0:ℂ) 1) : (d w : X) = p (u*w) := by
    have := interior_subset (hout ⟨_,ball_subset_closedBall h,rfl⟩)
    simp [d,this]
  have hpd : plot K d := by
    constructor
    · intro w hw'
      have hol : HolAt (fun w => u*w) w := holAt_complex.mpr (by fun_prop)
      apply ((p.holAt (hp (ball_subset_closedBall (hw w hw')))).comp hol).congr
      filter_upwards [hol.continuousAt (isOpen_ball.mem_nhds (hw w hw'))] with w hw
      exact (hd hw).symm

    · intro w hw'
      have := hw w hw'
      simpa [hd this] using hout ⟨_,ball_subset_closedBall this,rfl⟩
  let f (w : ℂ) := F a + h (d w)
  have hf : HarmOn f W.disk := harmOn_const.add (hh.comp hpd.1 hpd.2)
  refine ⟨d 1, ?_, by simpa using hd (hw 1 (by simp [W.disk]))⟩
  change F a ≤ v (d 1) - h (d 1)
  apply le_sub_iff_add_le.mpr
  refine diskUpper_propagate hv hpd hf ?_ ?_
  · exact fun _ _ => sub_le_iff_le_add.mp (ha (mem_univ _))
  · have hd0 : d 0 = z := Subtype.ext (by rw [hd (by simp), mul_zero, he])
    simpa [f,hd0] using le_sub_iff_add_le.mp hz

/-- Standard part. -/
def st (e : Env) (x : ℕ → K) : X :=
  haveI : Nonempty X := ⟨(x 0).val⟩
  limUnder (e.u : Filter ℕ) (fun i => (x i : X))

omit [Surface X] in
@[simp] lemma st_const (e : Env) (x : K) : st e (fun _ => x) = x.val := by
  have : Nonempty X := ⟨x.val⟩
  unfold st
  exact tendsto_const_nhds.limUnder_eq

namespace Venue

section
omit [Surface X]
lemma st_pair (Kc : Venue K) (e : Env) (x : ℕ → K) :
    st e x ∈ K ∧ Tendsto (fun i => (x i : X)) (e.u : Filter ℕ) (𝓝 (st e x)) := by
  obtain ⟨a,ha,hh⟩ := Kc.compact.ultrafilter_le_nhds
    (Ultrafilter.map (fun i => (x i : X)) e.u)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun i => (x i).property)))
  change Tendsto _ _ _ at hh
  have : Nonempty X := ⟨a⟩
  rw [st,hh.limUnder_eq]
  exact ⟨ha,hh⟩

lemma st_mem (Kc : Venue K) (e : Env) (x : ℕ → K) : st e x ∈ K :=
  (Kc.st_pair e x).1

lemma tendsto (Kc : Venue K) (e : Env) (x : ℕ → K) :
    Tendsto (fun i => (x i : X)) (e.u : Filter ℕ) (𝓝 (st e x)) :=
  (Kc.st_pair e x).2

lemma tendsto_nhdsWithin (Kc : Venue K) (e : Env) (x : ℕ → K) :
    Tendsto (fun i => (x i : X)) (e.u : Filter ℕ) (𝓝[K] (st e x)) :=
  tendsto_nhdsWithin_iff.mpr ⟨Kc.tendsto ..,Eventually.of_forall fun i => (x i).property⟩
lemma tendsto_comp (Kc : Venue K) (e : Env) (x : ℕ → K)
    {Y : Type} [TopologicalSpace Y] {h : X → Y} (hc : ContinuousOn h K) :
    Tendsto (fun i => h (x i)) (e.u : Filter ℕ) (𝓝 (h (st e x))) :=
  (hc _ (Kc.st_mem ..)).tendsto.comp (Kc.tendsto_nhdsWithin ..)

end

/-- Positive-volume comparison with harmonic majorants. -/
lemma maximum [PreconnectedSpace X] (Kc : Venue K)
    {p : (ℕ → K) → Cloud e A} (hp : Positive (plot K) p)
    {h : X → ℝ} (hc : ContinuousOn h K) (hh : HarmOn h (interior K))
    (hv : ∀ y : ℕ → K, (∀ i, (y i : X) ∈ frontier K) → vol (p y) ≤ h (st e y))
    (x : ℕ → K) : vol (p x) ≤ h (st e x) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v,hv',ha⟩ := hp.volume (ε/2) (by positivity)
  choose y hy hlo using fun i => Kc.diskUpper (hv' i) hc hh (x i)
  have : vol (p x) - h (st e x) ≤ vol (p y) + ε - h (st e y) := by
    refine le_of_tendsto_of_tendsto
      (tendsto_const_nhds.sub (Kc.tendsto_comp e x hc))
      (tendsto_const_nhds.sub (Kc.tendsto_comp e y hc)) ?_
    filter_upwards [ha x,ha y] with i hx hy
    rw [abs_le] at hx hy
    linarith [hlo i]
  linarith [hv y hy]

end Venue

lemma plot_hol {f : X → ℂ} (hc : ContinuousOn f K) (hh : HolOn f (interior K)) :
    DiskHol (plot K) (fun x => f x) :=
  ⟨hc.domRestrict,fun _ hd _ hz =>
    (holAt_complex.mp (hh.comp hd.1 hd.2 _ (mem_closedBall_zero_iff.mpr hz))).differentiableAt⟩

lemma interior_disk : interior W.disk = W.inner :=
  interior_closedBall _ one_ne_zero

lemma frontier_disk : frontier W.disk = W.edge :=
  frontier_closedBall _ one_ne_zero

omit [Live A] [Live B] in
lemma plot_disk {g : (ℕ → W.disk) → Op B A} (hg : OpDisk g) :
    OpHol (plot W.disk) g := by
  intro i b a
  obtain ⟨f,hc,hh,he⟩ := hg i b a
  rw [← interior_disk] at hh
  exact ⟨_,plot_hol hc hh,he⟩

variable {Y : Type} [MetricSpace Y] [Surface Y] {L : Set Y}

lemma pull_pos (Lc : Venue L)
    {u : X → Cloud e A} (hu : Positive (plot K) (fun x => u (st e x)))
    {f : Y → X} (hc : ContinuousOn f L) (hh : HolOn f (interior L))
    (hm : MapsTo f L K) (hi : MapsTo f (interior L) (interior K)) :
    Positive (plot L) (fun y => u (f (st e y))) := by
  let f' (y : L) : K := ⟨_,hm y.property⟩
  have hc' : Continuous f' := hc.domRestrict.subtype_mk _
  have hp := hu.pull (other := plot L) (fun _ => f') (fun _ => hc')
    (fun i d hd => ⟨hh.comp hd.1 hd.2, hi.comp hd.2⟩)
  have he (y : ℕ → L) : st e (fun i => f' (y i)) = f (st e y) := by
    have : Nonempty X := ⟨f (y 0)⟩
    unfold st
    exact (Lc.tendsto_comp e y hc).limUnder_eq
  simpa only [he] using hp

/-- Criterion by normalized disks. -/
lemma subOn_disk {f : X → ℝ} {s : Set X} (hs : IsOpen s) (hc : ContinuousOn f s)
    (h : ∀ (d : ℂ → X), HolOn d W.disk → MapsTo d W.disk s →
      ∀ (g : ℂ → ℂ), HolOn g W.disk → (∀ z ∈ W.edge, f (d z) ≤ (g z).re) →
        f (d 0) ≤ (g 0).re) :
    SubOn f s := by
  apply subOn_of_test hs
  intro x hx
  apply testAt_of_compare
  · filter_upwards [hs.mem_nhds hx] with y hy
    exact hc.continuousAt (hs.mem_nhds hy)
  rintro p c hp rfl
  filter_upwards [eventually_disk (hp.eventually.and (hp.continuousAt.eventually
    (eventually_mem_set.mpr (hs.mem_nhds hx)))), eventually_mem_nhdsWithin]
    with r he (hr : 0 < r)
  intro u ua ub
  let q (z : ℂ) := c + r * z
  have qa : HolOn q W.disk := fun _ _ => holAt_complex.mpr (by dsimp [q]; fun_prop)
  have dq z : dist (q z) c = r * ‖z‖ := by simp [q,dist_eq_norm,abs_of_pos hr]
  have hm : MapsTo q W.disk (closedBall c r) := by
    intro z hz
    rw [mem_closedBall,dq]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hz)

  have hpo : HolOn p (closedBall c r) := fun z hz => (he z hz).1
  have huo : HolOn u (closedBall c r) := fun z hz => holAt_complex.mpr (ua z hz)
  have hg : ∀ z ∈ W.edge, f ((p ∘ q) z) ≤ ((u ∘ q) z).re := by
    intro z hz
    apply (ub _ ?_).le
    have : ‖z‖ = 1 := by simpa [W.edge] using hz
    rw [mem_sphere,dq,this,mul_one]
  have := h _ (hpo.comp qa hm) (fun _ hz => (he _ (hm hz)).2)
    _ (huo.comp qa hm) hg
  simpa [q] using this

lemma venue_st_edge (e : Env) (y : ℕ → W.disk)
    (hy : ∀ i, (y i : ℂ) ∈ frontier W.disk) : st e y ∈ W.edge := by
  rw [← frontier_disk]
  exact isClosed_frontier.mem_of_tendsto (venue_disk.tendsto ..) (.of_forall hy)

lemma subOn_vol {u : X → Cloud e A}
    (hu : Positive (plot K) (fun x => u (st e x)))
    (hc : ContinuousOn (fun x => vol (u x)) (interior K)) :
    SubOn (fun x => vol (u x)) (interior K) := by
  apply subOn_disk isOpen_interior hc
  intro d hd hm g hg hb
  have hp := pull_pos venue_disk hu hd.continuousOn
    (hd.mono interior_subset) (hm.mono_right interior_subset)
    (fun _ hz => hm (interior_subset hz))
  have harm : HarmOn (fun z => (g z).re) W.disk := fun _ hz => (hg _ hz).re
  have := venue_disk.maximum hp harm.continuousOn (harm.mono interior_subset)
    (fun y hy => hb _ (venue_st_edge e y hy)) (fun _ => ⟨0, by simp [W.disk]⟩)
  simpa using this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
