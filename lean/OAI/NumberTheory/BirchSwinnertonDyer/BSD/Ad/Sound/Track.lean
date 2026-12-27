module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Note.KernelScore

/-!
# Native hole flows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Set Metric
variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {X : Type} [MetricSpace X] [Surface X]

variable {ι : Type} {H : Config X ι}

structure Track (H : Config X ι) (x : ι → Cloud e A) (u : X → Cloud e A) : Prop where
  silk : Silk H.outside u
  disk (i : ι) : ∀ z ∈ (H.hole i).disk, u z = x i

lemma ground (H : Config X ι) (z : X) :
    z ∈ H.outside ∨ ∃ i, z ∈ (H.hole i).disk := by
  rw [H.mem_outside]
  refine or_iff_not_imp_left.mpr ?_
  push Not
  rintro ⟨i,h⟩
  exact ⟨i,(H.hole i).inside_subset h⟩

namespace Track

variable {x y : ι → Cloud e A} {u v : X → Cloud e A}

lemma const (H : Config X ι) (a : Cloud e A) : Track H (fun _ => a) (fun _ => a) :=
  ⟨.const _,fun _ _ _ => rfl⟩

lemma act (hu : Track H x u) {g : BasisChange B A} (hr : e.Ready g) :
    Track H (Cloud.act g ∘ x) (Cloud.act g ∘ u) :=
  ⟨hu.silk.act_const hr,fun i z hz => congrArg (Cloud.act g) (hu.disk i z hz)⟩

lemma ten (hu : Track H x u) {y : ι → Cloud e B} {v : X → Cloud e B} (hv : Track H y v) :
    Track H (fun i => (x i).ten (y i)) (fun z => (u z).ten (v z)) :=
  ⟨hu.silk.ten hv.silk,fun i z hz => by simp [hu.disk i z hz,hv.disk i z hz]⟩

lemma amp (hu : Track H x u) (B : Slot) [Live B] :
    Track H (fun i => (x i).amp B) (fun z => (u z).amp B) :=
  hu.ten (.const _ _)

lemma edge (hu : Track H x u) (i : ι) (z : X) (hz : z ∈ (H.hole i).edge) : u z = x i :=
  hu.disk i z ((H.hole i).edge_subset hz)

variable [Finite ι]

lemma cont (hu : Track H x u) : Continuous u := by
  have univ : (Set.univ : Set X) = H.outside ∪ ⋃ i, (H.hole i).disk := by
    ext z
    simpa using ground H z
  rw [← continuousOn_univ, univ]
  have hc (i) := (H.hole i).compact_disk.isClosed
  refine hu.silk.cont.union_of_isClosed ?_ H.closed_outside (isClosed_iUnion_of_finite hc)
  exact (locallyFinite_of_finite _).continuousOn_iUnion hc
    (fun i => continuousOn_const.congr (hu.disk i))

variable [Nonempty ι] [CompactSpace X]

omit [Finite ι] in
/-- Filling disks after producing an outside free solution. -/
lemma fill (hu : Silk H.outside u)
    (hb : ∀ i, ∀ z ∈ (H.hole i).edge, u z = x i) :
    ∃ v, Track H x v := by
  classical
  let v z := if h : ∃ i, z ∈ (H.hole i).disk then x h.choose else u z
  have hd (i z) (hz : z ∈ (H.hole i).disk) : v z = x i := by
    have h : ∃ i, z ∈ (H.hole i).disk := ⟨i,hz⟩
    have e : h.choose = i :=
      by_contra fun hn => disjoint_left.mp (H.disjoint hn) h.choose_spec hz
    simp [v,h,e]
  refine ⟨v,hu.congr (venue_outside H) ?_,hd⟩
  intro z hz
  rcases H.outside_cases hz with hf|⟨i,he⟩
  · simp [v,H.mem_free.mp hf]
  rw [hd i z ((H.hole i).edge_subset he),hb i z he]

variable [ConnectedSpace X]

lemma bound (hu : Track H x u) (hv : Track H y v) (d : ℝ)
    (h : ∀ i, dist (x i) (y i) ≤ d) (z : X) :
    dist (u z) (v z) ≤ d := by
  rcases ground H z with ho|⟨i,hi⟩
  · refine hu.silk.maximum hv.silk (venue_outside H) (.const d) ?_ z ho
    rw [H.frontier_outside]
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    simpa [hu.edge i z hi,hv.edge i z hi] using h i
  rw [hu.disk i z hi,hv.disk i z hi]; exact h i

lemma center_bound (hu : Track H x u) {a : Cloud e A} {d : ℝ}
    (h : ∀ i, dist (x i) a ≤ d) (z : X) :
    dist (u z) a ≤ d :=
  hu.bound (.const H a) _ h z

lemma unique (hu : Track H x u) (hv : Track H x v) : u = v :=
  funext fun z => dist_le_zero.mp (hu.bound hv 0 (by simp) z)

lemma order_shift (hu : Track H x u) (hv : Track H y v) (s : ℝ)
    (h : ∀ i, x i ≤ shift s (y i)) (z : X) :
    u z ≤ shift s (v z) := by
  rcases ground H z with ho|⟨i,hi⟩
  · have hb (y : ℕ → H.outside) (hy : ∀ i, (y i : X) ∈ frontier H.outside) :
        u (st e y) ≤ shift s (v (st e y)) := by
      have hw := isClosed_frontier.mem_of_tendsto ((venue_outside H).tendsto e y)
        (.of_forall hy)
      rw [H.frontier_outside] at hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      rw [hu.edge i _ hi,hv.edge i _ hi]
      exact h i
    simpa using (hv.silk.sheen.shift_const s).compare hu.silk.pos (venue_outside H)
      hb (fun _ => ⟨z,ho⟩)
  rw [hu.disk i z hi,hv.disk i z hi]; exact h i

lemma mono (hu : Track H x u) (hv : Track H y v) (h : ∀ i, x i ≤ y i) (z : X) :
    u z ≤ v z := by simpa using hu.order_shift hv 0 (by simpa) z

lemma vol_eq (hu : Track H x u) {f : X → ℝ} (hf : Glint H.outside f)
    (hd : ∀ i, ∀ z ∈ (H.hole i).disk, f z = vol (x i)) (z : X) :
    vol (u z) = f z := by
  rcases ground H z with ho|⟨i,hi⟩
  · have hb w (hw : w ∈ frontier H.outside) : vol (u w) = f w := by
      rw [H.frontier_outside] at hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      rw [hu.edge i _ hi,hd i _ ((H.hole i).edge_subset hi)]
    exact le_antisymm
      (hu.silk.glint.maximum hf (venue_outside H) (fun w hw => (hb w hw).le) z ho)
      (hf.maximum hu.silk.glint (venue_outside H) (fun w hw => (hb w hw).ge) z ho)
  rw [hu.disk i z hi,hd i z hi]

lemma centered (hu : Track H x u) (h : ∀ i, vol (x i) = 0) (z : X) :
    vol (u z) = 0 :=
  hu.vol_eq (.const 0) (fun i _ _ => (h i).symm) z

variable {a : ℕ → ι → Cloud e A} {U : ℕ → X → Cloud e A}

/-- Continuity as data vary, including when a limit track is not yet known. -/
lemma limit (hx : Tendsto a atTop (𝓝 x)) (ha : ∀ n, Track H (a n) (U n)) :
    ∃ u, Track H x u ∧ TendstoUniformly U u atTop := by
  let := Fintype.ofFinite ι
  have lip m n := (ha m).bound (ha n) _ (dist_le_pi_dist (a m) (a n))

  have hc z : CauchySeq (fun n => U n z) := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq ε hε
    exact ⟨N,fun m hm n hn => (lip m n z).trans_lt (hN m hm n hn)⟩
  choose u hu using fun z => cauchySeq_tendsto_of_complete (hc z)
  have ht : TendstoUniformly U u atTop := by
    refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
    filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with n hn z
    rw [dist_comm]
    exact (le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hu z))
      (tendsto_const_nhds.dist hx) (.of_forall fun m => lip n m z)).trans_lt hn
  have hv := lipschitz_vol.uniformContinuous.comp_tendstoUniformly ht
  have uc := ht.continuous (Eventually.of_forall (fun n => (ha n).cont)).frequently
  refine ⟨u,⟨⟨uc.continuousOn, ?_,(continuous_vol.comp uc).continuousOn, ?_⟩, ?_⟩,ht⟩
  · refine Positive.approx_dist (fun ε hε => ?_)
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformly_iff.mp ht ε hε).exists
    exact ⟨_,(ha n).silk.pos,fun _ => (hn _).le⟩
  · intro z hz
    exact ⟨subOn_of_limit isOpen_interior (.of_forall fun n => (ha n).silk.glint.harm.subOn)
      hv.tendstoUniformlyOn.tendstoLocallyUniformlyOn z hz,

      subOn_of_limit isOpen_interior (.of_forall fun n => (ha n).silk.glint.harm.neg.subOn)
        hv.neg.tendstoUniformlyOn.tendstoLocallyUniformlyOn z hz⟩
  intro i z hz
  exact tendsto_nhds_unique_of_eventuallyEq (hu z) (tendsto_pi_nhds.mp hx i)
    (.of_forall fun n => (ha n).disk i z hz)

end Track

/-- A positive collar depth. -/
structure Depth (H : Config X ι) (t : ℝ) : Prop where
  pos : 0 < t
  room : H.Room (Real.exp t)

lemma exists_depth [Finite ι] (H : Config X ι) : ∃ t, Depth H t := by
  obtain ⟨t,ht,h⟩ := H.exists_room_exp
  exact ⟨t,ht,h⟩

variable {t : ℝ}

namespace Depth

lemma mono (ht : Depth H t) {s : ℝ} (hs : 0 < s) (hst : s ≤ t) : Depth H s :=
  ⟨hs,ht.room.mono (Real.exp_le_exp.mpr hst)⟩

lemma ann_source (ht : Depth H t) (i : ι) :
    ann t ⊆ (H.hole i).map.source :=
  fun _ hz => ht.room.domain i (mem_closedBall_zero_iff.mpr hz.2)

lemma ann_hol (ht : Depth H t) (i : ι) : HolOn (H.hole i).map (ann t) :=
  fun _ hz => (H.hole i).map.holAt (ht.ann_source i hz)

lemma ann_maps (ht : Depth H t) (i : ι) : MapsTo (H.hole i).map (ann t) H.outside :=
  fun _ hz => ht.room.outside hz.2 hz.1 i

lemma ann_inner [Finite ι] (ht : Depth H t) (i : ι) :
    MapsTo (H.hole i).map (interior (ann t)) (interior H.outside) := by
  rw [H.interior_outside]
  exact fun _ hz => ht.room.free (ann.inner.mp hz).2.le (ann.inner.mp hz).1 i

end Depth

lemma ann_circle {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (θ : ℝ) :
    circleMap 0 (Real.exp s) θ ∈ ann t := by
  simp [ann,norm_circleMap_zero,abs_of_pos (Real.exp_pos s),hs,hst]

namespace Track

variable {x : ι → Cloud e A} {u : X → Cloud e A}

lemma at_one (hu : Track H x u) (i : ι) (z : ℂ) (hz : ‖z‖ = 1) :
    u ((H.hole i).map z) = x i :=
  hu.edge i _ ⟨z,by simp [hz],rfl⟩

variable [Finite ι]

lemma collar (hu : Track H x u) (ht : Depth H t) (i : ι) :
    Silk (ann t) (fun z => u ((H.hole i).map z)) :=
  hu.silk.pull (ann.venue t) (ht.ann_hol i).continuousOn
    ((ht.ann_hol i).mono interior_subset) (ht.ann_maps i) (ht.ann_inner i)

variable [Nonempty ι] [CompactSpace X] [ConnectedSpace X]

lemma radial (hu : Track H x u) (ht : Depth H t) {D : ℝ}
    (hx : ∀ i j, dist (x i) (x j) ≤ D) (i : ι) :
    ∀ z ∈ ann t, dist (u ((H.hole i).map z)) (x i) ≤ D/t * Real.log ‖z‖ :=
  ann.linear_dist (hu.collar ht i) (.const _) (hu.at_one i)
    (fun z _ => by rw [div_mul_cancel₀ _ ht.pos.ne']; exact hu.center_bound (hx · i) _)

lemma ring_bound (hu : Track H x u) (ht : Depth H t) {D : ℝ}
    (hx : ∀ i j, dist (x i) (x j) ≤ D) (i : ι) {s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (θ : ℝ) :
    dist (u ((H.hole i).ring s θ)) (x i) ≤ D/t * s := by
  simpa [Hole.ring,norm_circleMap_zero,abs_of_pos (Real.exp_pos s)] using
    hu.radial ht hx i _ (ann_circle hs hst θ)

lemma radial_order (hu : Track H x u) (ht : Depth H t) {R : ℝ}
    (hx : ∀ i j, x i ≤ shift R (x j)) (i : ι) :
    ∀ z ∈ ann t, x i ≤ shift (R/t * Real.log ‖z‖) (u ((H.hole i).map z)) :=
  ann.linear_order (.const _) (hu.collar ht i) (fun z hz => (hu.at_one i z hz).ge)
    (fun z _ => by
      rw [div_mul_cancel₀ _ ht.pos.ne']
      exact (Track.const H _).order_shift hu _ (hx i) _)

lemma ring_order (hu : Track H x u) (ht : Depth H t) {R : ℝ}
    (hx : ∀ i j, x i ≤ shift R (x j)) (i : ι) {s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (θ : ℝ) :
    x i ≤ shift (R/t * s) (u ((H.hole i).ring s θ)) := by
  simpa [Hole.ring,norm_circleMap_zero,abs_of_pos (Real.exp_pos s)] using
    hu.radial_order ht hx i _ (ann_circle hs hst θ)

end Track
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
