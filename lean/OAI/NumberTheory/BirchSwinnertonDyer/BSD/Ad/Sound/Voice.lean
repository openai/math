module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Query
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config.Basic

/-!
# Perron argument for interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Note Set
open scoped Classical

variable {e : Env} {A P : Slot} [Live A]
variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type} {H : Config X ι} {g : Note.Graph ι}

open Metric

/-- Paint of boundary volumes. -/
abbrev tint (H : Config X ι) (x : ι → Cloud e A) := H.paint (vol ∘ x)

/-- Internal points. -/
abbrev Point (H : Config X ι) := ℕ → H.outside

def OnEdge (e : Env) (z : Point H) (i : ι) :=
  ∀ᶠ n in e.u, (z n : X) ∈ (H.hole i).edge

/-- A subsolution to the interpolation problem. -/
structure Voice (H : Config X ι) (x : ι → Cloud e A) (p : Point H → Cloud e A) : Prop where
  pos : Positive (plot H.outside) p
  edge (z : Point H) (i : ι) : OnEdge e z i → p z ≤ x i

/-- A subsolution with a mobility property: its values can be tested at
nearby points too (up to error ε). -/
structure Shuttle (H : Config X ι) (x : ι → Cloud e A) (ε : ℝ)
    (p : Point H → Cloud e A) : Prop extends Voice H x p where
  mobile : ∃ d > 0, ∀ z w : Point H, dist (st e z) (st e w) < d →
    ∃ q, Voice H x q ∧ p z ≤ shift ε (q w)

variable {x : ι → Cloud e A} {p q : Point H → Cloud e A} {r ε : ℝ}

lemma Voice.const {a : Cloud e A} (h : ∀ i, a ≤ x i) : Voice H x (fun _ => a) :=
  ⟨.const _,fun _ i _ => h i⟩

lemma Voice.sup (hp : Voice H x p) (hq : Voice H x q) : Voice H x (p ⊔ q) :=
  ⟨hp.pos.sup hq.pos,fun z i h => sup_le (hp.edge z i h) (hq.edge z i h)⟩

lemma Shuttle.const {a : Cloud e A} (h : ∀ i, a ≤ x i) (hε : 0 ≤ ε) :
    Shuttle H x ε (fun _ => a) :=
  ⟨.const h,1,one_pos,fun _ _ _ => ⟨_,.const h, le_shift_self hε a⟩⟩

lemma Shuttle.sup (hp : Shuttle H x ε p) (hq : Shuttle H x ε q) :
    Shuttle H x ε (p ⊔ q) := by
  obtain ⟨a,ha,h⟩ := hp.mobile
  obtain ⟨b,hb,k⟩ := hq.mobile
  refine ⟨hp.toVoice.sup hq.toVoice,min a b,lt_min ha hb,fun z w hw => ?_⟩
  obtain ⟨p',hp',hle⟩ := h z w (lt_min_iff.mp hw).1
  obtain ⟨q',hq',kle⟩ := k z w (lt_min_iff.mp hw).2
  exact ⟨_, hp'.sup hq', sup_le (hle.trans (shift_mono le_rfl le_sup_left))
    (kle.trans (shift_mono le_rfl le_sup_right))⟩

variable [Finite ι] [Nonempty ι] [CompactSpace X] [ConnectedSpace X]

omit [Nonempty ι] [CompactSpace X] [ConnectedSpace X] in
lemma onEdge_exists (e : Env) {z : Point H}
    (h : ∀ n, (z n : X) ∈ frontier H.outside) : ∃ i, OnEdge e z i := by
  rw [H.frontier_outside] at h
  apply (Ultrafilter.eventually_exists_iff).mp
  exact Eventually.of_forall fun n => mem_iUnion.mp (h n)

omit [Finite ι] [ConnectedSpace X] in
lemma OnEdge.st_mem {z : Point H} {i} (h : OnEdge e z i) : st e z ∈ (H.hole i).edge :=
  (H.hole i).compact_edge.isClosed.mem_of_tendsto ((venue_outside H).tendsto ..) h

lemma tint_glint (H : Config X ι) (x : ι → Cloud e A) : Glint H.outside (tint H x) :=
  ⟨(H.paint_continuous _).continuousOn, H.interior_outside.symm ▸ H.paint_harm _⟩

lemma OnEdge.tint_eq {z : Point H} {i} (h : OnEdge e z i) (x : ι → Cloud e A) :
    tint H x (st e z) = vol (x i) :=
  H.paint_disk _ i ((H.hole i).edge_subset h.st_mem)

lemma Voice.upper (hp : Voice H x p) {a : Cloud e A} (h : ∀ i, x i ≤ a) (z : Point H) :
    p z ≤ a := by
  refine (Sheen.const a).compare hp.pos (venue_outside H) ?_ z
  intro w hw
  obtain ⟨i,hi⟩ := onEdge_exists e hw
  exact (hp.edge w i hi).trans (h i)

lemma Voice.volume (hp : Voice H x p) (z : Point H) : vol (p z) ≤ tint H x (st e z) := by
  have g := tint_glint H x
  refine (venue_outside H).maximum hp.pos g.cont g.harm ?_ z
  intro w hw
  obtain ⟨i,hi⟩ := onEdge_exists e hw
  rw [hi.tint_eq]
  exact vol_mono (hp.edge w i hi)

structure Peak (H : Config X ι) (x : ι → Cloud e A) (r ε : ℝ) (p : Point H → Cloud e A)
    : Prop extends Shuttle H x ε p where
  nn : 0 ≤ ε
  box (z : Point H) : Box r (p z)
  high (z : Point H) : tint H x (st e z) ≤ vol (p z) + ε

lemma peak_of_shuttle (hx : ∀ i, Box r (x i)) (hp : Shuttle H x ε p) (nn : 0 ≤ ε)
    (high : ∀ z, tint H x (st e z) ≤ vol (p z) + ε) :
    ∃ q, Peak H x r ε q := by
  have hq := hp.sup (.const (fun i => (hx i).1) nn)
  exact ⟨_,hq,nn,fun z => ⟨le_sup_right,hq.upper (fun i => (hx i).2) z⟩,
    fun z => (high z).trans (add_le_add (vol_mono le_sup_left) le_rfl)⟩

namespace Peak
variable {δ : ℝ}

lemma gap_control (hp : Peak H x r ε p) (hq : Peak H x r δ q) :
    ∃ d > 0, ∀ z w, dist (st e z) (st e w) < d → gap (p z) (q w) ≤ ε+δ := by
  obtain ⟨d,hd,h⟩ := hp.mobile
  refine ⟨d,hd,fun z w hw => ?_⟩
  obtain ⟨p',hp',hle⟩ := h z w hw
  refine (gap_mono hle le_rfl).trans ((gap_triangle _ (p' w) _).trans (add_le_add ?_ ?_))
  · rw [gap_of_ge (le_shift_self hp.nn _)]
    simp
  · have h : vol (p' w ⊔ q w) ≤ vol (q w) + δ :=
      ((hp'.sup hq.toShuttle.toVoice).volume w).trans (hq.high w)
    unfold gap
    linarith

lemma close (hp : Peak H x r ε p) (hq : Peak H x r δ q) (hr : 0 ≤ r) :
    ∃ d > 0, ∀ z w, dist (st e z) (st e w) < d →
      dist (p z) (q w) ≤ 2 * Real.sqrt (2*r*(ε+δ)) := by
  obtain ⟨a,ha,h⟩ := hp.gap_control hq
  obtain ⟨b,hb,k⟩ := hq.gap_control hp
  refine ⟨min a b,lt_min ha hb,fun z w hw => ?_⟩

  have aux (a b : Cloud e A) (ha : Box r a) (hb : Box r b) (h : gap b a ≤ ε+δ) :
      dist a (b ⊔ a) ≤ Real.sqrt (2*r*(ε+δ)) := by
    refine Real.le_sqrt_of_sq_le ((dist_sq_le_vol_window ha.1 le_sup_right
      (sup_le hb.2 ha.2)).trans ?_)
    rw [show r - -r = 2*r by ring]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [two_mul]
  refine (dist_triangle _ (q w ⊔ p z) _).trans (add_le_add (aux _ _ (hp.box _) (hq.box _)
    ?_) ?_)
  · rw [add_comm]
    exact k w z (by rw [dist_comm]; exact (lt_min_iff.mp hw).2)
  · rw [dist_comm,sup_comm]
    exact aux _ _ (hq.box _) (hp.box _) (h z w (lt_min_iff.mp hw).1)

lemma uniform {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hr : 0 ≤ r)
    {p : ℕ → Point H → Cloud e A} (hp : ∀ n, Peak H x r (ε n) (p n)) :
    ∃ u, TendstoUniformly p u atTop ∧
      ∀ η > 0, ∃ d > 0, ∀ z w, dist (st e z) (st e w) < d → dist (u z) (u w) < η := by
  have pair (m n z) := ((hp m).close (hp n) hr).elim
    (fun _ ⟨hd,h⟩ => h z z (by simpa))
  have small (η : ℝ) (hη : 0 < η) :
      ∃ N, ∀ m ≥ N, ∀ n ≥ N, 2 * Real.sqrt (2*r*(ε m + ε n)) < η := by
    have he : Tendsto (fun p : ℕ × ℕ => 2 * Real.sqrt (2*r*(ε p.1 + ε p.2)))
        atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using ((((hε.comp tendsto_fst).add (hε.comp tendsto_snd)).const_mul (2*r)).sqrt.const_mul 2)
    obtain ⟨⟨a,b⟩,h⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds hη))
    exact ⟨max a b,fun m hm n hn => h (m,n)
      ⟨(max_le_iff.mp hm).1,(max_le_iff.mp hn).2⟩⟩
  have hc z : CauchySeq (fun n => p n z) := by
    refine Metric.cauchySeq_iff.mpr (fun η hη => ?_)
    obtain ⟨N,h⟩ := small η hη
    exact ⟨N,fun m hm n hn => (pair m n z).trans_lt (h m hm n hn)⟩
  choose u hu using fun z => cauchySeq_tendsto_of_complete (hc z)
  have ht : TendstoUniformly p u atTop := by
    refine Metric.tendstoUniformly_iff.mpr (fun η hη => ?_)
    obtain ⟨N,h⟩ := small _ (half_pos hη)
    filter_upwards [eventually_ge_atTop N] with n hn z
    refine lt_of_le_of_lt ?_ (half_lt_self hη)
    refine le_of_tendsto ((hu z).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (pair m n z).trans (h m hm n hn).le
  refine ⟨u,ht,fun η hη => ?_⟩
  have hp' : 0 < η/3 := by positivity
  obtain ⟨N,h⟩ := small _ hp'
  obtain ⟨n,hn,k⟩ := ((eventually_ge_atTop N).and
    (Metric.tendstoUniformly_iff.mp ht _ hp')).exists
  obtain ⟨d,hd,l⟩ := (hp n).close (hp n) hr
  refine ⟨d,hd,fun z w hw => (dist_triangle4 _ (p n z) (p n w) _).trans_lt ?_⟩
  rw [dist_comm (p n w)]
  linarith [k z,k w,l z w hw,h n hn n hn]

end Peak

/-- Subsolutions peaking up to arbitrarily small uniform error yield an
actual free solution. -/
lemma track_of_peaks (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ p, Peak H x r ε p) :
    ∃ u, Track H x u := by
  obtain ⟨ε,-,hε,hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose p hp using fun n => h _ (hε n)
  obtain ⟨u,tu,hu⟩ := Peak.uniform hlim hr hp
  have uv : Voice H x u := by
    constructor
    · apply Positive.approx_dist
      intro η hη
      obtain ⟨n,hn⟩ := (Metric.tendstoUniformly_iff.mp tu η hη).exists
      exact ⟨_,(hp n).pos, fun z => (hn z).le⟩
    · intro z i hi
      exact le_of_tendsto (tu.tendsto_at z) (.of_forall fun n => (hp n).edge z i hi)
  have volu z : vol (u z) = tint H x (st e z) := by
    refine le_antisymm (uv.volume z) ?_
    rw [← add_zero (vol (u z))]
    exact ge_of_tendsto (((continuous_vol.tendsto _).comp
      (tu.tendsto_at z)).add hlim) (.of_forall fun n => (hp n).high z)
  let v z := if h : z ∈ H.outside then u (fun _ => ⟨z,h⟩) else 0
  have vc : ContinuousOn v H.outside := by
    refine Metric.continuousOn_iff.mpr (fun z hz η hη => ?_)
    obtain ⟨d,hd,k⟩ := hu η hη
    exact ⟨d,hd,fun w hw h => by simp only [v,_root_.dite_eq_left hz,_root_.dite_eq_left hw]; exact k _ _ (by simpa)⟩

  have rep : (fun z : Point H => v (st e z)) = u := by
    funext z
    simp only [v,_root_.dite_eq_left ((venue_outside H).st_mem e z)]
    rw [← dist_le_zero]
    refine le_of_forall_pos_le_add (fun η hη => ?_)
    obtain ⟨d,hd,k⟩ := hu η hη
    rw [zero_add]
    exact (k _ _ (by simpa)).le
  refine Track.fill ⟨vc,by rw [rep]; exact uv.pos,
    (tint_glint H x).congr ?_⟩ ?_
  · intro z hz
    simp [v,hz,volu]
  · intro i z hz
    have ho := H.edge_subset i hz
    simp only [v,_root_.dite_eq_left ho]
    let w : Point H := fun _ => ⟨z,ho⟩
    have hw : OnEdge e w i := Eventually.of_forall fun _ => hz
    exact (near _ _).eq_of_vol (uv.edge w i hw) ((volu w).trans (hw.tint_eq _))

section amplify

variable {B : Slot} [Live B]
omit [Finite ι] [Nonempty ι] [CompactSpace X] [ConnectedSpace X]

lemma Peak.map (hp : Peak H x r ε p) (f : Cloud e A → Cloud e B)
    (hm : Monotone f) (hv : ∀ u, vol (f u) = vol u) (hz : f 0 = 0)
    (hs : ∀ s u, f (shift s u) = shift s (f u))
    (pos : ∀ q, Positive (plot H.outside) q → Positive (plot H.outside) (f ∘ q)) :
    Peak H (f ∘ x) r ε (f ∘ p) := by
  have voice {q} (hq : Voice H x q) : Voice H (f ∘ x) (f ∘ q) :=
    ⟨pos _ hq.pos,fun z i h => hm (hq.edge z i h)⟩
  refine ⟨⟨voice hp.toShuttle.toVoice, ?_⟩,hp.nn,?_,?_⟩
  · obtain ⟨d,hd,h⟩ := hp.mobile
    refine ⟨d,hd,fun z w hw => ?_⟩
    obtain ⟨q,hq,hle⟩ := h z w hw
    exact ⟨_, voice hq,by simpa [hs] using hm hle⟩
  · intro z
    exact ⟨by simpa [hs,hz] using hm (hp.box z).1,
      by simpa [hs,hz] using hm (hp.box z).2⟩
  · intro z
    simpa [tint,Function.comp_def,hv] using hp.high z

lemma Peak.reindex (hp : Peak H x r ε p) (s : Reindex A B) :
    Peak H (perm s ∘ x) r ε (perm s ∘ p) :=
  hp.map _ (fun _ _ => (act_le (.perm s)).mpr) (vol_perm _) (perm_zero _)
    (act_shift (.perm s)) (fun _ h => h.perm s)

lemma Peak.batchMap (hp : Peak H x r ε p) (B : Slot) [Live B] :
    Peak H (batch B ∘ x) r ε (batch B ∘ p) :=
  hp.map _ (fun _ _ => batch_mono) (fun _ => vol_batch) batch_zero
    (fun _ _ => batch_shift _) (fun _ h => (Positive.const 0).ten h)

lemma peak_studio {t : ℝ} {ht : 0 < t} (ht' : t ≤ 1)
    (h : ∃ p, Peak H (batch (atWidth e ht).slot ∘ x) r ε p) :
    ∃ q, Peak H (fun i => (x i).amp (studio e)) r ε q := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨B,hB,⟨s⟩⟩ := studio_factor e ht ht'
  have h := (((hp.batchMap B).reindex (.symm (.assoc _ _ _))).reindex
    (s.mul (.refl A))).reindex (.swap _ _)
  have ba (P : Slot) [Live P] (x : Cloud e A) :
      perm (.symm (.assoc _ _ _)) (batch B (batch P x)) = batch (B*P) x := by
    unfold batch
    rw [← ten_assoc, perm_symm_perm]
    simp
  simp only [Function.comp_def,ba] at h
  simp only [batch,perm_mul,perm_zero,perm_refl,ten_swap] at h
  exact ⟨_,h⟩

end amplify
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
