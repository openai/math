module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Flux

/-!
# Sample comparisons on patches

* `bridge`: the cost change after local alteration is the same, up to
vanishing error, on samples aligned by a patch identification,
provided the fields locally agree up to gauge.
* `stationary`: the change has vanishing negative part if the altered
region is W for the initial field.

Key tool: localization of the error depends only on discrepancy near
altered points (`matched_change`). This is small by killing (`kill`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W

instance Sample.fintype {S : Type} [MetricSpace S] [Surface S] (s : Sample S) :
    Fintype s.ι := Fintype.ofFinite _

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
variable {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]

def Sample.cost (s : Sample S) (f : S → X) : ℝ := j s.H (f ∘ s.center)

section

omit [GoodMetric S] [CompactSpace S] [ConnectedSpace S] in
lemma GaugeOn.continuous_slice {u : Set S} {g : S → X → Y} (hg : GaugeOn g u) (x : X) :
    ContinuousOn (fun z => g z x) u :=
  (hg.lip.choose_spec x).continuousOn

omit [GoodMetric S] [CompactSpace S] [ConnectedSpace S] in
lemma GaugeOn.continuousOn {u : Set S} {g : S → X → Y} (hg : GaugeOn g u)
    {f : S → X} (hf : ContinuousOn f u) :
    ContinuousOn (fun z => g z (f z)) u := by
  intro z hz
  have ht := hg.continuous_slice (f z) z hz
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [Metric.tendsto_nhds.mp (hf z hz) _ (half_pos hε),
    Metric.tendsto_nhds.mp ht _ (half_pos hε), self_mem_nhdsWithin] with y hy hy' hyu
  exact (dist_triangle _ (g y (f z)) _).trans_lt
    (by rw [(hg.isometry y hyu).dist_eq]; linarith)

def path (s : Sample S) (f f' : S → X) (r : ℝ) : S → X :=
  solve s.H (seg (f ∘ s.center) (f' ∘ s.center) r)

lemma path_disk (s : Sample S) (f f' : S → X) (r : ℝ) (i) {z}
    (hz : z ∈ (s.H.hole i).disk) :
    path s f f' r z = mix r (f (s.center i)) (f' (s.center i)) :=
  solve_disk _ _ _ hz

/-- Uniform bound on discrepancy to initial field. -/
lemma path_bounded {f f' : S → X} (hf : Continuous f) (hf' : Continuous f') :
    ∃ D, ∀ (s : Sample S) (r : ℝ) (z), dist (path s f f' r z) (f z) ≤ D := by
  obtain ⟨D,h⟩ := Metric.isBounded_iff.mp ((isCompact_range hf).union (isCompact_range hf')).isBounded
  refine ⟨D, fun s r z => ?_⟩
  let hz := mem_union_left (range f') (mem_range_self (f:=f) z)
  exact (Stable.closedBall (f z) D).solve_mem s.H (fun i =>
    (MixClosed.closedBall (f z) D).mem
      (h (.inl (mem_range_self _)) hz) (h (.inr (mem_range_self _)) hz) r) z

end

/-- Local alteration, with all data continuous. The regions of
change are matched on a patch; near each point changes correspond
under a gauge. -/
structure Alter (p : Patch S T) (K : Set S)
    (f f' : S → X) (F F' : T → Y) : Prop where
  compact : IsCompact K
  source : K ⊆ p.source
  cont : Continuous f
  cont' : Continuous f'
  target_cont : Continuous F
  target_cont' : Continuous F'
  same : EqOn f f' Kᶜ
  target_same : EqOn F F' (p '' K)ᶜ
  gauge : ∀ x ∈ K, ∃ u ∈ 𝓝 x, ∃ g : S → X → Y, GaugeOn g u ∧
    (∀ z ∈ u, g z (f z) = F (p z)) ∧ ∀ z ∈ u, g z (f' z) = F' (p z)

namespace Alter
variable {p : Patch S T} {K : Set S} {f f' : S → X} {F F' : T → Y}
    (a : Alter p K f f' F F')
include a

omit [GoodMetric S] [CompactSpace S] [ConnectedSpace S] [GoodMetric T] [CompactSpace T]
  [ConnectedSpace T] in
lemma eq_iff {x} (hx : x ∈ K) : f x = f' x ↔ F (p x) = F' (p x) := by
  obtain ⟨_,hu,g,hg,e,e'⟩ := a.gauge x hx
  have hx := mem_of_mem_nhds hu
  rw [← e x hx, ← e' x hx]
  exact (hg.isometry x hx).injective.eq_iff.symm

private lemma matched {u : Set S} (hu : K ⊆ interior u) :
    ∀ᶠ h in tiny, ∀ x ∈ K,
      ∀ {s : Sample S} {t : Sample T}, Thin s h → Thin t h → Aligned p u s t →
      ∀ i, s.center i = x → ∀ j, Corresponds p (s.H.hole i) (t.H.hole j) →
        Matched s.H t.H (f ∘ s.center) (f' ∘ s.center) (F ∘ t.center) (F' ∘ t.center)
          i j (3*h^10) := by
  obtain ⟨A,hA⟩ := path_bounded a.cont a.cont'
  obtain ⟨B,hB⟩ := path_bounded a.target_cont a.target_cont'
  refine Mesh.compact_all a.compact (fun x hx => ?_)
  obtain ⟨v,hv,g,hg,e,e'⟩ := a.gauge x hx
  obtain ⟨L,hL⟩ := hg.lip
  have hu' := mem_interior_iff_mem_nhds.mp (hu hx)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (p.image_mem_nhds (a.source hx) hu')
  obtain ⟨R,hR,hR'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hv (inter_mem hu' (inter_mem (p.source_mem_nhds (a.source hx))
      ((p.continuousAt (a.source hx)) (closedBall_mem_nhds _ (half_pos hr))))))
  have h4 : 0 < R/4 := by positivity
  refine ⟨closedBall x (R/4), closedBall_mem_nhds _ h4, ?_⟩
  filter_upwards [kill S h4 (A+B), tiny_dom L 11 10,
    (tiny_pow 11).eventually (ge_mem_nhds (half_pos hr)),
    (tiny_pow 11).eventually (ge_mem_nhds h4)]
    with h hk hl htr hsr
  rintro _ hi s t hs ht ha i rfl j hij
  have hi' : s.center i ∈ v := (hR' (closedBall_subset_closedBall (by linarith) hi)).1
  have eij : p (s.center i) = t.center j := hij.center
  refine .of_collar (by norm_num) (by positivity) hs.room ht.room
    (hg.isometry _ hi') (hg.preserves _ hi')
    ((e _ hi').trans (congrArg F eij)) ((e' _ hi').trans (congrArg F' eij)) ?_
  intro θ hθ w hw
  let y := (s.H.hole i).map w
  have hy₀ : dist y (s.center i) ≤ h^11 := hs.small i w hw.le
  have hy : dist y x ≤ R/2 :=
    (dist_triangle y _ x).trans ((add_le_add (hy₀.trans hsr) hi).trans (by linarith))
  have hsub : closedBall y (R/4) ⊆ closedBall x (3*R/4) := closedBall_subset_closedBall' (by linarith)
  have hsub' := hsub.trans (closedBall_subset_closedBall (show 3*R/4 ≤ R by linarith))
  let b := path s f f' θ
  let c := path t F F' θ
  let d z := dist (g z (b z)) (c (p z))
  have hε : 0 ≤ h^10 := by positivity
  suffices hm : d y ≤ h^10 + h^10 by
    change dist (g _ (b y)) (c ((t.H.hole j).map w)) ≤ _
    rw [← hij.map w hw.le]
    refine (dist_triangle _ (g y (b y)) _).trans ?_
    have hy' := (hR' (hsub' (mem_closedBall_self h4.le))).1
    have h₁ := (hL (b y)).dist_le_mul _ hi' y hy'
    rw [dist_comm (s.center i)] at h₁
    exact (add_le_add ((h₁.trans (mul_le_mul_of_nonneg_left hy₀ L.2)).trans hl) hm).trans
      (by linarith only [hε])
  refine hk _ hs.toShape y d _ ?_ ?_ ?_
  · exact continuous_dist.comp_continuousOn
      (((hg.continuousOn (f:=b) (solve_continuous ..).continuousOn).mono
        (fun _ hz => (hR' (hsub' hz)).1)).prodMk
        ((show Continuous c from solve_continuous ..).comp_continuousOn
          (p.continuousOn.mono (fun _ hz => (hR' (hsub' hz)).2.2.1))))
  · intro z hz hdz
    obtain ⟨hzv, -, hzsrc, hzp⟩ := hR' (hsub' hz)
    have free : z ∈ s.H.free := by
      rw [s.H.mem_free]
      intro k hk
      have hd : dist z (s.center k) ≤ h^11 := hs.ball k hk
      have hk' : s.center k ∈ closedBall x R :=
        (dist_triangle _ z _).trans (by
          rw [dist_comm _ z]
          exact (add_le_add (hd.trans hsr) (hsub hz)).trans (by linarith))
      obtain ⟨hv, hu, -⟩ := hR' hk'
      obtain ⟨l, hk'⟩ := ha.forward k hu
      have eq : p (s.center k) = t.center l := hk'.center
      have he : g (s.center k) (b z) = c (p z) := by
        unfold b c
        rw [path_disk _ _ _ _ _ hk, path_disk _ _ _ _ _ (hk'.disk hk),
          mix_of_isometry (hg.isometry _ hv) hθ, e _ hv, e' _ hv, eq]
      apply hdz.not_ge
      unfold d
      rw [← he]
      exact (((hL _).dist_le_mul _ hzv _ hv).trans (mul_le_mul_of_nonneg_left hd L.2)).trans hl
    have free' : p z ∈ t.H.free := by
      rw [t.H.mem_free]
      intro l hl
      have hd : dist (p z) (t.center l) ≤ h^11 := ht.ball l hl
      have hl' : t.center l ∈ closedBall (p x) r :=
        (dist_triangle _ (p z) _).trans (by
          rw [dist_comm _ (p z)]
          exact (add_le_add (hd.trans htr) hzp).trans (by linarith))
      obtain ⟨k, hk⟩ := ha.backward l (hr' hl')
      have hz := hk.symm.disk hl
      rw [p.left_inv hzsrc] at hz
      exact s.H.mem_free.mp free k hz
    have hw : At c (p z) := on_solve _ _ _ free'
    exact ⟨free, (hg.sends z hzv b (on_solve _ _ _ free)).dist (hw.comp (p.holAt hzsrc))⟩
  · intro z hz
    have hzv := (hR' (hsub' hz)).1
    refine (dist_triangle _ (g z (f z)) _).trans (le_trans ?_ (le_add_of_nonneg_left hε))
    rw [(hg.isometry _ hzv).dist_eq, e _ hzv, dist_comm (F _)]
    exact add_le_add (hA ..) (hB ..)

end Alter

omit [CAT0 X] [CompleteSpace X] [WSpace X] [GoodMetric S] in
private lemma tiny_error {f g : S → X} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in tiny, ∀ s : Sample S, Thin s h →
      2 * π * ∑ i, dist (f (s.center i)) (g (s.center i)) * (3*h^10) < ε := by
  obtain ⟨D,hD⟩ := (isCompact_range (hf.dist hg)).bddAbove
  have hd : 0 ≤ D := dist_nonneg.trans (hD (mem_range_self (Classical.ofNonempty)))
  have ht : Tendsto (fun h => 2 * π * (1 * (3 * D * h))) tiny (𝓝 0) := by
    simpa using ((tiny_tendsto.const_mul (3*D)).const_mul (2*π))
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with h he s hs
  have := hs.pos
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) he
  calc
    _ ≤ ∑ _i : s.ι, D * (3*h^10) :=
      Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (hD (mem_range_self _)) (by positivity)
    _ = (Nat.card s.ι * h^9) * (3 * D * h) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs.card (by positivity)

theorem bridge {p : Patch S T} {K : Set S} {f f' : S → X} {F F' : T → Y}
    (a : Alter p K f f' F F') {u} (hu : K ⊆ interior u)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in tiny, ∀ (s : Sample S) (t : Sample T),
      Thin s h → Thin t h → Aligned p u s t →
      |(s.cost f' - s.cost f) - (t.cost F' - t.cost F)| < ε := by
  filter_upwards [a.matched hu, tiny_error a.cont a.cont' hε] with h hm he s t hs ht ha
  choose! q hq using ha.forward
  have qK i (hi : s.center i ∈ K) : p (s.center i) = t.center (q i) :=
    (hq i (interior_subset (hu hi))).center
  have mem i (hi : f (s.center i) ≠ f' (s.center i)) : s.center i ∈ K :=
    by_contra fun h => hi (a.same h)
  refine (matched_change s.H t.H (f ∘ s.center) _ _ _ q ⟨?_,?_,?_⟩ (fun _ => 3*h^10)
    (fun i hi => hm _ (mem i hi) hs ht ha i rfl _
      (hq i (interior_subset (hu (mem i hi)))))).trans_lt (he s hs)
  · intro i hi
    change F (t.center _) ≠ F' _
    rw [← qK i (mem i hi)]
    exact (a.eq_iff (mem i hi)).not.mp hi
  · intro i hi j hj h
    refine s.center_injective (p.injOn (a.source (mem i hi)) (a.source (mem j hj)) ?_)
    rw [qK i (mem i hi), qK j (mem j hj), h]
  · intro j hj
    change F (t.center j) ≠ F' _ at hj
    have hk : t.center j ∈ p '' K := by_contra fun h => hj (a.target_same h)
    obtain ⟨i,hi⟩ := ha.backward j (image_mono (hu.trans interior_subset) hk)
    have he : p (s.center i) = t.center j := hi.center
    have hk' : s.center i ∈ K := by
      rw [← he] at hk
      exact (p.injOn.mem_image_iff a.source (hi.source 0 (by simp; positivity))).mp hk
    rw [← he] at hj
    exact ⟨i, (a.eq_iff hk').not.mpr hj, t.center_injective ((qK i hk').symm.trans he)⟩

theorem stationary {f g : S → X}
    (hf : ∀ z, NiceAt f z) (hg : Continuous g)
    {K : Set S} (hK : IsCompact K) (hw : On f K) (he : EqOn f g Kᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in tiny, ∀ s : Sample S, Thin s h →
      s.cost f < s.cost g + ε := by
  obtain ⟨L,hL⟩ := lipschitz_compactSpace (fun z => (hf z).lipAt)
  have hopen : IsOpen {z | At f z} := isOpen_iff_mem_nhds.mpr (fun _ hz => At.eventually hz)
  obtain ⟨R,hR,hw⟩ := hK.exists_cthickening_subset_open hopen (fun _ hz => hw _ hz)
  obtain ⟨D,hD⟩ := path_bounded hL.continuous hL.continuous
  filter_upwards [tiny_error hL.continuous hg hε, kill S (half_pos hR) D,
    tiny_dom L 11 10, (tiny_pow 11).eventually (ge_mem_nhds (half_pos hR))]
    with h he' hk hlo hsr s hs
  refine lt_of_le_of_lt (residual (by norm_num) hs.room
    (b:=fun _ => 3*h^10) (fun _ => by positivity) ?_) (add_lt_add_right (he' s hs) _)
  intro i hi w hw'
  have hi' : s.center i ∈ K := by_contra fun h => hi (he h)
  let y := (s.H.hole i).map w
  have hy : dist y (s.center i) ≤ h^11 := hs.small i w hw'.le
  have hry : closedBall y (R/2) ⊆ cthickening R K :=
    (closedBall_subset_closedBall' (by linarith)).trans (closedBall_subset_cthickening hi' _)
  have clip (x z : S) (hd : dist x z ≤ h ^ 11) :
      dist (f x) (f z) ≤ h^10 := ((hL.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left hd L.2)).trans hlo
  let u := solve s.H (f ∘ s.center)
  suffices hm : dist (u y) (f y) ≤ h^10 + h^10 by
    change dist (f (s.center i)) (u y) ≤ _
    rw [dist_comm]
    exact ((dist_triangle _ (f y) _).trans (add_le_add hm (clip _ _ hy))).trans
      (by linarith [show 0 ≤ h^10 by positivity])
  refine hk _ hs.toShape y (fun z => dist (u z) (f z)) _
    ((solve_continuous ..).dist hL.continuous).continuousOn ?_ ?_
  · intro z hz hm
    have hfree : z ∈ s.H.free := by
      rw [s.H.mem_free]
      intro j hj
      apply hm.not_ge
      rw [dist_comm]
      unfold u
      rw [solve_disk _ _ _ hj]
      exact clip _ _ (hs.ball _ hj)
    exact ⟨hfree, (on_solve _ _ _ hfree).dist (hw (hry hz))⟩
  · intro z _
    have hd := hD s 0 z
    rw [path, seg_zero] at hd
    exact hd.trans (le_add_of_nonneg_left (by positivity))

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
