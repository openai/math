module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Bud
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakAny
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.UnitMDS
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.Profile.ZoomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pair
import OAI.NumberTheory.Langlands.Profile.Cover

/-!
# Outer upgrade from budding

Budget a large penalty k for distance in the price; apply budding
with two slightly enlarged strips; use translations to eliminate
the remaining miss.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup Profile Filter Set Function
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {ι : Type} [LinearOrder ι] {S : Space} (T : Forum G ι S)

private lemma smul_profile (x : Strip G) {a : ℝ} (ha : 0 < a) :
    a.toNNReal • x.profile = x.cell.strip (a * x.age) := by
  ext z
  by_cases h : z ∈ x.cell.set <;>
    simp [Cell.strip_apply,Strip.profile_apply, h, Real.coe_toNNReal _ ha.le,
      (mul_pos ha x.pos).le]

variable [T2Space G]

/-- Paying even with the distance penalty. -/
private lemma priced (weak : T.Weak) (p : Pack) (x : Strip G)
    {ε k : ℝ} (he : 0 < ε) (hk : 0 < k) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, ∃ N,
      T.gauge i N + ENNReal.ofReal
        (2*k * dist (T.slot p (.single i (a.toNNReal • x.profile))) N)
      ≤ ENNReal.ofReal (a * (x.profile.moment + ε)) := by
  have xp := x.pos
  have pp := p.size_pos
  let c := 2*k / p.size
  have cp : 0 < c := by unfold c; positivity
  have eq : c * p.size = 2*k := div_mul_cancel₀ _ pp.ne'
  let δ := ε / (x.age * (1+c))
  have d : 0 < δ := by unfold δ; positivity
  have en : δ * (x.age * (1+c)) = ε := div_mul_cancel₀ _ (by positivity)
  have t : Tendsto (fun a => a * x.age) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuousWithinAt_id (s := Ioi 0) (x := (0:ℝ))).tendsto.mul_const x.age
    · filter_upwards [eventually_mem_nhdsWithin] with a h
      exact mul_pos h xp
  filter_upwards [t.eventually (T.weak_any weak p x.cell δ d),
    eventually_mem_nhdsWithin] with a paid ha i
  change 0 < a at ha
  obtain ⟨N,loss,fee⟩ := paid i
  rw [← smul_profile x ha] at loss fee
  rw [moment_smul,Real.coe_toNNReal _ ha.le] at fee
  refine ⟨N,(add_le_add fee le_rfl).trans ?_⟩
  have := moment_nonneg x.profile
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← eq, ← en]
  apply ENNReal.ofReal_le_ofReal
  linear_combination c * loss

variable [SecondCountableTopology G]

omit [T2Space G] in
private lemma slot_cover (W : Cell G) (p : Pack) (i : ι)
    {N : S.pred Mat.one} {X B F : Profile G} {δ : ℝ}
    (margin : ∀ z ∈ W.set, ∀ u ∈ support B, B u * scale z + δ ≤ X (z⁻¹ * u))
    (loss : (X-F).mass < W.area * δ)
    (zslot : ∀ z ∈ W.set, T.slot p (.single i (F.zoom z)) ≤ N) :
    T.slot p (.single i B) ≤ N := by
  refine zoom_cover (p := fun A => T.slot p (.single i A) ≤ N)
    W.isOpen.measurableSet W.jordanSet.measure_lt_top.ne margin loss ?_ ?_ ?_ ?_
  · simp [T.mds.zero]
  · intro a b ha hb
    rw [MP.single_sup,T.slot_sup]
    exact sup_le ha hb
  · have : OrderClosedTopology (S.pred Mat.one) := RankMetric.orderClosedTopology _
    exact isClosed_le ((T.mds.interp p).continuous.comp
      (isometry_iff_dist_eq.mpr (MP.dist_single i)).continuous) continuous_const
  · intro z hz
    exact (T.mds.mono p (Finsupp.single_le_single.mpr inf_le_right)).trans (zslot z hz)

public theorem Forum.strong_of_bud (weak : T.Weak) (bud : T.slots.Bud T.gauge) :
    T.Strong := by
  intro q c _ ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (2*q.size)
  let p : Pack := ⟨n+1,q.copy⟩
  have wide : 2*q.size < p.size := hn.trans (by simp [p,Pack.size,Pack.width,levelWidth])
  have qp := q.size_pos
  have ne : p.wire ≠ q.wire := by
    rw [Ne, Pack.wire_inj]
    intro h
    rw [h] at wide
    linarith
  let b : Strip G := ⟨c,1,zero_lt_one⟩
  obtain ⟨x,y,W,ym,yt,δ,d,room⟩ := fuller_pair b (half_pos he)
  let r := x.profile.moment + ε/2
  let t := y.profile.moment + ε/2
  have rp := add_pos_of_nonneg_of_pos (moment_nonneg x.profile) (half_pos he)
  have tp := add_pos_of_nonneg_of_pos (moment_nonneg y.profile) (half_pos he)
  obtain ⟨k,kp,kx,ky⟩ : ∃ k > 0, p.size * r < k * (W.area * δ) ∧ q.size * t < k * (ε/2) := by
    obtain ⟨k,h⟩ := exists_gt (max 0 (max (p.size*r / (W.area*δ)) (q.size*t / (ε/2))))
    simp only [max_lt_iff] at h
    obtain ⟨kp,kx,ky⟩ := h
    exact ⟨k,kp,(div_lt_iff₀ (mul_pos W.area_pos d)).mp kx,
      (div_lt_iff₀ (half_pos he)).mp ky⟩
  have small (x : Strip G) {v : ℝ} (h : 0 < v) :
      ∀ᶠ a : ℝ in 𝓝[>] 0, (a.toNNReal • x.profile).mass < v := by
    simp only [mass_smul]
    have t : Tendsto (fun a : ℝ => (a.toNNReal:ℝ) * x.profile.mass) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (show Continuous (fun a : ℝ => (a.toNNReal:ℝ) * x.profile.mass)
        by fun_prop).continuousAt.tendsto (x := 0)
    exact t.eventually (gt_mem_nhds h)
  filter_upwards [eventually_mem_nhdsWithin,
    priced T weak p x (half_pos he) kp, priced T weak q y (half_pos he) kp,
    small x (sub_pos.mpr wide),small y qp] with a ha paidX paidY xsmall ysmall i
  change 0 < a at ha
  let X := a.toNNReal • x.profile
  have xm : X.mass + 2*q.size < p.size := lt_sub_iff_add_lt.mp xsmall
  have xmp : X.mass < p.size := by linarith only [xm,qp]
  obtain ⟨F,N,fx,loss,fee,len,keep⟩ :=
    bud (r := a*r) (t := a*t) ne xmp ysmall kp
      (mul_pos ha rp).le (mul_pos ha tp).le (paidX i) (paidY i)
  have bs : c.strip a = a.toNNReal • b.profile := by
    rw [smul_profile b ha, show b.age = 1 from rfl,mul_one]
  rw [bs]
  refine ⟨N, ?_, ?_, fee.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · apply slot_cover T W q i (X := X) (F := F) (δ := a*δ)
    · intro z hz u hu
      have bu : u ∈ support b.profile := fun h => hu (by rw [Profile.smul_apply,h]; simp)
      simp only [X,Profile.smul_apply,Real.coe_toNNReal _ ha.le]
      linear_combination a * (room z hz).2.2 u bu
    · rw [mass_sub_of_le fx]
      refine lt_of_mul_lt_mul_left ?_ kp.le
      linear_combination loss + a * kx
    · intro z hz
      apply keep
      · exact (add_lt_add_right
          (mul_lt_mul_of_pos_right (room z hz).1 qp) _).trans xm
      · unfold X
        rw [zoom_smul]
        intro u
        simp only [Profile.smul_apply,Real.coe_toNNReal _ ha.le]
        exact mul_le_mul_of_nonneg_left ((room z hz).2.1 u) ha.le
  · rw [mass_smul,Real.coe_toNNReal _ ha.le,Strip.mass_profile] at len ⊢
    apply le_of_mul_le_mul_right _ kp
    linear_combination len + a * ky.le + a*k * ym.le
  · rw [moment_smul,Real.coe_toNNReal _ ha.le]
    unfold t
    linear_combination a * yt.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
