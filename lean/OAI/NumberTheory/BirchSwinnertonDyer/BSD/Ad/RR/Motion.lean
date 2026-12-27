module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Branch
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip

/-! # Holomorphic motions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

/-- Bi-regular at one point. Use on neighborhoods. -/
structure Bi {Y : Type} [MetricSpace Y] [Surface Y] (p : X × ℂ → Y) (x : X) (a : ℂ) : Prop where
  lip : LipAt p (x,a)
  left : HolAt (fun y => p (y,a)) x
  right : HolAt (fun b => p (x,b)) a

variable {x : X} {a : ℂ}

namespace Bi
variable {Y : Type} [MetricSpace Y] [Surface Y]
variable {Z : Type} [MetricSpace Z] [Surface Z]
variable {p q : X × ℂ → Y}

lemma congr (h : Bi p x a) (he : p =ᶠ[𝓝 (x,a)] q) : Bi q x a :=
  ⟨h.lip.congr he,
    h.left.congr (he.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)),
    h.right.congr (he.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))⟩

lemma post [GoodMetric Y] [GoodMetric Z] (h : Bi p x a) {f : Y → Z} (hf : HolAt f (p (x,a))) :
    Bi (fun v => f (p v)) x a :=
  ⟨hf.lipAt.comp h.lip,hf.comp_of_eq h.left rfl,hf.comp_of_eq h.right rfl⟩

lemma fst : Bi Prod.fst x a := ⟨LipschitzWith.prod_fst.lipAt, holAt_id, holAt_const⟩
lemma snd : Bi Prod.snd x a := ⟨LipschitzWith.prod_snd.lipAt, holAt_const, holAt_id⟩

lemma const {y : Y} : Bi (fun _ => y) x a := ⟨lipAt_const,holAt_const,holAt_const⟩

variable {f g : X × ℂ → ℂ}

lemma add (hf : Bi f x a) (hg : Bi g x a) : Bi (fun v => f v + g v) x a :=
  ⟨hf.lip.add hg.lip,hf.left.add hg.left,hf.right.add hg.right⟩

lemma mul (hf : Bi f x a) (hg : Bi g x a) : Bi (fun v => f v * g v) x a := by
  refine ⟨?_,hf.left.mul hg.left,hf.right.mul hg.right⟩
  have h : ContDiffAt ℝ 1 (fun v : ℂ × ℂ => v.1*v.2) (f (x,a), g (x,a)) := by fun_prop
  exact h.lipAt.comp_of_eq (hf.lip.prodMk hg.lip) rfl

end Bi

variable {c : X} {f g : X → ℂ}
variable [GoodMetric X]

private lemma local_move (hf : Branch c f) (hx : x ≠ c) (hg : HolAt g x)
    (hs : ¬ÉtAt f x → Safe f g x) :
    ∃ p : X × ℂ → X, (∀ᶠ y in 𝓝 x, p (y,0) = y) ∧
      ∀ᶠ v in 𝓝 (x,0), Bi p v.1 v.2 ∧ f (p v) = f v.1 + g v.1 * v.2 := by
  by_cases he : ÉtAt f x
  · obtain ⟨d,hd,rfl⟩ := he
    let u (v : X × ℂ) := d v.1 + g v.1 * v.2
    refine ⟨d.symm ∘ u, ?_, ?_⟩
    · filter_upwards [d.source_mem_nhds hd] with y hy
      simpa [u] using d.left_inv hy
    · have hu : ∀ᶠ v in 𝓝 (x,0), Bi u v.1 v.2 := by
        filter_upwards [continuousAt_fst.eventually (d.holAt hd).eventually,
          continuousAt_fst.eventually hg.eventually] with v h1 h2
        exact (Bi.fst.post h1).add ((Bi.fst.post h2).mul Bi.snd)
      filter_upwards [hu, hu.self_of_nhds.lip.continuousAt.eventually
        (d.target_mem_nhds (by simpa [u] using d.map_source hd))] with v hv h
      exact ⟨hv.post (d.symm.holAt h), d.right_inv h⟩
  obtain ⟨k,hk,hg'⟩ := hs he
  obtain ⟨n,a,_,hn,_,⟨t,ht,rfl⟩,_,eq⟩ := hf.coord hx
  obtain ⟨s,hs',hs0,e⟩ := root_one hn
  let u (v : X × ℂ) := 1 + k v.1 * v.2
  have hu : ∀ᶠ v in 𝓝 (x,0), Bi u v.1 v.2 := by
    filter_upwards [continuousAt_fst.eventually hk.eventually] with v hv
    exact Bi.const.add ((Bi.fst.post hv).mul Bi.snd)
  have hut : Tendsto u (𝓝 (x,0)) (𝓝 1) := by simpa [u] using hu.self_of_nhds.lip.continuousAt.tendsto
  let q (v : X × ℂ) := t v.1 * s (u v)
  have hq : ∀ᶠ v in 𝓝 (x,0), Bi q v.1 v.2 := by
    filter_upwards [hu,hut.eventually hs'.eventually, continuousAt_fst.eventually
      (t.holAt ht).eventually] with v hv h1 h2
    exact (Bi.fst.post h2).mul (hv.post h1)
  have hqt : Tendsto q (𝓝 (x,0)) (𝓝 (t x)) := by
    simpa [q,u,hs0] using hq.self_of_nhds.lip.continuousAt.tendsto
  have hp : Tendsto (t.symm ∘ q) (𝓝 (x,0)) (𝓝 x) := by
    simpa [ht] using (t.symm.continuousAt (t.map_source ht)).tendsto.comp hqt
  refine ⟨t.symm ∘ q, ?_, ?_⟩
  · filter_upwards [t.source_mem_nhds ht] with y hy
    simpa [q,u,hs0] using t.left_inv hy
  filter_upwards [hq, hqt.eventually (t.target_mem_nhds (t.map_source ht)), hut.eventually e,
    hp.eventually eq, continuousAt_fst.eventually eq, continuousAt_fst.eventually hg']
    with v hv ht' he' hp' hx' hg'
  refine ⟨hv.post (t.symm.holAt ht'), ?_⟩
  rw [sub_eq_iff_eq_add.mp hp', hg', Function.comp_apply, t.right_inv ht']
  unfold q
  rw [mul_pow, he', ← mul_assoc, ← hx']
  unfold u
  ring

private def move (c : X) (f g : X → ℂ) (r : ℝ) (v : X × ℂ) : X :=
  letI : Nonempty X := ⟨c⟩
  Classical.epsilon (Trail c f v.1 (g v.1) r) v.2

private def Works (c : X) (f g : X → ℂ) (r : ℝ) (x : X) :=
  move c f g r (x,0) = x ∧ ∀ z ∈ ball 0 r, Bi (move c f g r) x z ∧
    move c f g r (x,z) ≠ c ∧ f (move c f g r (x,z)) = f x + g x * z

private lemma works_local (hf : Branch c f) (hx : x ≠ c) (hg : HolAt g x)
    (hs : ¬ÉtAt f x → Safe f g x) :
    ∃ s ∈ 𝓝 x, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y ∈ s, Works c f g r y := by
  obtain ⟨p,h0,h⟩ := local_move hf hx hg hs
  have hn := h.self_of_nhds.1.lip.continuousAt.eventually_ne (y:=c)
    (by rw [h0.self_of_nhds]; exact hx)
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp (h.and hn)
  obtain ⟨s,hsub,ho,hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hu h0)
  obtain ⟨t,ht,hv⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨s,ho.mem_nhds hx,?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht] with r hr
  have hp (y : X) (hy : y ∈ s) z (hz : z ∈ ball (0:ℂ) r) :=
    h (show (y,z) ∈ u ×ˢ v from ⟨(hsub hy).1,hv (ball_subset_ball hr.2.le hz)⟩)
  have he (y : X) (hy : y ∈ s) : EqOn (fun z => p (y,z)) (fun z => move c f g r (y,z)) (ball 0 r) := by
    have ht : Trail c f y (g y) r (fun z => p (y,z)) :=
      ⟨(hsub hy).2, fun z hz => (hp y hy z hz).1.1.right,
        fun z hz => (hp y hy z hz).2, fun z hz => (hp y hy z hz).1.2⟩
    exact Trail.unique hf ht (Classical.epsilon_spec ⟨_,ht⟩)
  intro y hy
  refine ⟨(he y hy (mem_ball_self hr.1)).symm.trans (hsub hy).2, fun z hz => ?_⟩
  rw [← show p (y,z) = move c f g r (y,z) from he y hy hz]
  refine ⟨(hp y hy z hz).1.1.congr ?_, (hp y hy z hz).2, (hp y hy z hz).1.2⟩
  filter_upwards [(ho.prod isOpen_ball).mem_nhds
    (show (y,z) ∈ s ×ˢ ball 0 r from ⟨hy,hz⟩)] with w hw using he w.1 hw.1 hw.2

/-- Compact uniformization via eventual conditions. -/
lemma compact_eventually {Y : Type*} [TopologicalSpace Y] {ι : Type*} {l : Filter ι}
    {K : Set Y} (hK : IsCompact K) {P : ι → Y → Prop}
    (h : ∀ y ∈ K, ∃ s ∈ 𝓝 y, ∀ᶠ i in l, ∀ z ∈ s, P i z) :
    ∀ᶠ i in l, ∀ y ∈ K, ∀ᶠ z in 𝓝 y, P i z := by
  refine hK.induction_on (p:=fun t => ∀ᶠ i in l, ∀ y ∈ t, ∀ᶠ z in 𝓝 y, P i z)
    (by simp) (fun _ _ hs hh => hh.mono (fun _ h y hy => h y (hs hy))) ?_ ?_
  · intro _ _ hs ht
    filter_upwards [hs,ht] with i hs ht y hy using hy.elim (hs y) (ht y)
  · intro y hy
    obtain ⟨s,hs,h⟩ := h y hy
    refine ⟨interior s, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hs), ?_⟩
    filter_upwards [h] with i h z hz
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] using h

/-- An affine spray: a motion of the surface parameterized by a disk,
holomorphic near K, whose f-projection is linear in the parameter. -/
structure Spray (c : X) (K : Set X) where
  f : X → ℂ
  g : X → ℂ
  branch : Branch c f
  g_hol : ∀ x ∈ K, HolAt g x
  r : ℝ
  pos : 0 < r
  m : X × ℂ → X
  law : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, m (y,0) = y ∧ ∀ z ∈ ball 0 r,
    Bi m y z ∧ m (y,z) ≠ c ∧ f (m (y,z)) = f y + g y * z

variable {K : Set X}

lemma spray_exists [ConnectedSpace X] [CompactSpace X]
    (hK : IsCompact K) (hc : c ∉ K) (hx : x ∈ K) :
    ∃ s : Spray c K, s.g x ≠ 0 := by
  have hxc := ne_of_mem_of_not_mem hx hc
  obtain ⟨f,hf,h0,he⟩ := branch_exists hxc
  obtain ⟨g,hg,hx',hs⟩ := safe_exists hxc hf h0 he hK hc
  have hK' y (hy : y ∈ K) := hg y (ne_of_mem_of_not_mem hy hc)
  obtain ⟨r,hr,h⟩ := (eventually_mem_nhdsWithin.and (compact_eventually hK (fun y hy =>
    works_local hf (ne_of_mem_of_not_mem hy hc) (hK' y hy) (hs y hy)))).exists
  exact ⟨⟨f,g,hf,hK',r,hr,move c f g r,h⟩,hx'⟩

namespace Spray
variable (s : Spray c K)

section
omit [GoodMetric X]

lemma center (hx : x ∈ K) : s.m (x,0) = x := (s.law x hx).self_of_nhds.1

lemma bi (hx : x ∈ K) (ha : ‖a‖ < s.r) : Bi s.m x a :=
  ((s.law x hx).self_of_nhds.2 a (mem_ball_zero_iff.mpr ha)).1

lemma around (hx : x ∈ K) (ha : ‖a‖ < s.r) :
    ∀ᶠ v in 𝓝 (x,a), Bi s.m v.1 v.2 := by
  filter_upwards [continuousAt_fst.eventually (s.law x hx),
    continuousAt_snd.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ha))]
    with v hv ha using (hv.2 _ ha).1

lemma trail (hx : x ∈ K) : Trail c s.f x (s.g x) s.r (fun a => s.m (x,a)) :=
  let h := (s.law x hx).self_of_nhds
  ⟨h.1, fun a ha => (h.2 a ha).1.right, fun a ha => (h.2 a ha).2.1, fun a ha => (h.2 a ha).2.2⟩

lemma lift (hx : x ∈ K) (ha : ‖a‖ < s.r) : s.f (s.m (x,a)) = s.f x + s.g x * a :=
  (s.trail hx).lift a (mem_ball_zero_iff.mpr ha)

lemma ét (hx : x ∈ K) (hg : s.g x ≠ 0) : ÉtAt s.f x := by
  simpa [s.center hx] using (s.trail hx).ét s.branch hg (mem_ball_self s.pos)

lemma distance (hK : IsCompact K) :
    ∃ C ≥ (0:ℝ), ∀ x ∈ K, ∀ a, ‖a‖ ≤ s.r / 2 → dist x (s.m (x,a)) ≤ C * ‖a‖ := by
  obtain ⟨C,h⟩ := lipschitz_compact (hK.prod (isCompact_closedBall 0 (s.r/2)))
    (fun v hv => (s.bi hv.1
      ((mem_closedBall_zero_iff.mp hv.2).trans_lt (half_lt_self s.pos))).lip)
  refine ⟨C,C.coe_nonneg,fun x hx a ha => ?_⟩
  have := h.dist_le_mul (x,0) ⟨hx,mem_closedBall_self (half_pos s.pos).le⟩
    (x,a) ⟨hx,mem_closedBall_zero_iff.mpr ha⟩
  simpa [s.center hx,Prod.dist_eq] using this

end

lemma reachable (hx : x ∈ K) (hg : s.g x ≠ 0) :
    ∃ C : ℝ, ∀ᶠ v in 𝓝 (x,x), v.1 ∈ K →
      ∃ a, ‖a‖ < s.r/2 ∧ s.m (v.1,a) = v.2 ∧ ‖a‖ ≤ C * dist v.1 v.2 := by
  let b (v : X × X) := (s.f v.2 - s.f v.1) / s.g v.1
  have he (y) : b (y,y) = 0 := by simp [b]
  have hf := (s.ét hx hg).holAt
  have hg' := s.g_hol x hx
  have ht : Tendsto b (𝓝 (x,x)) (𝓝 0) := by
    rw [← he x]
    exact ((hf.continuousAt.comp continuousAt_snd).sub (hf.continuousAt.comp continuousAt_fst)).div
      (hg'.continuousAt.comp continuousAt_fst) hg
  have hm : Tendsto (fun v => s.m (v.1,b v)) (𝓝 (x,x)) (𝓝 x) := by
    simpa [s.center hx] using! ((s.bi hx (a:=0) (by simpa using s.pos)).lip.continuousAt.tendsto.comp
      (continuousAt_fst.tendsto.prodMk_nhds ht))
  obtain ⟨C,u,hu,hC⟩ := hf.lipAt
  obtain ⟨p,hp,ep⟩ := s.ét hx hg
  obtain ⟨D,hD,hD'⟩ := exists_between (norm_pos_iff.mpr hg)
  refine ⟨C/D, ?_⟩
  filter_upwards [continuousAt_fst.eventually hu,
    continuousAt_fst.eventually (hg'.continuousAt.norm.eventually (lt_mem_nhds hD')),
    continuousAt_snd.eventually hu,
    continuousAt_snd.eventually (p.source_mem_nhds hp), hm.eventually (p.source_mem_nhds hp),
    ht.eventually (ball_mem_nhds _ (half_pos s.pos))]
    with v h1 (h2 : D < ‖s.g v.1‖) h3 h4 h5 h6 hv
  have hb := mem_ball_zero_iff.mp h6
  refine ⟨b v,hb,p.injOn h5 h4 ?_, ?_⟩
  · rw [ep, s.lift hv (hb.trans (half_lt_self s.pos))]
    unfold b
    rw [mul_div_cancel₀ _ (norm_pos_iff.mp (hD.trans h2))]
    abel
  · unfold b
    rw [norm_div, ← dist_eq_norm_sub, div_mul_eq_mul_div, dist_comm (s.f _)]
    exact div_le_div₀ (by positivity) (hC.dist_le_mul _ h1 _ h3) hD h2.le

end Spray

lemma slides [CompactSpace X] [ConnectedSpace X] (hK : IsCompact K) (hc : c ∉ K) :
    ∃ C : ℝ, ∃ r > (0:ℝ), ∀ z ∈ K, ∀ y, dist z y < r →
      ∃ φ, HolOn φ K ∧ φ z = y ∧ ∀ x ∈ K, dist x (φ x) ≤ C * dist z y := by
  let P (C : ℝ) (z : X) := z ∈ K → ∀ y, dist z y < C⁻¹ →
      ∃ φ, HolOn φ K ∧ φ z = y ∧ ∀ x ∈ K, dist x (φ x) ≤ C * dist z y
  suffices h : ∀ᶠ C in atTop, ∀ x ∈ K, ∀ᶠ z in 𝓝 x, P C z by
    obtain ⟨C,hC,h⟩ := ((eventually_gt_atTop 0).and h).exists
    exact ⟨C,_,inv_pos.mpr hC, fun z hz => (h z hz).self_of_nhds hz⟩
  apply compact_eventually hK
  intro x hx
  obtain ⟨s,hs⟩ := spray_exists hK hc hx
  obtain ⟨D,hD,hd⟩ := s.distance hK
  obtain ⟨L,h⟩ := s.reachable hx hs
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ball x (r/2), ball_mem_nhds _ (half_pos hr), ?_⟩
  filter_upwards [eventually_ge_atTop (D*L),
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds (half_pos hr))] with C hC hC' z hz hzK y hy
  have hy' : (z,y) ∈ ball (x,x) r := by
    rw [mem_ball, Prod.dist_eq]
    have hz' := mem_ball.mp hz
    exact max_lt (hz'.trans (half_lt_self hr)) (show dist y x < r by
      linarith [dist_triangle y z x,dist_comm y z])
  obtain ⟨a,ha,he,hle⟩ := h hy' hzK
  refine ⟨fun w => s.m (w,a), fun w hw => (s.bi hw (ha.trans (half_lt_self s.pos))).left,
    he, fun w hw => (hd w hw a ha.le).trans ?_⟩
  calc
    _ ≤ D*(L*dist z y) := mul_le_mul_of_nonneg_left hle hD
    _ ≤ _ := by rw [← mul_assoc]; gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
