module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
import Mathlib.Order.Monotone.Union
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic

/-!
# Causality in normal neighborhoods

We use the world function as a temporal test. Its differential comes from
Gauss' lemma. This identifies the future in normal coordinates, so in
particular causal paths can be replaced by broken geodesics. Two segments
that would form a corner allow a chronological shortcut by the open timelike
cone. We give the path-level consequence (an achronal arc lifts to the affine
parameter on a single null geodesic), including pauses and half-open domains,
without global causality assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

noncomputable section
section
open Set Filter
open scoped ContDiff Matrix Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable [GeoAPI] [PathTheory] [PushAPI] [ConnectAPI] [GaussAPI]

namespace NormalAux

-- Keep the same context for private lemmas.

set_option linter.unusedSectionVars false

variable {M : Mfd 4} {g : Lor M} {U : Set M}

/-! ### The world function -/

theorem world_comm (hn : g.Normal U)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    g.world U x y = g.world U y x := by
  have neg (p : Tangent M) : g.normSq (-p) = g.normSq p := by
    change bil _ (-p.vec) (-p.vec) = _
    rw [bil_neg_left, bil_neg_right, neg_neg]
    rfl
  rw [world, world, hn.log_swap hx hy, neg, (hn.lives_log hx hy).normSq_flow hn.toRegular]

lemma metric {k : ℕ∞ω} (hg : g.Regular (k + 1) U) {x : M} (hx : x ∈ U) :
    M.IsMetricAt k g.mat x :=
  ⟨(hg.of_le le_self_add).smooth _ hx,
   eventually_of_mem (hg.isOpen.mem_nhds hx) fun _ hy ↦ (hg.good _ hy).isSymm,
   (hg.good _ hx).det_ne⟩

lemma log_left (hn : g.Normal U)
    {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    CdAt M (M.TM hn.reg₂) k (fun z ↦ g.log U z y) x := by
  have idk : CdAt M M k id x :=
    (hg.reg.cdAt (hg.isOpen.mem_nhds hx)).of_le (le_self_add.trans le_self_add)
  exact CdAt.comp (N := M ×ᵐ M) (f := fun z ↦ (z, y)) x (hn.cdAt_log_of_regular hg hk hk' hx hy)
    (idk.prodMk (cdAt_const (y := y)))

theorem world_smooth (hn : g.Normal U)
    {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    CdAt M line k (fun z ↦ g.world U z y) x := by
  have m : M.IsMetricAt k g.mat (g.log U x y).base := metric hg hx
  exact CdAt.comp x (m.cdAt_half_normSq hn.reg₂) (log_left hn hg hk hk' hx hy)

theorem world_cdAt (hn : g.Normal U)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    CdAt M line 1 (fun z ↦ g.world U z y) x := by
  exact world_smooth hn hn.toRegular le_rfl (by decide) hx hy

theorem world_jac (hn : g.Normal U)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) (v : V 4) :
    (jac M line (fun z ↦ g.world U z y) x *ᵥ v) 0 =
      -bil (g.mat x) (g.log U x y).vec v := by
  have hg := hn.toRegular
  let L := fun z ↦ g.log U z y
  have hL : CdAt M (M.TM hn.reg₂) 1 L x := log_left hn hg le_rfl (by decide) hx hy
  let a := jac M (M.TM hn.reg₂) L x *ᵥ v
  have hl : g.Lives U (L x) 1 := hn.lives_log hx hy
  -- Vary the initial endpoint, keeping the final endpoint fixed.
  have hbase : ((vprod 4 4).symm a).1 = v := by
    have hb := Tangent.cd_base hn.reg₂ (hn.reg₂.of_le (show 1 ≤ 2 by decide)) (L x)
    rw [← Tangent.jac_base_mulVec hn.reg₂ (L x)]
    unfold a
    rw [Matrix.mulVec_mulVec, ← jac_comp x hb hL,
      show Tangent.base ∘ L = id from rfl, jac_id, Matrix.one_mulVec]
  have hexp : jac (M.TM hn.reg₂) M (g.exp U) (L x) *ᵥ a = 0 := by
    have eq : g.exp U ∘ L =ᶠ[𝓝 x] fun _ ↦ y :=
      eventually_of_mem (hn.isOpen.mem_nhds hx) fun _ hz ↦ hn.exp_log hz hy
    unfold a
    rw [Matrix.mulVec_mulVec, ← jac_comp x (hl.cdAt_exp_one hg) hL,
      jac_congr eq, jac_const, Matrix.zero_mulVec]
  have e := hg.gauss hl a
  rw [hexp, bil_zero_right, hbase, bil_add_right] at e
  have m : M.IsMetricAt 1 g.mat (L x).base := metric hg hx
  change (jac M line ((fun q ↦ bil (g.mat q.base) q.vec q.vec / 2) ∘ L) x *ᵥ v) 0 = _
  rw [jac_comp x (m.cdAt_half_normSq hn.reg₂) hL,
    ← Matrix.mulVec_mulVec, m.jac_half_normSq]
  exact eq_neg_of_add_eq_zero_right e.symm

/-! ### Identifying the causal relations -/

variable {x y z : M}

lemma cont_vec (hn : g.Normal U) (hx : x ∈ U) (hy : y ∈ U) :
    ContinuousAt (fun z ↦ (g.log U x z).vec) y :=
  (Tangent.isEmbedding_fiber x).isInducing.continuousAt_iff.mpr
    ((hn.continuousAt_log hx hy).tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id))

lemma flow_log (hn : g.Normal U) (hx : x ∈ U) (hy : y ∈ U) :
    g.flow U (g.log U x y) 1 = -g.log U y x := by
  rw [hn.log_swap hx hy]
  exact Tangent.ext rfl (neg_neg _).symm

lemma time_swap (hn : g.Normal U) (hx : x ∈ U) (hy : y ∈ U) :
    g.Time (g.log U x y) ↔ g.time y (-(g.log U y x).vec) := by
  rw [← (hn.lives_log hx hy).flow_time_iff hn.toRegular, flow_log hn hx hy]
  exact Iff.rfl

lemma negative (hn : g.Normal U) (hx : x ∈ U) (h : g.IsCausal (g.log U x y)) :
    g.world U x y < 0 ↔ g.Time (g.log U x y) := by
  rw [world, div_lt_iff₀ (zero_lt_two : 0 < (2 : ℝ)), zero_mul]
  exact ⟨(hn.good _ hx).time_of_causal h, (hn.good _ hx).neg⟩

/-- The open exp-past of y propagates backwards on causal paths.
At a hypothetical exit point, the world function is still strictly
negative by monotonicity in the closure. -/
lemma propagate (hn : g.Normal U) (hy : y ∈ U)
    (h : g.Causal U x z) (hz : g.Time (g.log U z y)) :
    g.Time (g.log U x y) := by
  -- Use the reversed log to take closures in a fixed tangent space.
  let F w := -(g.log U y w).vec
  have hF {w} (hw : w ∈ U) : ContinuousAt F w := (cont_vec hn hy hw).neg
  let S := {v | g.time y v}
  let V := U ∩ F ⁻¹' S
  have hv : IsOpen V := isOpen_iff_mem_nhds.mpr fun w hw ↦
    inter_mem (hn.isOpen.mem_nhds hw.1) (hF hw.1 ((hn.good _ hy).isOpen_time.mem_nhds hw.2))
  have causal {w} (hw : w ∈ U ∩ closure V) : g.IsCausal (g.log U w y) := by
    rw [← (hn.lives_log hw.1 hy).flow_causal_iff hn.toRegular, flow_log hn hw.1 hy]
    change F w ∈ {v | (g.cone y).causal v}
    rw [← (hn.good _ hy).closure_time]
    exact closure_mono (image_subset_iff.mpr inter_subset_right)
      (mem_closure_image (hF hw.1) hw.2)

  suffices x ∈ V from (time_swap hn this.1 hy).mpr this.2
  by_contra hx
  obtain ⟨w, hf, -, hw⟩ := h.enter hv hx
    ⟨h.right_mem, (time_swap hn h.right_mem hy).mp hz⟩
  have le : g.world U w y ≤ g.world U z y := by
    apply hw.test_le (f := fun p ↦ g.world U p y)
    intro p hp
    refine ⟨world_cdAt hn hp.1 hy, fun v hv ↦ ?_⟩
    rw [world_jac hn hp.1 hy]
    exact neg_nonneg.mpr ((hn.good _ hp.1).bil_causal (causal hp) hv)
  rw [hv.frontier_eq] at hf
  have lt := le.trans_lt ((negative hn h.right_mem (causal hw.right_mem)).mpr hz)
  have t := (negative hn hw.left_mem.1 (causal hw.left_mem)).mp lt
  exact hf.2 ⟨hw.left_mem.1, (time_swap hn hw.left_mem.1 hy).mp t⟩

lemma via_exp (hn : g.Normal U) (hx : x ∈ U) (hy : y ∈ U) {P : M → Prop}
    (h : ∀ᶠ z in 𝓝 y, P z) :
    ∀ᶠ v in 𝓝 (g.log U x y).vec, ∃ z ∈ U, P z ∧ g.log U x z = ⟨x, v⟩ := by
  have hl := hn.lives_log hx hy
  have hf : Tendsto (Tangent.mk x) (𝓝 (g.log U x y).vec) (𝓝 (g.log U x y)) :=
    (Tangent.isEmbedding_fiber x).continuous.continuousAt
  rw [← hn.exp_log hx hy] at h
  filter_upwards [hf.eventually (hl.eventually_phase hn.toRegular),
    ((hl.continuousAt_exp hn.toRegular).tendsto.comp hf).eventually h] with v hv hv'
  exact ⟨g.exp U ⟨x, v⟩, hv.pos_mem, hv', hn.log_exp hv⟩

theorem causal_iff (hn : g.Normal U)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    g.Causal U x y ↔ g.IsCausal (g.log U x y) := by
  refine ⟨fun h ↦ ?_, hn.causal_of_log hx hy⟩
  -- With z tending to y from its timelike future, log x z will be timelike,
  -- hence causal in the limit.
  change (g.log U x y).vec ∈ {v | (g.cone x).causal v}
  rw [← (hn.good _ hx).closure_time, mem_closure_iff_frequently]
  apply (cont_vec hn hx hy).tendsto.frequently
  intro hnots
  have freq : (g.log U y y).vec ∈ closure {v | (g.cone y).time v} := by
    rw [(hn.good _ hy).closure_time, hn.log_self hy]
    exact (g.cone _).causal_zero
  apply (mem_closure_iff_frequently.mp freq)
  filter_upwards [via_exp hn hy hy hnots] with v hv tv
  obtain ⟨z, hz, hnot, he⟩ := hv
  exact hnot (propagate hn hz h (he.symm ▸ tv))

theorem chron_iff (hn : g.Normal U)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    g.Chron U x y ↔ g.Time (g.log U x y) := by
  refine ⟨fun h ↦ ?_, hn.chron_of_log hx hy⟩
  -- The log should be interior to the cone by openness of chronology.
  change (g.log U x y).vec ∈ {v | (g.cone x).time v}
  rw [← (hn.good _ hx).interior_causal, mem_interior_iff_mem_nhds]
  filter_upwards [via_exp hn hx hy (h.eventually_right hn.toGoodOn hn.isOpen)] with v hv
  obtain ⟨z, hz, hc, he⟩ := hv
  have hh := (causal_iff hn hx hz).mp (hc.causal hn.toGoodOn)
  rw [he] at hh
  exact hh

theorem world_neg_iff (hn : g.Normal U)
    {x y : M} (h : g.Causal U x y) :
    g.world U x y < 0 ↔ g.Chron U x y := by
  rw [chron_iff hn h.left_mem h.right_mem]
  exact negative hn h.left_mem ((causal_iff hn h.left_mem h.right_mem).mp h)

theorem world_temporal (hn : g.Normal U)
    {x y : M} (h : g.Chron U x y) :
    g.TemporalAt (fun z ↦ g.world U z y) x := by
  refine ⟨world_cdAt hn h.left_mem h.right_mem, fun v hv nv ↦ ?_⟩
  rw [world_jac hn h.left_mem h.right_mem]
  exact neg_pos.mpr ((hn.good _ h.left_mem).bil_time_causal
    ((chron_iff hn h.left_mem h.right_mem).mp h) hv nv)

lemma push (hg : g.Regular 2 U) : g.PushUp U :=
  (hg.of_le (by decide)).pushUp

theorem world_strict (hn : g.Normal U)
    {x y z : M} (hxz : g.Causal U x z) (hzy : g.Chron U z y) (hne : x ≠ z) :
    g.world U x y < g.world U z y := by
  let S := {p | g.Chron U p y}
  have sub : S ⊆ U := fun _ h ↦ Chron.left_mem h
  have h : g.Causal S x z := by
    obtain ⟨γ, hc, hm, rfl, rfl⟩ := hxz
    exact ⟨γ, hc, fun t ht ↦ (push hn.toRegular).right
      (hc.causal_of_le hm ht.2 (Icc_subset_Icc ht.1 le_rfl)) hzy, rfl, rfl⟩
  exact h.temporal_lt (τ := fun p ↦ g.world U p y) (hn.toGoodOn.mono sub)
    (fun _ hp ↦ world_temporal hn hp) hne

/-! ### Broken geodesics -/

lemma smaller (hg : g.Regular 2 U) (hx : x ∈ U) :
    ∃ W, g.Normal W ∧ W ⊆ U ∧ x ∈ W := by
  obtain ⟨W, hn, hx, hs⟩ := hg.exists_normal hx univ_mem
  exact ⟨W, hn, hs.trans inter_subset_left, hx⟩

theorem causal_induction (hg : g.Regular 2 U)
    (R : M → M → Prop)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (edge : ∀ p, g.IsCausal p → g.Lives U p 1 → R p.base (g.exp U p))
    {x y : M} (h : g.Causal U x y) : R x y := by
  apply h.of_local R trans
  intro z hz
  obtain ⟨W, hn, hs, hi⟩ := smaller hg hz
  refine ⟨W, hn.isOpen.mem_nhds hi, ?_⟩
  rw [inter_eq_self_of_subset_right hs]
  intro a b k
  have hl := hn.lives_log k.left_mem k.right_mem
  have e : g.exp U (g.log W a b) = b :=
    (hl.pos_mono hg hs).trans (hn.exp_log k.left_mem k.right_mem)
  rw [← e]
  exact edge _ ((causal_iff hn k.left_mem k.right_mem).mp k) (hl.mono hs)

theorem chron_induction (hg : g.Regular 2 U)
    (R : M → M → Prop)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (edge : ∀ p, g.Time p → g.Lives U p 1 → R p.base (g.exp U p))
    {x y : M} (h : g.Chron U x y) : R x y := by
  apply h.of_local R trans
  intro z hz
  obtain ⟨W, hn, hs, hi⟩ := smaller hg hz
  refine ⟨W, hn.isOpen.mem_nhds hi, ?_⟩
  rw [inter_eq_self_of_subset_right hs]
  intro a b k
  have hl := hn.lives_log k.left_mem k.right_mem
  have e : g.exp U (g.log W a b) = b :=
    (hl.pos_mono hg hs).trans (hn.exp_log k.left_mem k.right_mem)
  rw [← e]
  exact edge _ ((chron_iff hn k.left_mem k.right_mem).mp k) (hl.mono hs)

theorem no_corner (hg : g.Regular 2 U)
    {p q : Tangent M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : g.IsCausal p) (hq : g.IsCausal q)
    (hp' : g.Lives U p a) (hq' : g.Lives U q b)
    (he : g.pos U p a = q.base)
    (h : ¬ g.Chron U p.base (g.pos U q b)) :
    SameRay ℝ (g.flow U p a).vec q.vec := by
  have w : g.causal (g.pos U p a) q.vec := by rw [he]; exact hq
  apply (hg.good _ hp'.pos_mem).sameRay_of_not_time_add (hp'.isCausal hg hp) w
  intro ht
  -- Cut across the junction between times a-t and t.
  have vl : HasVelAt M (fun t ↦ g.pos U p (a - t)) (-(g.flow U p a).vec) 0 := by
    have d := (hasDerivAt_id' (0 : ℝ)).const_sub a
    have v : HasVelAt M (g.pos U p) (g.flow U p a).vec (a - 0) := by
      rw [sub_zero]
      exact hp'.hasVelAt_pos hg
    simpa only [neg_one_smul, Function.comp_def] using HasVelAt.scomp 0 v d
  have vr := hq'.zero.hasVelAt_pos hg
  rw [flow_zero] at vr
  have ev := hg.toGoodOn.eventually_chron_of_hasVel vl vr (by rw [sub_zero, he, pos_zero])
    (by rw [sub_zero]; exact hg.isOpen.mem_nhds hp'.pos_mem)
    (by rw [sub_zero, sub_neg_eq_add, add_comm]; exact ht)
  have sm : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioc 0 a ∧ t ∈ Ioc 0 b :=
    inter_mem (Ioc_mem_nhdsGT ha) (Ioc_mem_nhdsGT hb)
  obtain ⟨t, hc, ht, ht'⟩ := (ev.and sm).exists
  have la : 0 ≤ a - t := sub_nonneg.mpr ht.2
  have l := hp'.of_mem (mem_uIcc.mpr (.inl ⟨la, sub_le_self _ ht.1.le⟩))
  have r := hq'.of_mem (mem_uIcc.mpr (.inl ⟨ht'.1.le, ht'.2⟩))
  exact h ((push hg).right (l.causal hg hp la)
    ((push hg).left hc (hg.causal_pos hq r hq' ht'.2)))

variable {p q : Tangent M} {a b c : ℝ} {γ : ℝ → M}

/-- Concatenating two causal geodesic segments with no chronological shortcut
forces alignment. In particular the first geodesic continues to cover the second
with some affine rescaling. -/
lemma align (hg : g.Regular 2 U)
    (ha : 0 < a) (hb : 0 < b)
    (hp : g.IsCausal p) (hq : g.IsCausal q)
    (hp' : g.Lives U p a) (hq' : g.Lives U q b)
    (he : g.pos U p a = q.base)
    (h : ¬ g.Chron U p.base (g.pos U q b))
    (hne : p.vec ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t, g.Lives U q t →
      g.Lives U p (a + r * t) ∧ g.pos U p (a + r * t) = g.pos U q t := by
  have hray := no_corner hg ha hb hp hq hp' hq' he h
  obtain ⟨r, hr, eq⟩ := hray.exists_nonneg_left (hp'.flow_vec_ne_zero hg hne)
  have heq : r • g.flow U p a = q := Tangent.ext he eq
  subst q
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  rw [hg.lives_smul] at ht
  refine ⟨hp'.add hg ht, ?_⟩
  rw [pos, hp'.flow_add hg ht, pos, ht.flow_smul hg]
  rfl

lemma fixed (hg : g.Regular 2 U) (h : g.Lives U p a) (e : p.vec = 0) :
    g.pos U p a = p.base := by
  rw [pos, show p = ⟨p.base, 0⟩ from Tangent.ext rfl e, hg.flow_zero_vec h.base_mem]

lemma causal_log (hn : g.Normal U) (hxy : g.Causal U x y) : g.IsCausal (g.log U x y) :=
  (causal_iff hn hxy.left_mem hxy.right_mem).mp hxy

theorem log_collinear (hn : g.Normal U)
    {x y z : M} (hxy : g.Causal U x y) (hyz : g.Causal U y z)
    (hnc : ¬ g.Chron U x z) (hne : x ≠ y) :
    ∃ r ≥ (1 : ℝ), (g.log U x z).vec = r • (g.log U x y).vec := by
  have lp := hn.lives_log hxy.left_mem hxy.right_mem
  have lq := hn.lives_log hyz.left_mem hyz.right_mem
  have ep : g.pos U _ 1 = y := hn.exp_log hxy.left_mem hxy.right_mem
  have eq : g.pos U _ 1 = z := hn.exp_log hyz.left_mem hyz.right_mem
  have np : (g.log U x y).vec ≠ 0 :=
    fun e ↦ hne ((fixed hn.toRegular lp e).symm.trans ep)
  obtain ⟨r, hr, he⟩ := align hn.toRegular zero_lt_one zero_lt_one
    (causal_log hn hxy) (causal_log hn hyz) lp lq ep (by rw [eq]; exact hnc) np
  obtain ⟨l, e⟩ := he 1 lq
  have ray := hn.log_pos l
  rw [e, eq, mul_one] at ray
  exact ⟨1 + r, le_add_of_nonneg_right hr, congrArg Tangent.vec ray⟩

lemma radius_relation (hn : g.Normal U) (hxy : g.Causal U x y) (hyz : g.Causal U y z)
    (hnc : ¬ g.Chron U x z) :
    ‖(g.log U x y).vec‖ ≤ ‖(g.log U x z).vec‖ ∧
      (‖(g.log U x y).vec‖ / ‖(g.log U x z).vec‖) • g.log U x z = g.log U x y := by
  by_cases hv : (g.log U x y).vec = 0
  · rw [hv, norm_zero, zero_div]
    exact ⟨norm_nonneg _, Tangent.ext rfl (by rw [Tangent.smul_vec, zero_smul, hv])⟩
  have hne : x ≠ y := by
    rintro rfl
    rw [hn.log_self hxy.left_mem] at hv
    exact hv rfl
  obtain ⟨r, hr, he⟩ := log_collinear hn hxy hyz hnc hne
  have hr' := zero_lt_one.trans_le hr
  rw [he, norm_smul, Real.norm_of_nonneg hr'.le]
  refine ⟨le_mul_of_one_le_left (norm_nonneg _) hr, Tangent.ext rfl ?_⟩
  rw [Tangent.smul_vec, he, ← mul_smul, div_mul_eq_mul_div, mul_comm _ r,
    div_self (mul_ne_zero hr'.ne' (norm_ne_zero_iff.mpr hv)), one_smul]

/-! ### Lifting an achronal path to a null geodesic -/

/-- We work with initial subsegments represented on single geodesics. -/
structure Segment (g : Lor M) (U : Set M) (γ : ℝ → M) (a b : ℝ)
    (p : Tangent M) (s : ℝ → ℝ) : Prop where
  base : p.base = γ a
  causal : g.IsCausal p
  zero : s a = 0
  cont : ContinuousOn s (Icc a b)
  mono : MonotoneOn s (Icc a b)
  lives : ∀ t ∈ Icc a b, g.Lives U p (s t)
  pos : ∀ t ∈ Icc a b, g.pos U p (s t) = γ t

namespace Segment
variable {s u : ℝ → ℝ}

/-- Continue along the same geodesic. -/
lemma continue_with (h : Segment g U γ a b p s)
    (hab : a ≤ b) (hbc : b ≤ c)
    (eq : s b = u b) (hc : ContinuousOn u (Icc b c))
    (hm : MonotoneOn u (Icc b c))
    (hv : ∀ t ∈ Icc b c, g.Lives U p (u t) ∧ g.pos U p (u t) = γ t) :
    ∃ r, Segment g U γ a c p r := by
  let r := splice s u b
  have l : EqOn r s (Icc a b) := fun _ ht ↦ splice_left ht.2
  have k : EqOn r u (Icc b c) := fun _ ht ↦ splice_right eq ht.1
  have val (t) (ht : t ∈ Icc a c) : g.Lives U p (r t) ∧ g.pos U p (r t) = γ t := by
    rw [← Icc_union_Icc_eq_Icc hab hbc] at ht
    rcases ht with hl | hr
    · rw [l hl]
      exact ⟨h.lives _ hl, h.pos _ hl⟩
    · rw [k hr]
      exact hv _ hr
  refine ⟨r, h.base, h.causal, (splice_left hab).trans h.zero, ?_, ?_,
    fun t ht ↦ (val t ht).1, fun t ht ↦ (val t ht).2⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (h.cont.congr l).union_of_isClosed (hc.congr k) isClosed_Icc isClosed_Icc
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (h.mono.congr l.symm).union_right (hm.congr k.symm)
      (isGreatest_Icc hab) (isLeast_Icc hbc)

lemma active (h : Segment g U γ a b p s)
    (hg : g.Regular 2 U) (hne : ∃ t ∈ Icc a b, γ a ≠ γ t) :
    p.vec ≠ 0 ∧ 0 < s b := by
  obtain ⟨t, ht, hne⟩ := hne
  constructor
  · intro e
    rw [← h.base, ← h.pos _ ht] at hne
    exact hne (fixed hg (h.lives _ ht) e).symm
  · have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
    rw [← h.zero]
    refine lt_of_lt_of_le ((h.mono ha ht ht.1).lt_of_ne ?_)
      (h.mono ht ⟨ha.2, le_rfl⟩ ht.2)
    rw [← h.pos _ ha, ← h.pos _ ht] at hne
    exact fun e ↦ hne (congrArg (g.pos U p) e)

lemma continue_on (h : Segment g U γ a b p s) (k : Segment g U γ b c q u)
    (hg : g.Regular 2 U) (hnc : ¬ g.Chron U (γ a) (γ c))
    (hab : a ≤ b) (hbc : b ≤ c) (hne : ∃ t ∈ Icc a b, γ a ≠ γ t) :
    ∃ r, Segment g U γ a c p r := by
  have hb := right_mem_Icc.mpr hab
  have hc := right_mem_Icc.mpr hbc
  by_cases hz : ∃ t ∈ Icc b c, γ b ≠ γ t
  · -- both segments nonconstant; align at their junction
    obtain ⟨hp, hl⟩ := h.active hg hne
    rw [← h.base, ← k.pos c hc] at hnc
    obtain ⟨r, hr, he⟩ := align hg hl (k.active hg hz).2 h.causal k.causal
      (h.lives b hb) (k.lives c hc) ((h.pos b hb).trans k.base.symm) hnc hp
    apply h.continue_with (u := fun t ↦ s b + r * u t) hab hbc
    · rw [k.zero, mul_zero, add_zero]
    · exact continuousOn_const.add (continuousOn_const.mul k.cont)
    · exact fun x hx y hy l ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left (k.mono hx hy l) hr)
    · intro t ht
      rw [← k.pos _ ht]
      exact he _ (k.lives _ ht)
  · -- pause
    push Not at hz
    exact h.continue_with (u := fun _ ↦ s b) hab hbc rfl continuousOn_const
      (fun _ _ _ _ _ ↦ le_rfl)
      (fun _ ht ↦ ⟨h.lives _ hb, (h.pos _ hb).trans (hz _ ht)⟩)

lemma concat (h : Segment g U γ a b p s) (k : Segment g U γ b c q u)
    (hg : g.Regular 2 U) (hnc : ¬ g.Chron U (γ a) (γ c))
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ p r, Segment g U γ a c p r := by
  by_cases hne : ∃ t ∈ Icc a b, γ a ≠ γ t
  · exact ⟨p, h.continue_on k hg hnc hab hbc hne⟩
  -- initial pause
  push Not at hne
  have hb := left_mem_Icc.mpr hbc
  have hb' := (hne b (right_mem_Icc.mpr hab)).symm
  have h₀ : Segment g U γ a b q (fun _ ↦ u b) :=
    ⟨k.base.trans hb', k.causal, k.zero, continuousOn_const, fun _ _ _ _ _ ↦ le_rfl,
     fun _ _ ↦ k.lives _ hb, fun _ ht ↦ ((k.pos _ hb).trans hb').trans (hne _ ht)⟩
  exact ⟨q, h₀.continue_with hab hbc rfl k.cont k.mono (fun t ht ↦ ⟨k.lives t ht, k.pos t ht⟩)⟩

/-- Uniqueness of a lift to the parameter on a regular geodesic. -/
lemma unique (h : Segment g U γ a b p s) (k : Segment g U γ a c p u)
    (hg : g.Regular 2 U) (hne : p.vec ≠ 0) {t} (ht : t ∈ Icc a b) (ht' : t ∈ Icc a c) :
    s t = u t := by
  have l := Icc_subset_Icc (le_refl a) ht.2
  have r := Icc_subset_Icc (le_refl a) ht'.2
  refine isPreconnected_Icc.induction₂' (fun x y ↦ s x = u x → s y = u y) ?_
    (fun _ _ _ _ _ _ i j e ↦ j (i e))
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) (h.zero.trans k.zero.symm)
  intro x hx
  have hs := h.cont.mono l x hx
  have hu := k.cont.mono r x hx
  by_cases e : s x = u x
  · obtain ⟨W, hw, hi⟩ := (h.lives x (l hx)).locally_injOn_pos hg hne
    filter_upwards [hs hw, hu (e ▸ hw), self_mem_nhdsWithin] with y hy hy' hyt
    exact ⟨fun _ ↦ hi hy hy' ((h.pos y (l hyt)).trans (k.pos y (r hyt)).symm), fun _ ↦ e⟩
  · have ev : ∀ᶠ y in 𝓝[Icc a t] x, s y ≠ u y :=
      (hs.prodMk_nhds hu) (isClosed_diagonal.isOpen_compl.mem_nhds e)
    filter_upwards [ev] with y hy
    exact ⟨fun f ↦ (e f).elim, fun f ↦ (hy f).elim⟩

end Segment

/-- Local lift using radial coordinates. -/
lemma segment_normal (hg : g.Regular 2 U)
    {W : Set M} (hn : g.Normal W) (sub : W ⊆ U)
    (hab : a ≤ b) (hc : g.CausalOn γ (Icc a b))
    (hm : MapsTo γ (Icc a b) W) (hnc : ¬ g.Chron U (γ a) (γ b)) :
    ∃ p s, Segment g U γ a b p s := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have rel {i j} (hi : i ∈ Icc a b) (hj : j ∈ Icc a b) (le : i ≤ j) :=
    hc.causal_of_le hm le (Icc_subset_Icc hi.1 hj.2)
  have ns {t} (ht : t ∈ Icc a b) : ¬ g.Chron W (γ a) (γ t) :=
    fun h ↦ hnc ((push hg).left (h.mono sub) ((rel ht hb ht.2).mono sub))
  let L t := g.log W (γ a) (γ t)
  let s t := ‖(L t).vec‖ / ‖(L b).vec‖
  have pos (t) (ht : t ∈ Icc a b) :
      g.Lives U (L b) (s t) ∧ g.pos U (L b) (s t) = γ t := by
    have e : s t • L b = L t :=
      (radius_relation hn (rel ha ht ht.1) (rel ht hb ht.2) (ns hb)).2
    have hl : g.Lives W (L t) 1 := hn.lives_log (hm ha) (hm ht)
    rw [← e, hn.toRegular.lives_smul, mul_one] at hl
    refine ⟨hl.mono sub, ?_⟩
    rw [hl.pos_mono hg sub, ← hl.exp_smul hn.toRegular, e]
    exact hn.exp_log (hm ha) (hm ht)
  refine ⟨L b, s, rfl, causal_log hn (rel ha hb hab), ?_, ?_, ?_,
    fun t ht ↦ (pos t ht).1, fun t ht ↦ (pos t ht).2⟩
  · simp only [s, L, hn.log_self (hm ha), norm_zero, zero_div]
  · have cont : ContinuousOn (fun t ↦ (L t).vec) (Icc a b) := fun t ht ↦
      (cont_vec hn (hm ha) (hm ht)).tendsto.comp (hc.continuousOn t ht)
    exact cont.norm.div_const _
  · intro i hi j hj le
    exact div_le_div_of_nonneg_right
      (radius_relation hn (rel ha hi hi.1) (rel hi hj le) (ns hj)).1 (norm_nonneg _)

variable {I : Set ℝ}

/-- Compact pieces assemble by transitivity. -/
lemma segments (hg : g.Regular 2 U)
    (hI : I.OrdConnected) (ha : IsLeast I a)
    (hc : g.CausalOn γ I) (hm : MapsTo γ I U)
    (hnc : ∀ t ∈ I, ¬ g.Chron U (γ a) (γ t))
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (lt : x < y) :
    ∃ p s, Segment g U γ x y p s := by
  have ns {j k} (hj : j ∈ I) (hk : k ∈ I) : ¬ g.Chron U (γ j) (γ k) :=
    have hj' := hI.out ha.1 hj
    fun h ↦ hnc _ hk ((push hg).right ((hc.mono hj').causal (ha.2 hj) (hm.mono_left hj')) h)
  let R j k := j ≤ k ∧ j ∈ I ∧ k ∈ I ∧ ∃ p s, Segment g U γ j k p s
  refine (chain_Icc_of_local R lt ?_ ?_).2.2.2
  · rintro i j k ⟨hij, hi, -, p, s, h⟩ ⟨hjk, -, hk, q, u, h'⟩
    exact ⟨hij.trans hjk, hi, hk, h.concat h' hg (ns hi hk) hij hjk⟩
  · intro t ht
    have hxy := hI.out hx hy
    obtain ⟨W, hn, sub, hin⟩ := smaller hg (hm (hxy ht))
    have hb := hc.continuousOn.mono hxy t ht
    refine ⟨Icc x y ∩ γ ⁻¹' W, inter_mem self_mem_nhdsWithin (hb (hn.isOpen.mem_nhds hin)), ?_⟩
    intro j k hjk hmem
    have hsub := hmem.trans (inter_subset_left.trans hxy)
    have hj := hsub (left_mem_Icc.mpr hjk.le)
    have hk := hsub (right_mem_Icc.mpr hjk.le)
    exact ⟨hjk.le, hj, hk, segment_normal hg hn sub hjk.le (hc.mono hsub)
      (hmem.trans inter_subset_right) (ns hj hk)⟩

lemma Segment.null {s : ℝ → ℝ} (h : Segment g U γ a b p s)
    (hg : g.Regular 2 U) (hab : a ≤ b)
    (hs : 0 < s b) (hnc : ¬ g.Chron U (γ a) (γ b)) : g.normSq p = 0 := by
  have hb := right_mem_Icc.mpr hab
  rw [← h.base, ← h.pos b hb] at hnc
  have hl := h.lives b hb
  exact (hg.good _ hl.base_mem).bil_zero h.causal fun ht ↦ hnc (hl.chron hg ht hs)

theorem null_param (hg : g.Regular 2 U)
    {I : Set ℝ} {a : ℝ} {γ : ℝ → M}
    (hI : I.OrdConnected) (ha : IsLeast I a)
    (hc : g.CausalOn γ I) (hm : MapsTo γ I U)
    (hnc : ∀ t ∈ I, ¬ g.Chron U (γ a) (γ t))
    (hne : ∃ t ∈ I, γ a ≠ γ t) :
    ∃ (p : Tangent M) (s : ℝ → ℝ), p.base = γ a ∧
      p.vec ≠ 0 ∧ g.IsCausal p ∧ g.normSq p = 0 ∧
      s a = 0 ∧ ContinuousOn s I ∧ MonotoneOn s I ∧
      ∀ t ∈ I, g.Lives U p (s t) ∧ g.pos U p (s t) = γ t := by
  obtain ⟨b, hb, hne⟩ := hne
  have hab : a < b := (ha.2 hb).lt_of_ne fun e ↦ hne (congrArg γ e)
  obtain ⟨p, s, h⟩ := segments hg hI ha hc hm hnc ha.1 hb hab
  have active : ∃ t ∈ Icc a b, γ a ≠ γ t := ⟨b, right_mem_Icc.mpr hab.le, hne⟩
  obtain ⟨hp, hs⟩ := h.active hg active

  -- Extend this lift along any compact prefix.
  have cover {t} (ht : t ∈ I) : ∃ y ∈ I, t ≤ y ∧ ∃ u, Segment g U γ a y p u := by
    rcases le_or_gt t b with le | gt
    · exact ⟨b, hb, le, s, h⟩
    · obtain ⟨q, u, k⟩ := segments hg hI ha hc hm hnc hb ht gt
      exact ⟨t, ht, le_rfl, h.continue_on k hg (hnc _ ht) hab.le gt.le active⟩
  -- The parameter value at t is independent of the chosen prefix.
  have select (t) (ht : t ∈ I) : ∃ r, ∀ y u, Segment g U γ a y p u → t ≤ y → r = u t := by
    obtain ⟨z, -, l, u, k⟩ := cover ht
    exact ⟨u t, fun _ _ k' l' ↦ k.unique k' hg hp ⟨ha.2 ht, l⟩ ⟨ha.2 ht, l'⟩⟩
  choose! r hr using select
  refine ⟨p, r, h.base, hp, h.causal, h.null hg hab.le hs (hnc _ hb),
    (hr a ha.1 _ _ h hab.le).trans h.zero, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨z, hz, hn⟩ : ∃ z ∈ I, Iic z ∈ 𝓝[I] t := by
      by_cases h : ∃ z ∈ I, t < z
      · obtain ⟨z, hz, hl⟩ := h
        exact ⟨z, hz, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hl)⟩
      · push Not at h
        exact ⟨t, ht, mem_of_superset self_mem_nhdsWithin (fun x hx ↦ h x hx)⟩
    obtain ⟨y, hy, l, u, k⟩ := cover hz
    have hw : Icc a y ∈ 𝓝[I] t := mem_of_superset (inter_mem self_mem_nhdsWithin hn)
      (fun _ hx ↦ ⟨ha.2 hx.1, (show _ ≤ z from hx.2).trans l⟩)
    have hcont := k.cont.congr (f := u) (g := r) fun x hx ↦
      hr x (hI.out ha.1 hy hx) _ _ k hx.2
    exact (hcont t (mem_of_mem_nhdsWithin ht hw)).mono_of_mem_nhdsWithin hw
  · intro t ht t' ht' le
    obtain ⟨y, -, l, u, k⟩ := cover ht'
    rw [hr t ht _ _ k (le.trans l), hr t' ht' _ _ k l]
    exact k.mono ⟨ha.2 ht, le.trans l⟩ ⟨ha.2 ht', l⟩ le
  · intro t ht
    obtain ⟨y, -, l, u, k⟩ := cover ht
    rw [hr t ht _ _ k l]
    exact ⟨k.lives _ ⟨ha.2 ht, l⟩, k.pos _ ⟨ha.2 ht, l⟩⟩

theorem exists_null (hg : g.Regular 2 U)
    {x y : M} (h : g.Causal U x y) (hnc : ¬ g.Chron U x y) (hne : x ≠ y) :
    ∃ v, v ≠ 0 ∧ g.causal x v ∧ bil (g.mat x) v v = 0 ∧
      g.Lives U ⟨x, v⟩ 1 ∧ g.exp U ⟨x, v⟩ = y := by
  obtain ⟨γ, hc, hm, rfl, rfl⟩ := h
  have ns (t) (ht : t ∈ Icc (0 : ℝ) 1) : ¬ g.Chron U (γ 0) (γ t) :=
    fun h ↦ hnc ((push hg).left h (hc.causal_of_le hm ht.2 (Icc_subset_Icc ht.1 le_rfl)))
  have hb := right_mem_Icc.mpr (zero_le_one' ℝ)
  have ha := isLeast_Icc (zero_le_one' ℝ)
  obtain ⟨p, s, h⟩ := segments hg ordConnected_Icc ha hc hm ns ha.1 hb zero_lt_one
  obtain ⟨hp, hs⟩ := h.active hg ⟨1, hb, hne⟩
  have hl := h.lives 1 hb
  rw [← h.base]
  refine ⟨s 1 • p.vec, smul_ne_zero hs.ne' hp, Cone.causal.smul h.causal hs.le, ?_,
    hl.smul_one, (hl.exp_smul hg).trans (h.pos 1 hb)⟩
  have n : bil (g.mat p.base) p.vec p.vec = 0 := h.null hg zero_le_one hs hnc
  rw [bil_smul_left, bil_smul_right, n, mul_zero, mul_zero]

end NormalAux

public theorem makeNormalAPI : NormalAPI where
  world_comm := NormalAux.world_comm
  world_cdAt := NormalAux.world_cdAt
  world_smooth := NormalAux.world_smooth
  world_jac := NormalAux.world_jac
  causal_iff := NormalAux.causal_iff
  chron_iff := NormalAux.chron_iff
  world_neg_iff := NormalAux.world_neg_iff
  world_temporal := NormalAux.world_temporal
  world_strict := NormalAux.world_strict
  log_collinear := NormalAux.log_collinear
  causal_induction := NormalAux.causal_induction
  chron_induction := NormalAux.chron_induction
  no_corner := NormalAux.no_corner
  exists_null := NormalAux.exists_null
  null_param := NormalAux.null_param

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Lor.makeNormalAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
