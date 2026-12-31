module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.SignAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldOpticalCost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier

/-!
# The sign decomposition (full visibility)

Here we establish the `SignAPI` contract. The strict (pre) and closed pre
regions are past sets, by the radial graph barrier in E and optical
monotonicity in Upper; we also check the boundary claims. This argument
holds in a common geometric shape, not using launch details.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.ShapeA

set_option autoImplicit false

section

open Set Filter
open scoped Topology Matrix ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {w : Workspace} {r : ℕ} {gi ge rp : V 4 → Mat 4 4}
  {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N}
  (h : w.ShapeA r gi ge rp G F s) {x y : w.N}

include h

/-! ## Boundary -/

private lemma pre_e (hx : x ∈ w.E) : x ∈ w.preA G s ↔ G.gap (w.ec x) < 0 :=
  ⟨fun hm => hm.2.1 hx, fun he => ⟨h.e_W hx, fun _ => he, fun hu =>
    (h.strip.u_neg ⟨hx, hu⟩).mpr he⟩⟩

private lemma pre_up (hx : x ∈ w.Upper) : x ∈ w.preA G s ↔ s.u x < 0 :=
  ⟨fun hm => hm.2.2 hx, fun hu => ⟨hx.1, fun he => (h.strip.u_neg ⟨he, hx⟩).mp hu, fun _ => hu⟩⟩

private lemma hz_e (hx : x ∈ w.E) : x ∈ w.hzA G s ↔ G.gap (w.ec x) = 0 :=
  ⟨fun hm => hm.elim And.right (fun hu => (h.strip.u_zero ⟨hx, hu.1⟩).mp hu.2),
   fun he => .inl ⟨hx, he⟩⟩

private lemma hz_up (hx : x ∈ w.Upper) : x ∈ w.hzA G s ↔ s.u x = 0 :=
  ⟨fun hm => hm.elim (fun he => (h.strip.u_zero ⟨he.1, hx⟩).mpr he.2) And.right,
   fun hu => .inr ⟨hx, hu⟩⟩

private lemma both_e (hx : x ∈ w.E) : x ∈ w.preA G s ∪ w.hzA G s ↔ G.gap (w.ec x) ≤ 0 := by
  rw [mem_union, h.pre_e hx, h.hz_e hx, ← le_iff_lt_or_eq]

private lemma both_up (hx : x ∈ w.Upper) : x ∈ w.preA G s ∪ w.hzA G s ↔ s.u x ≤ 0 := by
  rw [mem_union, h.pre_up hx, h.hz_up hx, ← le_iff_lt_or_eq]

private lemma pre_i (hi : x ∈ w.I) : x ∈ w.preA G s := by
  by_cases he : x ∈ w.E
  · exact (h.pre_e he).mpr <| h.basic.gap_neg_of_rim (h.t_nonpos he) ((h.rim_E he).mp hi).le
  · exact ⟨h.i_W hi, fun he' => (he he').elim, fun hu => (he (h.corner.mp ⟨hi,hu⟩).2).elim⟩

private lemma pre_past (hp : x ∈ w.Past) : x ∈ w.preA G s := by
  by_cases he : x ∈ w.E
  · exact h.pre_i (h.corner.mpr ⟨hp, he⟩).1
  · exact ⟨hp.1, fun he' => (he he').elim, fun hu =>
      (h.strip.leg x ⟨hp, hu⟩).trans_lt (neg_neg_of_pos h.strip.pos)⟩

private lemma continuous_gap : ContinuousOn (fun x => G.gap (w.ec x)) w.E := by
  intro x hx
  have hr := rim_pos.trans_le (h.ann_sub (h.ebox.mapsTo hx)).2.1
  have hn : sp (w.ec x) ≠ 0 := by rintro e; simp [e] at hr
  exact ((h.basic.reg.cd_gap (h.t_nonpos hx) hn).continuousAt.comp
    (w.ec.continuousAt (h.ebox.source hx))).continuousWithinAt

private lemma pre_nhds (hx : x ∈ w.preA G s) : w.preA G s ∈ 𝓝[w.W] x := by
  have be := (h.continuous_gap.preimage_isClosed_of_isClosed h.ebox.closed
    (isClosed_Ici (a := 0))).isOpen_compl
  have bu := (h.strip.continuousOn.preimage_isClosed_of_isClosed h.closed_upper
    (isClosed_Ici (a := 0))).isOpen_compl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds <| be.mem_nhds (fun h => (hx.2.1 h.1).not_ge h.2),
    mem_nhdsWithin_of_mem_nhds <| bu.mem_nhds (fun h => (hx.2.2 h.1).not_ge h.2)] with z hz he hu
  exact ⟨hz, fun hm => lt_of_not_ge (fun h => he ⟨hm, h⟩),
    fun hm => lt_of_not_ge (fun h => hu ⟨hm, h⟩)⟩

private lemma both_eq : w.preA G s ∪ w.hzA G s = w.Past ∪ (w.I ∪
    (w.E ∩ ((fun x => G.gap (w.ec x)) ⁻¹' Iic 0) ∪ w.Upper ∩ s.u ⁻¹' Iic 0)) := by
  ext z
  constructor
  · intro hz
    have hw : z ∈ w.W := hz.elim And.left <| fun h' => h'.elim (fun he => h.e_W he.1) (·.1.1)
    rcases h.cover hw with hp | hi | he | hu
    · exact .inl hp
    · exact .inr (.inl hi)
    · exact .inr (.inr (.inl ⟨he, (h.both_e he).mp hz⟩))
    · exact .inr (.inr (.inr ⟨hu, (h.both_up hu).mp hz⟩))
  · rintro (hp | hi | he | hu)
    · exact .inl (h.pre_past hp)
    · exact .inl (h.pre_i hi)
    · exact (h.both_e he.1).mpr he.2
    · exact (h.both_up hu.1).mpr hu.2

private lemma closed : IsClosed (w.preA G s ∪ w.hzA G s) := by
  rw [h.both_eq]
  exact h.closed_past.union (h.ibox.closed.union
    ((h.continuous_gap.preimage_isClosed_of_isClosed h.ebox.closed isClosed_Iic).union
      (h.strip.continuousOn.preimage_isClosed_of_isClosed h.closed_upper isClosed_Iic)))

private lemma closure_of_gap (he : x ∈ w.E) (hz : G.gap (w.ec x) = 0) :
    x ∈ closure (w.preA G s) := by
  let p := w.ec x
  have ht := h.t_nonpos he
  obtain ⟨hr, hs⟩ := h.basic.inside ht hz
  let a := angle (sp p)
  let q (b : ℝ) := tx (p 0) (b • a)
  have cq : Continuous q :=
    (txCLE 3).continuous.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
  have tq := cq.continuousAt.continuousWithinAt (s := Iio (rad (sp p))) (x := rad (sp p)) |>.tendsto
  rw [show q (rad (sp p)) = p by unfold q a; rw [rad_smul_angle, tx_sp]] at tq
  have tend := (w.ec.symm.continuousAt (w.ec.map_source (h.ebox.source he))).tendsto.comp tq
  rw [w.ec.left_inv (h.ebox.source he)] at tend
  apply mem_closure_of_tendsto tend
  filter_upwards [Ioo_mem_nhdsLT hr] with b hb
  have pos := rim_pos.trans hb.1
  have ra : rad a = 1 := rad_angle _
  have rb : rad (b • a) = b := by rw [rad_smul, abs_of_pos pos, ra, mul_one]
  have neg : G.gap (q b) < 0 := by
    rw [RadGraph.gap_tx, rb, angle_smul pos, SmoothBranching.angle_eq ra]
    exact sub_neg.mpr (hb.2.trans_eq (sub_eq_zero.mp hz))
  have hq : q b ∈ eCoords := by
    refine ⟨ht, ?_⟩
    change rim ≤ rad (sp _) ∧ rad (sp _) ≤ stop
    rw [sp_tx, rb]
    exact ⟨hb.1.le, (hb.2.trans hs).le⟩
  have ha := (h.e_full hq neg.le).1
  exact (h.pre_e (h.ebox.mapsTo_symm ha)).mpr (by rwa [w.ec.right_inv (h.ebox.target ha)])

private lemma closure_of_strip (hu : x ∈ w.Upper) (hz : s.u x = 0) :
    x ∈ closure (w.preA G s) := by
  have small : |s.u x| < s.ε := by rw [hz, abs_zero]; exact h.strip.pos
  obtain ⟨⟨u, p⟩, hp, rfl⟩ := h.strip.mem_image.mpr ⟨hu, small⟩
  have : u = 0 := (h.strip.u_F hp).symm.trans hz
  subst u
  apply mem_closure_of_tendsto ((h.strip.cd _ hp).continuousAt.tendsto.comp
    ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio 0))).prodMk_nhds tendsto_const_nhds))
  filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos h.strip.pos)] with v hv
  have hq : (v, p) ∈ s.dom := ⟨abs_lt.mpr ⟨hv.1, hv.2.trans h.strip.pos⟩, hp.2⟩
  exact (h.pre_up (h.strip.F_mem hq)).mpr ((h.strip.u_F hq).trans_lt hv.2)

private lemma closure_eq : closure (w.preA G s) = w.preA G s ∪ w.hzA G s :=
  Subset.antisymm (closure_minimal subset_union_left h.closed)
    (union_subset subset_closure (fun _ hz => hz.elim (fun he => h.closure_of_gap he.1 he.2)
      (fun hu => h.closure_of_strip hu.1 hu.2)))

private lemma closure_sub : closure (w.preA G s) ⊆ w.D := by
  rw [h.closure_eq, h.both_eq]
  rintro x (hp | hi | ⟨he, hg⟩ | ⟨hu, hg⟩)
  · exact h.past_D hp
  · exact h.PD (h.i_subset hi)
  · have hx := (h.e_full (h.ann_sub (h.ebox.mapsTo he)) hg).2
    rw [w.ec.left_inv (h.ebox.source he)] at hx
    exact h.PD hx
  · exact h.strip.mem_D _ hu (lt_of_le_of_lt hg h.strip.pos)

/-! ## Causality in E -/

private lemma in_box [Lor.PathCalc] (hc : w.h.Causal w.E x y) :
    (Lor.ofSlice rp).Causal eCoords (w.ec x) (w.ec y) := by
  rw [← h.same.causal_rel] at hc
  have hi := hc.inChart (h.ebox.chart.of_le (by simp)) h.ebox.source h.ebox.mapsTo
  apply Lor.Causal.mono _ h.ann_sub
  apply hi.change
  intro p hp v
  unfold Lor.causal
  rw [h.e_match hp]
  exact id

private lemma past_gap [Graph.BarrierAPI] {a b : V 4}
    (hc : (Lor.ofSlice rp).Causal eCoords a b) :
    (G.gap b < 0 → G.gap a < 0) ∧ (G.gap b ≤ 0 → G.gap a ≤ 0) := by
  apply h.null.outflow.causal_gap (h.basic.reg.of_le _) h.reg_rp (fun _ hp => hp.1) hc
  exact (by exact_mod_cast h.hr : (2 : ℕ∞ω) ≤ (r : ℕ∞ω)).trans le_self_add

private lemma to_aux_e [Graph.BarrierAPI] [Lor.PathCalc]
    (hc : w.h.Causal w.E x y) (hy : G.gap (w.ec y) ≤ 0) :
    (Lor.ofSlice ge).Causal eCoords (w.ec x) (w.ec y) := by
  have hi := h.in_box hc
  have cv : (Lor.ofSlice rp).CausallyConvex eCoords {p | G.gap p ≤ 0} :=
    fun _ _ _ _ hc _ => (h.past_gap hc).2
  have hi' := cv.causal_inter hi ((h.past_gap hi).2 hy) hy
  refine (hi'.change ?_).mono inter_subset_left
  intro p hp v hv
  change (Cone.ofSlice (ge p)).causal v
  rw [← h.agrees hp.1 hp.2]
  exact hv

/-! ## Causality in Upper -/

private lemma optical (hx : x ∈ w.Upper) (hu : |s.u x| < s.ε) (i : Fin 3) :
    w.h.OpticalAt s.u (fun z => (s.L z).val i) s.T x := by
  obtain ⟨p, hp, rfl⟩ := h.strip.mem_image.mpr ⟨hx, hu⟩
  let l z := (s.L z).val i
  have cf := h.strip.cd _ hp
  have cc := h.strip.cd_coord _ hp
  have cu : CdAt w.N line 1 s.u (s.F p) := cc.fst
  have ct : CdAt w.N line 1 s.T (s.F p) := cc.snd.fst
  have cl : CdAt w.N line 1 l (s.F p) := by
    have proj (v : V 3) : CdAt (flat 3) line 1 (fun v => v i) v :=
      (cdAt_iff_contDiffAt (flat 3) line).mpr (contDiff_apply ℝ ℝ i).contDiffAt
    exact (proj _).comp _ (sph.cdAt_iff_incl.mp cc.snd.snd)
  have hs := h.strip.causal _ hp
  -- Coordinate readings on the generator.
  let q (t : ℝ) := (p.1, t, p.2.2)
  have cq : CdAt line Strip.model 1 q p.2.1 :=
    cdAt_const.prodMk (reg_line.id.cdAt.prodMk cdAt_const)
  have e := (h.strip.left _ hp).comp_tendsto cq.continuousAt.tendsto
  have ray : HasVelAt w.N (s.F ∘ q) (s.vel p) p.2.1 := (cf.comp _ cq).hasVelAt le_rfl
  have d {g} (cg : CdAt w.N line 1 g (s.F p)) :=
    hasVelAt_line_iff.mp ((cg.hasJacAt le_rfl).comp_hasVelAt _ ray)
  have pos : 0 < (jac w.N line s.T (s.F p) *ᵥ s.vel p) 0 :=
    zero_lt_one.trans_eq ((hasDerivAt_id _).unique ((d ct).congr_of_eventuallyEq
      (e.symm.fun_comp (·.2.1))))
  obtain ⟨c, cp, hc⟩ := h.strip.optical _ hp
  have hg := h.good.good (s.F p) trivial
  refine ⟨⟨cu, ?_⟩, ?_, cl, ct, s.vel p, hs, ?_, ?_, pos⟩
  · intro v hv
    rw [hc v]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr cp.le) (hg.bil_causal hs hv)
  · intro hz
    have nz : s.vel p ≠ 0 := by rintro h'; simp [h'] at pos
    obtain ⟨v, hv⟩ := hg.exists_time
    have hv' : 0 < (jac w.N line s.u (s.F p) *ᵥ v) 0 :=
      (hc v).symm ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos cp) (hg.bil_causal_time hs hv nz)
    simp [Matrix.mulVec, hz] at hv'
  · exact (d cu).unique ((hasDerivAt_const _ p.1).congr_of_eventuallyEq (e.fun_comp Prod.fst))
  · exact (d cl).unique ((hasDerivAt_const _ (p.2.2.val i)).congr_of_eventuallyEq
      (e.fun_comp (·.2.2.val i)))

private lemma u_mono (hc : w.h.Causal w.Upper x y) : s.u x ≤ s.u y :=
  hc.test_le_of_between h.strip.continuousOn fun _ hp hy hx =>
    (h.optical hp (abs_lt.mpr
      ⟨(abs_le.mp (h.strip.bound _ hc.right_mem)).1.trans_lt hy,
       hx.trans_le (abs_le.mp (h.strip.bound _ hc.left_mem)).2⟩) 0).wTimeAt

public lemma cost_core :
    ∃ C > 0, ∀ ⦃x y⦄, w.h.Causal w.Upper x y → -(s.ε/2) ≤ s.u x → s.u y ≤ s.ε/2 →
      dist (s.L x).val (s.L y).val ^ 2 ≤ C * (s.u y - s.u x) := by
  let d := s.ε/2
  have de : d < s.ε := half_lt_self h.strip.pos
  let K := {x ∈ w.Upper | s.u x ∈ Icc (-d) d}
  have small {u : ℝ} (hu : u ∈ Icc (-d) d) : |u| < s.ε :=
    abs_lt.mpr ⟨(neg_lt_neg de).trans_le hu.1, hu.2.trans_lt de⟩
  have ck : IsCompact K := by
    let S := Icc (-d) d ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set (sph 2))
    have sub : S ⊆ s.dom := fun _ hp => ⟨small hp.1, hp.2.1⟩
    have eq : K = s.F '' S := by
      ext z
      constructor
      · rintro ⟨hz, hu⟩
        obtain ⟨p, hp, rfl⟩ := h.strip.mem_image.mpr ⟨hz, small hu⟩
        rw [h.strip.u_F hp] at hu
        exact ⟨p, ⟨hu, hp.2, trivial⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨h.strip.F_mem (sub hp), by rw [h.strip.u_F (sub hp)]; exact hp.1⟩
    rw [eq]
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).image_of_continuousOn
      fun _ hp => (h.strip.cd _ (sub hp)).continuousAt.continuousWithinAt
  have cv : w.h.CausallyConvex w.Upper K :=
    fun _ _ _ h₁ h₂ hx hy => ⟨h₁.right_mem, hx.2.1.trans (h.u_mono h₁),
      (h.u_mono h₂).trans hy.2.2⟩
  obtain ⟨C, cp, bd⟩ := (h.good.mono (subset_univ K)).optical_cost_vec
    (f := fun z => (s.L z).val) ck (fun _ hx => h.optical hx.1 (small hx.2))
  exact ⟨C, cp, fun _ _ hc hx hy => bd (cv.causal hc ⟨hc.left_mem, hx, (h.u_mono hc).trans hy⟩
    ⟨hc.right_mem, hx.trans (h.u_mono hc), hy⟩)⟩

private lemma cost :
    ∃ C > 0, ∀ ⦃x y⦄, w.h.Causal w.Upper x y → s.u y = 0 →
      ∀ a, rad a = 1 → (|s.u x| < s.ε → a = (s.L x).val) →
        dist a (s.L y).val ^ 2 ≤ C * -s.u x := by
  obtain ⟨C, cp, bd⟩ := h.cost_core
  let d := s.ε/2
  have dp : 0 < d := half_pos h.strip.pos
  have de : d < s.ε := half_lt_self h.strip.pos
  have small {u : ℝ} (hu : u ∈ Icc (-d) 0) : |u| < s.ε :=
    abs_lt.mpr ⟨(neg_lt_neg de).trans_le hu.1, hu.2.trans_lt h.strip.pos⟩
  refine ⟨max C (4/d), lt_of_lt_of_le cp (le_max_left ..), ?_⟩
  intro x y hc hy a ha he
  have hu := (h.u_mono hc).trans_eq hy
  rcases le_total (-d) (s.u x) with hx | hx
  · have b := bd hc hx (hy.le.trans dp.le)
    rw [hy, zero_sub] at b
    rw [he (small ⟨hx, hu⟩)]
    exact b.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (neg_nonneg.mpr hu))
  · calc
      _ ≤ (1 + 1) ^ 2 := pow_le_pow_left₀ dist_nonneg ((dist_le_norm_add_norm ..).trans
        (add_le_add ((norm_le_rad a).trans_eq ha)
          ((norm_le_rad _).trans_eq (rad_eq_one.mpr (s.L y).property)))) _
      _ = 4/d * d := by rw [div_mul_cancel₀ _ dp.ne']; norm_num
      _ ≤ _ := mul_le_mul (le_max_right ..) (le_neg.mpr hx) dp.le (cp.le.trans (le_max_left ..))

public lemma label (he : x ∈ w.E) (hu : x ∈ w.Upper) (hx : |s.u x| < s.ε) :
    angle (sp (w.ec x)) = (s.L x).val := by
  obtain ⟨p, hp, rfl⟩ := h.strip.mem_image.mpr ⟨hu, hx⟩
  rw [h.strip.L_F hp, h.strip.label _ hp ((h.strip.bottom _ hp).mp he)]

private lemma label_eq (hc : w.h.Causal w.Upper x y) (hx : s.u x = 0) (hy : s.u y = 0) :
    s.L x = s.L y := by
  obtain ⟨C, -, bd⟩ := h.cost
  have b := bd hc hy _ (rad_eq_one.mpr (s.L x).property) (fun _ => rfl)
  rw [hx, neg_zero, mul_zero] at b
  exact Subtype.ext (dist_eq_zero.mp (sq_eq_zero_iff.mp (b.antisymm (sq_nonneg _))))

/-! ## Assemble by the sector decomposition -/

variable [Graph.BarrierAPI] [Lor.PathCalc]

private lemma past_set : w.h.PastSet w.W (w.preA G s) := by
  refine h.toFrame.induction_W (fun x y => y ∈ w.preA G s → x ∈ w.preA G s)
    (fun _ _ _ f g hz => f (g hz)) (fun _ _ hc _ => h.pre_past hc.left_mem)
    (fun _ _ hc _ => h.pre_i hc.left_mem) ?_ ?_
  · intro x y hc
    rw [h.pre_e hc.left_mem, h.pre_e hc.right_mem]
    exact (h.past_gap (h.in_box hc)).1
  · intro x y hc
    rw [h.pre_up hc.left_mem, h.pre_up hc.right_mem]
    exact (h.u_mono hc).trans_lt

private lemma past_both : w.h.PastSet w.W (w.preA G s ∪ w.hzA G s) := by
  refine h.toFrame.induction_W
    (fun x y => y ∈ w.preA G s ∪ w.hzA G s → x ∈ w.preA G s ∪ w.hzA G s)
    (fun _ _ _ f g hz => f (g hz)) (fun _ _ hc _ => .inl (h.pre_past hc.left_mem))
    (fun _ _ hc _ => .inl (h.pre_i hc.left_mem)) ?_ ?_
  · intro x y hc
    rw [h.both_e hc.left_mem, h.both_e hc.right_mem]
    exact (h.past_gap (h.in_box hc)).2
  · intro x y hc
    rw [h.both_up hc.left_mem, h.both_up hc.right_mem]
    exact (h.u_mono hc).trans

private lemma is_pre : w.Pre (w.preA G s) := by
  refine ⟨h.closure_sub, fun _ => h.pre_nhds, h.past_set,
    fun _ => h.pre_past, fun _ => h.pre_i, ?_⟩
  rintro p ⟨hp, he⟩
  have hg := hp.2.1 he
  obtain ⟨T, ht⟩ := h.brief.finitePast _ (h.ann_sub (h.ebox.mapsTo he)) hg
  exact ⟨T, fun _ hc => ht _ (h.to_aux_e hc hg.le)⟩

private lemma facts : w.SignFacts G s where
  pre := h.is_pre
  closure_pre := h.closure_eq
  disjoint := disjoint_left.mpr fun _ hp hz => hz.elim
    (fun he => (hp.2.1 he.1).ne he.2) (fun hu => (hp.2.2 hu.1).ne hu.2)
  pre_e := fun _ => h.pre_e
  pre_upper := fun _ => h.pre_up
  hz_e := fun _ => h.hz_e
  hz_upper := fun _ => h.hz_up
  pastSet_closure := h.closure_eq.symm ▸ h.past_both
  smooth_pre := by
    rintro y ⟨hy, hp⟩
    rcases h.cover hy.1 with ha | hi | he | hu
    · exact h.past_smooth ⟨ha, hp⟩
    · exact h.i_smooth hi
    · have hg := hy.2.1 he
      exact h.smooth he hg.le (fun hz => (hg.ne hz).elim)
    · apply h.lift ⟨hp, hu⟩
      intro x he _ hc
      have hg := (h.past_set hc hy).2.1 he
      exact ⟨hg.le, fun hz => (hg.ne hz).elim⟩
  smooth_upper := by
    rintro y ⟨hy, hp⟩ hu hn
    apply h.lift ⟨hp, hu⟩
    intro x he hf hc
    refine ⟨(h.both_e he).mp (h.past_both hc (.inr hy)), ?_⟩
    intro hz
    have hx : x ∈ w.Upper := ⟨h.e_W he, hf.ge⟩
    have hz' := (h.strip.u_zero ⟨he, hx⟩).mpr hz
    have small : |s.u x| < s.ε := by rw [hz', abs_zero]; exact h.strip.pos
    have ht : w.ec x 0 = 0 := (h.fold_e he).mp hf
    rw [Graph.Horizon.mark, ht, h.basic.label_zero self_mem_Iic (rad_angle _),
      h.label he hx small,
      h.label_eq (h.convex_upper.causal hc hx hu) hz' ((h.hz_up hu).mp hy)]
    exact hn
  u_mono := fun _ _ => h.u_mono
  angle_eq := fun _ _ => h.label_eq
  strip_cost := by
    obtain ⟨C, cp, bd⟩ := h.cost
    obtain ⟨D, dp, cmp⟩ := h.strip.comparable
    refine ⟨C*D, mul_pos cp dp, ?_⟩
    rintro z ⟨he, hu⟩ hg y hy h0 hc
    apply (bd (h.convex_upper.causal hc hu hy) h0 _ (rad_angle _) (h.label he hu)).trans
    obtain ⟨a, ha, heq⟩ := cmp z ⟨he, hu⟩
    rw [heq, mul_assoc, ← mul_neg]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ha.2 (neg_nonneg.mpr hg)) cp.le

omit h

public theorem provide_sign : SignAPI where
  sign_shape h := h.facts
  to_aux_shape h := h.to_aux_e

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.Workspace.ShapeA.provide_sign

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.ShapeA
