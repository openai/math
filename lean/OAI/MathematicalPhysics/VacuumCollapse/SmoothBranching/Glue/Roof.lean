module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.FinishAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.WinStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry

/-!
# Upper assembly and construction of the layout

From the geometric estimates in middle and far coordinates
(`Canopy.Ok`), we realize the gate gluing and establish all the
causal tile properties used later (CLK W1). See `Glue.Canopy`,
`Glue.Tile`, `Glue.Tab`.

* The middle tile: temporal coordinate λ, weak side barrier;
  escape excluded by controlling log-radius change with Δλ.
* The far tile: double-null barriers t, −y, also for germs **through**
  the ideal boundary. At positive y (in particular the gate),
  −Y is temporal. A bound from below on t guarantees compactness.
  In the past direction to bound t, start physical, keeping y
  bounded below by a positive number; no such claim from scri.
* The gate: the explicit bridge identifies whole neighborhoods.
  We check the time orientation and which side is which from the
  normal sign and apply the tab gluing theorem.
* Assemble the Layout using the lower piece and this roof, checking
  the outline proof hypotheses directly.
* Finally perform the assembly for the launch stages and package
  conclusions as used by World / Crease, including the
  stronger-conclusion path for boosted data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

open SmoothBranching.Extensions

set_option autoImplicit false

public section

open _root_.Filter _root_.Set
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff

variable {k : ℕ} {c : Canopy} {p : V 4}

private lemma jac_line {f : V 4 → ℝ} (v : V 4) :
    (jac (flat 4) line f p *ᵥ v) 0 = fderiv ℝ f p v := by
  rw [jac_mulVec]
  rfl

/-- On a closed tile in a bounded slab, strong causality implies that
a ray would have to visit arbitrarily large spatial radius. -/
private lemma escape [Lor.LimitAPI] {g : Lor (flat 4)} {W : Set (V 4)}
    (hs : g.StronglyCausal W) (hc : IsClosed W)
    {B : ℝ} (hslab : ∀ p ∈ W, p 0 ∈ Icc 0 B) {f : ℝ → V 4}
    (hf : g.Ray W f) (R : ℝ) :
    ∃ p : V 4, g.Causal W (f 0) p ∧ R < rad (sp p) := by
  have hk := Middle.compact_tx (isCompact_Icc (a := 0) (b := B)) (isCompact_rad_le R)
  obtain ⟨t, ht, hn⟩ := ((eventually_ge_atTop 0).and
    (hf.escapes hs (hk.inter_right hc) inter_subset_right)).exists
  have hw := hf.mapsTo ht
  exact ⟨f t, hf.causal le_rfl ht, lt_of_not_ge fun h => hn ⟨⟨hslab _ hw, h⟩, hw⟩⟩

private lemma t_lt {b : ℝ} (h : Real.exp (-b) < rad (sp p)) : Far.t p < b := by
  have := Real.log_lt_log (Real.exp_pos _) h
  rw [Real.log_exp] at this
  exact neg_lt.mpr this

private lemma before_clock [Lor.PathTheory] {X : Tab} {S : Set X.N}
    (h : X.Margin 0 k S) {p} (hp : p ∈ S) {τ} (hτ : X.h.TemporalAt τ p) :
    ∀ᶠ q in X.h.before p, q = p ∨ τ q < τ p := by
  obtain ⟨_, hu, sub, -⟩ := h
  exact hτ.before hu.good (hu.isOpen.mem_nhds (sub hp))

private lemma after_clock [Lor.PathTheory] {X : Tab} {S : Set X.N}
    (h : X.Margin 0 k S) {p} (hp : p ∈ S) {τ} (hτ : X.h.TemporalAt τ p) :
    ∀ᶠ q in X.h.after p, q = p ∨ τ p < τ q := by
  obtain ⟨_, hu, sub, -⟩ := h
  exact hτ.after hu.good (hu.isOpen.mem_nhds (sub hp))

namespace Canopy.Ok

variable (hc : c.Ok k)
include hc

/-! ## Middle tile -/

lemma one_le : 1 ≤ (k : ℕ∞ω) := (by decide : (1 : ℕ∞ω) ≤ 30).trans hc.ready.min

lemma sliced (hp : p ∈ c.mid.W) : Sliced (c.m p) :=
  (hc.vac p hp).self_of_nhds.sliced

lemma temporal : c.midTab.h.TemporalOn (fun p : V 4 => p 0) c.mid.W :=
  Lor.temporalOn_ofSlice (fun _ => hc.sliced)

lemma mid_margin [Lor.PushAPI] : c.midTab.Margin 0 k c.mid.W := by
  let U := interior {p | Middle.VacAt k c.m p}
  have hu (p) (hp : p ∈ U) : Middle.VacAt k c.m p := interior_subset hp
  have hw : c.mid.W ⊆ U := fun _ hp => mem_interior_iff_mem_nhds.mpr (hc.vac _ hp)
  have hr : c.midTab.h.Regular k U :=
    Lor.regular_ofSlice (fun p hp => (hu p hp).sliced) isOpen_interior
      (fun p hp => (hu p hp).cd.contDiffWithinAt)
  refine Tab.Ok.margin ?_ hw hc.closed_mid
  refine ⟨hc.ready.min, hc.ready.max, reg_flat, isOpen_interior, hr.toGoodOn,
    (hr.of_le hc.one_le).pushOn, fun _ _ => cdAt_const, ?_⟩
  have e : c.midTab.Region U = U :=
    Subset.antisymm (fun _ hp => hp.1) (fun _ hp => ⟨hp, zero_lt_one⟩)
  rw [e, c.midTab_g]
  exact Lor.einstein_flat.mpr ⟨hr, fun p hp => by rw [zero_smul]; exact (hu p hp).ricci⟩

private lemma side_lt (hp : p ∈ c.mid.D) :
    ∀ᶠ q in 𝓝 p, q 0 ∈ Icc 0 1 → c.side q < c.last :=
  eventually_nhdsWithin_iff.mp ((hc.cont p hp.1).eventually (gt_mem_nhds hp.2))

private lemma mid_open (p : V 4) (hp : p ∈ c.mid.D) : c.mid.D ∈ 𝓝[c.mid.W] p :=
  eventually_nhdsWithin_iff.mpr ((hc.side_lt hp).mono fun _ h hq => ⟨hq.1, h hq.1⟩)

section

variable [Lor.PushAPI] [Lor.PathTheory]

lemma mid_full : c.mid.Full c.midTab.h where
  blocks_P _ hp := (hp.2 hp.1).elim
  blocks_D p hp := by
    have e : c.side p = c.last := hp.1.2.eq_or_lt.resolve_right fun h => hp.2 ⟨hp.1.1, h⟩
    filter_upwards [Lor.after_of_wTime (hc.barrier p hp.1 e)] with q h
    exact fun hq => (h.trans_lt hq.2).ne e
  prev_all := by
    rintro (p : V 4) ⟨hp, hn⟩
    have hp0 := hp.1.1.lt_of_ne' (fun h => hn ⟨h, hp.2⟩)
    have hside : ∀ᶠ q : V 4 in c.midTab.h.before p, q 0 ∈ Icc 0 1 → c.side q ≤ c.last := by
      rcases hp.2.eq_or_lt with he | hl
      · exact (Lor.before_of_wTime (hc.barrier p hp he)).mono fun _ h _ => h.trans he.le
      · exact ((hc.side_lt ⟨hp.1, hl⟩).filter_mono Lor.before_le).mono
          fun _ h hq => (h hq).le
    filter_upwards [hside, before_clock hc.mid_margin hp (hc.temporal p hp),
      Lor.before_le ((continuous_apply 0).continuousAt (lt_mem_nhds hp0))]
    rintro q hside (rfl | hq) hq0
    · exact hp
    · have hmem : (q : V 4) 0 ∈ Icc 0 1 := ⟨hq0.le, hq.le.trans hp.1.2⟩
      exact ⟨hmem, hside hmem⟩

lemma mid_ok : c.mid.Ok c.midTab.h where
  DW := c.mid_DW
  PD := subset_rfl
  entry_W := c.mid_entry
  exit_W := c.mid_exit
  open_D := hc.mid_open
  open_P := hc.mid_open
  blocks_entry p hp := by
    have hw := c.mid_entry hp
    filter_upwards [before_clock hc.mid_margin hw (hc.temporal p hw)] with q h hq
    exact h.resolve_right (hp.1.le.trans hq.1.1).not_gt
  blocks_exit p hp := by
    have hw := c.mid_exit hp
    filter_upwards [after_clock hc.mid_margin hw (hc.temporal p hw)] with q h hq
    exact h.resolve_right (hq.1.2.trans hp.1.ge).not_gt
  prev p hp := hc.mid_full.prev_all p ⟨c.mid_DW hp.1, hp.2⟩
  next := by
    rintro (p : V 4) ⟨hp, hn⟩
    have hw := c.mid_DW hp
    have hp1 := hw.1.2.lt_of_ne (fun h => hn ⟨h, hw.2⟩)
    filter_upwards [after_clock hc.mid_margin hw (hc.temporal p hw),
      Lor.after_le (hc.side_lt hp),
      Lor.after_le ((continuous_apply 0).continuousAt (gt_mem_nhds hp1))]
    rintro q (rfl | hq) hside hq1
    · exact hw
    · have hmem : (q : V 4) 0 ∈ Icc 0 1 := ⟨hw.1.1.trans hq.le, hq1.le⟩
      exact ⟨hmem, (hside hmem).le⟩

end

/-- The speed bound controls log-radius change on causal curves. -/
lemma mid_speed : ∃ M : ℝ, ∀ p q : V 4, c.midTab.h.Causal c.mid.W p q →
    |Far.t p - Far.t q| ≤ M := by
  obtain ⟨M, hm, speed⟩ := hc.speed
  let L : V 4 →L[ℝ] ℝ := M • ContinuousLinearMap.proj 0
  have clocks (p : V 4) (hp : p ∈ c.mid.W) :
      (Lor.ofSlice c.m).TemporalAt (fun p : V 4 => L p + Far.t p) p ∧
      (Lor.ofSlice c.m).TemporalAt (fun p : V 4 => L p - Far.t p) p := by
    have hz := hc.nonzero p hp
    have ht := Far.contDiffAt_t (k := 1) hz
    have hℓ := (Middle.L_cd (k := 1) hz).differentiableAt (by decide)
    have bd (v : V 4) (hv : c.midTab.h.causal p v) (hn : v ≠ 0) :
        |fderiv ℝ Far.t p v| < L v := by
      change |fderiv ℝ (Middle.L ∘ sp) p v| < L v
      rw [(hℓ.hasFDerivAt.comp p (spCLM 3).hasFDerivAt).fderiv]
      exact speed p hp v hv hn
    constructor
    · refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (L.contDiff.contDiffAt.add ht), ?_⟩
      intro v hv hn
      rw [jac_line, fderiv_fun_add L.differentiableAt (ht.differentiableAt (by decide)),
        L.fderiv, add_apply]
      exact neg_lt_iff_pos_add'.mp (abs_lt.mp (bd v hv hn)).1
    · refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (L.contDiff.contDiffAt.sub ht), ?_⟩
      intro v hv hn
      rw [jac_line, fderiv_fun_sub L.differentiableAt (ht.differentiableAt (by decide)),
        L.fderiv, sub_apply]
      exact sub_pos.mpr (abs_lt.mp (bd v hv hn)).2
  refine ⟨M, fun p q h => ?_⟩
  have hp : 0 ≤ L p := mul_nonneg hm.le h.left_mem.1.1
  have hq : L q ≤ M := mul_le_of_le_one_right hm.le h.right_mem.1.2
  have h₁ := h.temporal_le fun p hp => (clocks p hp).1
  have h₂ := h.temporal_le fun p hp => (clocks p hp).2
  exact abs_le.mpr ⟨by linarith only [h₂, hp, hq], by linarith only [h₁, hp, hq]⟩

lemma mid_sweep [Lor.PushAPI] [Lor.PathCalc] [Lor.LimitAPI] :
    c.mid.StrongSweep c.midTab.h := by
  obtain ⟨_, hu, sub, -⟩ := hc.mid_margin
  have hs := hc.temporal.stronglyCausal (hu.good.mono sub)
  obtain ⟨M, hM⟩ := hc.mid_speed
  have slab : ∀ p : V 4, p ∈ c.mid.W → p 0 ∈ Icc 0 1 := fun _ hp => hp.1
  constructor
  · intro f hf
    obtain ⟨p, h, hp⟩ := escape hs hc.closed_mid slab hf (Real.exp (-(Far.t (f 0) - M)))
    exact (t_lt hp).not_ge (sub_le_comm.mp (abs_le.mp (hM _ _ h)).2)
  · intro f hf
    obtain ⟨p, h, hp⟩ := escape hs.reverse hc.closed_mid slab hf (Real.exp (-(Far.t (f 0) - M)))
    exact (t_lt hp).not_ge (sub_le_comm.mp
      (abs_le.mp ((abs_sub_comm ..).trans_le (hM _ _ h.of_reverse))).2)

/-! ## Far tile -/

variable [Far.FrameAPI]

lemma far_margin [Lor.PushAPI] : c.farTab.Margin 0 k c.far.W :=
  hc.ready.margin hc.len_pos

lemma dn (hp : p ∈ c.far.W) :
    ∀ᶠ q in 𝓝 p, Far.DN (c.farTab.h.mat q) q :=
  hc.ready.dn hc.len_pos p hp

private lemma far_clocks (hp : p ∈ c.far.W) :
    let g : Lor (flat 4) := c.farTab.h
    ∀ᶠ q in 𝓝 p, g.WTimeAt Far.t q ∧ g.WTimeAt (-Far.y) q ∧
      g.TemporalAt (Far.t - Far.y) q ∧
      (0 < q 0 → g.TemporalAt (fun q : V 4 => c.G - q 0) q) := by
  intro g
  filter_upwards [hc.dn hp] with q h
  have hcausal (v) (hv : g.causal q v) : (Far.cone (g.mat q) q).causal v := hv
  have ht := Far.contDiffAt_t (k := 1) h.sp_ne
  have hy := Far.contDiffAt_y (k := 1) h.sp_ne
  refine ⟨⟨(cdAt_iff_contDiffAt (flat 4) line).mpr ht, ?_⟩,
    ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hy.neg, ?_⟩,
    ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (ht.sub hy), ?_⟩, ?_⟩
  · intro v hv
    rw [jac_line, Far.fderiv_t]
    exact h.mono_dt v (hcausal v hv)
  · intro v hv
    rw [jac_line, fderiv_neg, neg_apply, Far.fderiv_y, ← neg_dotProduct]
    exact h.mono_neg_dy v (hcausal v hv)
  · intro v hv hn
    rw [jac_line, fderiv_sub (Far.differentiableAt_t h.sp_ne) (Far.differentiableAt_y h.sp_ne),
      sub_apply, Far.fderiv_t, Far.fderiv_y, ← sub_dotProduct]
    exact h.temporal v (hcausal v hv) hn
  · intro hq
    let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    change g.TemporalAt (fun q => c.G - L q) q
    refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr
      (contDiffAt_const.sub L.contDiff.contDiffAt), ?_⟩
    intro v hv hn
    rw [jac_line, fderiv_const_sub, L.fderiv, neg_apply]
    have := h.temporal_neg_Y hq v (hcausal v hv) hn
    rw [neg_dotProduct, single_one_dotProduct] at this
    exact this

private lemma far_t (hp : p ∈ c.far.W) :
    ∀ᶠ q in 𝓝 p, c.farTab.h.WTimeAt Far.t q :=
  (hc.far_clocks hp).mono fun _ h => h.1

private lemma far_y (hp : p ∈ c.far.W) :
    ∀ᶠ q in 𝓝 p, c.farTab.h.WTimeAt (-Far.y) q :=
  (hc.far_clocks hp).mono fun _ h => h.2.1

private lemma far_Y (hp : p ∈ c.far.W) (h : 0 < p 0) :
    c.farTab.h.TemporalAt (fun q : V 4 => c.G - q 0) p :=
  (hc.far_clocks hp).self_of_nhds.2.2.2 h

lemma far_full : c.far.Full c.farTab.h where
  blocks_P := by
    rintro (p : V 4) ⟨hp, hn⟩
    filter_upwards [Lor.after_of_wTime (hc.far_y (c.far_DW hp))] with q h hq
    have hq0 := Far.y_pos.mpr hq.2.1.1
    have hp0 := Far.y_pos.mp (hq0.trans_le (neg_le_neg_iff.mp h))
    exact hn ⟨hp.1, ⟨hp0, hp.2.1.2⟩, hp.2.2⟩
  blocks_D := by
    rintro (p : V 4) ⟨hp, hn⟩
    filter_upwards [Lor.after_of_wTime (hc.far_t hp)] with q h hq
    exact hn ⟨hp.1, hp.2.1, h.trans_lt hq.2.2⟩
  prev_all := by
    rintro (p : V 4) ⟨hp, hn⟩
    have hp' : p 0 < c.G := hp.2.1.2.lt_of_ne (fun h => hn ⟨hp.1, h, hp.2.2⟩)
    filter_upwards [Lor.before_le (hc.dn hp),
      Lor.before_le ((continuous_apply 0).continuousAt (gt_mem_nhds hp')),
      Lor.before_of_wTime (hc.far_y hp), Lor.before_of_wTime (hc.far_t hp)]
      with q h hq hy ht
    have hqy := (Far.y_nonneg.mpr hp.2.1.1).trans (neg_le_neg_iff.mp hy)
    exact ⟨h.sp_ne, ⟨Far.y_nonneg.mp hqy, hq.le⟩, ht.trans hp.2.2⟩

lemma far_ok [Lor.PushAPI] [Lor.PathTheory] : c.far.Ok c.farTab.h where
  DW := c.far_DW
  PD := c.far_PD
  entry_W := hc.far_entry
  exit_W := empty_subset _
  open_D p hp := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(Far.differentiableAt_t hp.1).continuousAt (gt_mem_nhds hp.2.2)]
      with q h hq
    exact ⟨hq.1, hq.2.1, h⟩
  open_P p hp := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(Far.differentiableAt_t hp.1).continuousAt (gt_mem_nhds hp.2.2),
      (continuous_apply 0).continuousAt (lt_mem_nhds hp.2.1.1)] with q h hq0 hq
    exact ⟨hq.1, ⟨hq0, hq.2.1.2⟩, h⟩
  blocks_entry p hp := by
    have hw := hc.far_entry hp
    filter_upwards [before_clock hc.far_margin hw
      (hc.far_Y hw (hc.G_pos.trans_le hp.2.1.ge))] with q h hq
    exact h.resolve_right (sub_le_sub_left (hq.2.1.2.trans hp.2.1.ge) c.G).not_gt
  blocks_exit _ hp := hp.elim
  prev p hp := hc.far_full.prev_all p ⟨c.far_DW (c.far_PD hp.1), hp.2⟩
  next := by
    rintro (p : V 4) ⟨hp, -⟩
    have hw := c.far_DW (c.far_PD hp)
    filter_upwards [after_clock hc.far_margin hw (hc.far_Y hw hp.2.1.1),
      Lor.after_le (hc.dn hw),
      Lor.after_le ((Far.differentiableAt_t hp.1).continuousAt (gt_mem_nhds hp.2.2)),
      Lor.after_le ((continuous_apply 0).continuousAt (lt_mem_nhds hp.2.1.1))]
    rintro q (rfl | h) hq ht hq0
    · exact hw
    · exact ⟨hq.sp_ne, ⟨hq0.le, ((sub_lt_sub_iff_left _).mp h).le.trans hp.2.1.2⟩, ht.le⟩

lemma far_sweep [Lor.PushAPI] [Lor.PathCalc] [Lor.LimitAPI] :
    c.far.Sweep c.farTab.h := by
  obtain ⟨_, hu, sub, -⟩ := hc.far_margin
  have ht : c.farTab.h.TemporalOn (Far.t - Far.y) c.far.W :=
    fun _ hp => (hc.far_clocks hp).self_of_nhds.2.2.1
  have hs := ht.stronglyCausal (hu.good.mono sub)
  have slab : ∀ p : V 4, p ∈ c.far.W → p 0 ∈ Icc 0 c.G := fun _ hp => hp.2.1
  constructor
  · intro f hf
    obtain ⟨p, h, hp⟩ := escape hs c.closed_far slab hf (Real.exp (-Far.t (f 0)))
    exact (t_lt hp).not_ge (h.test_le (fun _ hp => (hc.far_t hp).self_of_nhds))
  · intro f hf hf0
    obtain ⟨p, h, hp⟩ := escape hs.reverse c.closed_far slab hf (c.G / Far.y (f 0))
    have hmono : Far.y (f 0) ≤ Far.y p := neg_le_neg_iff.mp
      (h.of_reverse.test_le (fun _ hp => (hc.far_y hp).self_of_nhds))
    apply hp.not_ge
    rw [← Far.exp_neg_t h.right_mem.1, le_div_iff₀ (Far.y_pos.mpr hf0.2.1.1)]
    apply (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans
    rw [Far.y, Real.exp_neg, inv_mul_cancel_left₀ (Real.exp_pos _).ne']
    exact h.right_mem.2.1.2

end Canopy.Ok

/-! ## The gate -/

namespace Canopy.Ok

private lemma normal {F : V 4 → V 4} {z : V 3} {G : ℝ}
    (hd : DifferentiableAt ℝ F (tx 1 z))
    (he : ∀ᶠ x in 𝓝 z, F (tx 1 x) 0 = G)
    (hs : jacmat F (tx 1 z) 0 0 < 0)
    (v : V 4) (hv : 0 < v 0) :
    (jacmat F (tx 1 z) *ᵥ v) 0 < 0 := by
  have hd' : DifferentiableAt ℝ (fun p => F p 0) (tx 1 z) :=
    differentiableAt_pi.mp hd 0
  have hz (i : Fin 3) : jacmat F (tx 1 z) 0 i.succ = 0 := by
    rw [jacmat_apply, ← pd_apply hd, ← pd_tx_right hd']
    exact (Filter.EventuallyEq.pd_eq he).trans (pd_const G)
  change ∑ i : Fin (3+1), jacmat F (tx 1 z) 0 i * v i < 0
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun i _ => show jacmat F (tx 1 z) 0 i.succ *
    v i.succ = 0 from mul_eq_zero_of_left (hz i) _), add_zero]
  exact mul_neg_of_neg_of_pos hs hv

private lemma oriented {m : Mat 4 4} (hm : Sliced m)
    {d : Cone 4} (hd : d.Good) (ht : d.temporal (-Pi.single 0 1))
    {A : Mat 4 4} (ha : A.det ≠ 0)
    (hs : (A *ᵥ sliceFlow m) 0 < 0) (he : m = pull d.g A) :
    d.pull A = Cone.ofSlice m := by
  symm
  apply hm.good.eq_of_time (hd.pull ha) he hm.sliceFlow_time
  rw [Cone.pull_time, hd.time_iff_temporal ht, ← bil_pull, ← he, neg_dotProduct,
    single_one_dotProduct]
  exact ⟨hm.sliceFlow_time.1, neg_pos.mpr hs⟩

private def Here (c : Canopy) (k : ℕ) (p : V 4) : Prop :=
  CdAt (flat 4) (flat 4) (k+1 : ℕ∞ω) c.bridge p ∧
  (jac (flat 4) (flat 4) c.bridge p).det ≠ 0 ∧
  c.farTab.Ω (c.bridge p) = 1 ∧
  (c.farTab.h.cone (c.bridge p)).pull (jac (flat 4) (flat 4) c.bridge p) =
    c.midTab.h.cone p

private lemma tx_of_exit (hp : p ∈ c.mid.exit) : ∃ z, tx 1 z = p :=
  ⟨sp p, by rw [← hp.1, tx_sp]⟩

section
variable [Far.FrameAPI] (hc : c.Ok k)
include hc

/-- Collar germ at a gate point. For the time orientation, test the
Jacobian on the middle slice flow; its Y component is negative,
also in an ambient neighborhood. -/
private lemma here (hp : p ∈ c.mid.exit) :
    ∀ᶠ q in 𝓝 p, Here c k q := by
  obtain ⟨z, rfl⟩ := tx_of_exit hp
  have hb := hc.joins z hp.2
  have hcd := hb.cd
  have hj : ContinuousAt (jacmat c.bridge) (tx 1 z) :=
    (hcd.jacmat (r := k) (by rw [Nat.cast_add, Nat.cast_one])).continuousAt
  have hv := hc.vac _ (c.mid_exit hp)
  have hs := hv.self_of_nhds.sliced
  have hsign : ∀ᶠ q in 𝓝 (tx 1 z), (jacmat c.bridge q *ᵥ sliceFlow (c.m q)) 0 < 0 := by
    have hf : ContinuousAt (fun q => sliceFlow (c.m q)) (tx 1 z) :=
      hv.self_of_nhds.cd.continuousAt.tendsto.sliceFlow hs
    apply ((continuous_apply 0).continuousAt.tendsto.comp (hj.matrix_mulVec hf)) (gt_mem_nhds ?_)
    apply normal (G := c.G) (hcd.differentiableAt (by positivity)) _ hb.sign
    · rw [hs.sliceFlow_zero]
      exact zero_lt_one
    · exact hb.gate.mono fun x h => by rw [h]; rfl
  have hf := hcd.continuousAt.tendsto
  have he := (hc.maps hp).2.1
  have hω : ∀ᶠ y in 𝓝 (c.bridge (tx 1 z)), c.farTab.Ω y = 1 :=
    Far.tab_gate hc.G_pos he
  filter_upwards [hv, hcd.eventually (by simp), hj.matrix_det.eventually_ne hb.jac,
    hsign, hb.metric, hf.eventually hω, hf.eventually (hc.dn (hc.far_entry (hc.maps hp)))]
    with q hm hcd' hj' hsign' hmetric hω' hd
  rw [Nat.cast_add, Nat.cast_one] at hcd'
  unfold Here
  rw [← jacmat_eq_jac]
  refine ⟨(cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr hcd', hj', hω', ?_⟩
  have hpos : 0 < c.bridge q 0 :=
    (Far.tab_Ω_pos hc.G_pos hc.len_pos).mp (hω'.symm ▸ zero_lt_one)
  have heq : (c.farTab.h.cone (c.bridge q)).g = c.len ^ 2 • Far.phys c.h (c.bridge q) := by
    rw [← Tab.g_eq hω']
    exact Far.tab_g_mat hc.G_pos hc.len_pos hpos
  apply oriented hm.sliced (d := c.farTab.h.cone _) hd.good (hd.temporal_neg_Y hpos) hj' hsign'
  rw [heq]
  exact hmetric

private noncomputable def collar (c : Canopy) (k : ℕ) :=
  c.bridge.restr {p | Here c k p}

omit [Far.FrameAPI] hc in
private lemma copy : c.midTab.Copy c.farTab k (collar c k) := by
  have hi : ∀ p ∈ (collar c k).source, Here c k p :=
    fun p hp => show p ∈ {p | Here c k p} from interior_subset hp.2
  exact ⟨⟨⟨(collar c k).open_source, fun _ hp => (collar c k).map_source hp,
    fun p hp => (hi p hp).1.cdWithinAt, fun p hp => (hi p hp).2.2.2,
    fun p hp => (hi p hp).2.1⟩, (collar c k).injOn⟩, fun p hp => (hi p hp).2.2.1⟩

private lemma collar_source : c.mid.exit ⊆ (collar c k).source :=
  fun _ hp => ⟨hc.source hp, mem_interior_iff_mem_nhds.mpr (hc.here hp)⟩

end

variable {t : ℝ} {z : V 3}

private lemma cd_tx {n : ℕ∞ω} : CdAt (flat 3) (flat 4) n (tx t) z :=
  (cdAt_iff_contDiffAt (flat 3) (flat 4)).mpr (contDiffAt_const.tx contDiffAt_id)

variable (hc : c.Ok k)
include hc

private lemma space (hp : tx t z ∈ c.mid.W) :
    (c.midTab.h.first (flat 3) (tx t) z).PosDef := by
  change (pull (c.m _) (jac (flat 3) (flat 4) (tx t) z)).PosDef
  rw [← jacmat_eq_jac, jacmat_tx_eq_sliceIncl]
  exact (hc.sliced hp).sliceIncl_posDef

private lemma clock (hp : tx t z ∈ c.mid.W) :
    c.midTab.Clock (tx t) z (fun p : V 4 => p 0 - t) := by
  refine ⟨?_, Eventually.of_forall fun _ => sub_self _⟩
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  change (Lor.ofSlice c.m).TemporalAt (fun p : V 4 => L p - t) (tx t z)
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr
    (L.contDiff.contDiffAt.sub contDiffAt_const), ?_⟩
  intro v hv hn
  rw [jac_line, fderiv_sub_const, L.fderiv]
  exact (hc.sliced hp).causal_pos hv hn

section
variable [Far.FrameAPI] [SpliceAPI] [Lor.PathCalc]

private lemma only (p : V 4) (hp : p ∈ c.mid.exit) :
    ∀ᶠ q in 𝓝 p, q ∈ c.mid.W → c.bridge q ∈ c.far.W → q ∈ c.mid.exit := by
  obtain ⟨z, rfl⟩ := tx_of_exit hp
  have hw := c.mid_exit hp
  have hf := hc.maps hp
  have ht : c.midTab.Clock (tx 1) z (fun q => c.G - c.bridge q 0) := by
    refine ⟨copy.iso.pull_temporalAt (hc.collar_source hp)
      (hc.far_Y (hc.far_entry hf) (hc.G_pos.trans_le hf.2.1.ge)), ?_⟩
    filter_upwards [(hc.joins z hp.2).gate] with x hx
    exact sub_eq_zero.mpr (congrFun hx 0).symm
  filter_upwards [SpliceAPI.clock_sign ht (hc.clock hw) cd_tx (hc.space hw)
    (hc.sliced hw).good] with q h hq hq'
  exact ⟨hq.1.2.antisymm (sub_nonneg.mp (h.2.mp (sub_nonneg.mpr hq'.2.1.2))), hq.2⟩

lemma exists_roof [Lor.PushAPI] : ∃ Y : Tab, ∃ r : Roof Y,
    Y.Ok 0 k univ ∧ r.Placed k c := by
  have hf : c.far.entry.Nonempty := ⟨Far.stereo false (tx c.G (tx c.last 0)),
    Far.sp_stereo_ne_zero _ _, rfl, (Far.t_stereo ..).le⟩
  have hm : c.mid.exit.Nonempty :=
    (hc.seam.symm ▸ hf : (c.bridge '' c.mid.exit).Nonempty).of_image
  have closed (b : ℝ) {A : Set (V 4)} (he : A ⊆ {p | p 0 = b}) :
      closure A ⊆ {p | p 0 = b} :=
    closure_minimal he (isClosed_eq (continuous_apply 0) continuous_const)
  obtain ⟨Y, m, f, ho, hm', hf', hmatch, hinter⟩ :=
    SpliceAPI.stick hc.mid_margin hc.far_margin (hm.mono c.mid_exit) (hf.mono hc.far_entry)
      copy c.mid_exit (hc.maps.mono_right hc.far_entry) hc.collar_source
      (fun _ hp => ⟨closed 1 (fun _ h => h.1) hp.1, hp.2.2⟩)
      (by change closure (c.bridge '' _) ∩ _ ⊆ c.bridge '' _
          rw [hc.seam]
          exact fun _ hp => ⟨hp.2.1, closed c.G (fun _ h => h.2.1) hp.1, hp.2.2.2⟩)
      hc.only
  exact ⟨Y, ⟨m, f⟩, ho, hm', hf', hinter, hmatch⟩

end

/-! ## The marked bottom -/

lemma mid_above : c.midTab.Above c.mid.W (tx 0) c.start where
  maps := c.start_maps
  cd _ _ := cd_tx
  space _ hz := hc.space (c.start_maps hz)
  inj := by
    intro _ _ _ _ e
    simpa only [sp_tx] using congrArg sp e
  proper := by
    intro (p : V 4) hp S hs
    have hp0 : p 0 = 0 := by
      have hc0 : IsClosed {p : V 4 | p 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
      exact closure_minimal (by rintro _ ⟨_, _, rfl⟩; rfl) hc0 hs
    have he : tx 0 (sp p) = p := by rw [← hp0, tx_sp]
    refine ⟨sp p, show c.side _ ≤ _ from he.symm ▸ hp.2, he, ?_⟩
    refine closure_mono ?_ (mem_closure_image (f := sp) (spCLM 3).continuous.continuousAt hs)
    rintro _ ⟨_, ⟨_, hz, rfl⟩, rfl⟩
    rw [sp_tx]
    exact hz.2
  clock _ hz := by
    refine ⟨_, hc.clock (c.start_maps hz), Eventually.of_forall fun p hp =>
      ⟨sub_nonneg.mpr hp.1.1, fun e => ?_⟩⟩
    exact c.entry_eq.subset ⟨sub_eq_zero.mp e, hp.2⟩

lemma mid_data {d : Data} (hz : z ∈ c.start)
    (hd : (Lor.ofSlice c.m).data (tx 0) =ᶠ[𝓝 z] d) :
    c.midTab.DataAt (tx 0) d z := by
  refine ⟨cd_tx, .refl .., ?_, ?_⟩
  · rw [c.midTab_g]
    exact hc.space (c.start_maps hz)
  · rw [c.midTab_g]
    exact hd

end Canopy.Ok

namespace Roof

variable {X Y : Tab} {e : OpenPartialHomeomorph X.N Y.N}

@[expose] def trans (r : Roof X) (e : OpenPartialHomeomorph X.N Y.N) : Roof Y where
  mid := r.mid.trans e
  far := r.far.trans e

lemma core_trans (r : Roof X) : (r.trans e).core c = e '' r.core c := by
  change (e ∘ r.mid) '' _ ∪ (e ∘ r.far) '' _ = _
  rw [image_comp, image_comp, ← image_union]
  rfl

variable {r : Roof X}

namespace Placed

lemma trans (hr : r.Placed k c) {S} (he : X.Patch Y k S e)
    (hs : r.core c ⊆ S) : (r.trans e).Placed k c := by
  have hl := subset_union_left.trans hs
  have hr' := subset_union_right.trans hs
  refine ⟨hr.mid.trans he hl, hr.far.trans he hr', ?_, fun p hp => (hr.match_germ p hp).fun_comp e⟩
  change (e ∘ r.mid) '' _ ∩ (e ∘ r.far) '' _ = (e ∘ r.mid) '' _
  rw [image_comp, image_comp, image_comp, ← hr.inter]
  exact (e.injOn.image_inter (hl.trans he.source) (hr'.trans he.source)).symm

variable (hr : r.Placed k c) (hc : c.Ok k)
include hr hc

lemma above [SurfaceAPI] [Lor.PathCalc] : X.Above (r.core c) r.mark c.start := by
  have h : X.Above (r.inner c).W r.mark c.start :=
    hc.mid_above.map hr.mid.toCopy hr.mid.source
  refine ⟨⟨h.maps.mono_right subset_union_left, h.cd, h.space, ?_, h.inj⟩, ?_⟩
  · intro x _ S hs
    have sub : r.mark '' (c.start ∩ S) ⊆ _ := (h.maps.mono_left inter_subset_left).image_subset
    exact h.proper x (closure_minimal sub hr.mid.closed hs) S hs
  · intro z hz
    obtain ⟨t, ht, hs⟩ := h.clock z hz
    refine ⟨t, ht, ?_⟩
    filter_upwards [hs, hr.far.closed.isOpen_compl.mem_nhds (hr.mark_notMem hz)]
      with x hs hn hx
    exact hs (hx.resolve_right hn)

lemma data [SurfaceAPI] [Lor.PushAPI] {z} (hz : z ∈ c.start) {d : Data}
    (hd : (Lor.ofSlice c.m).data (tx 0) =ᶠ[𝓝 z] d) :
    X.DataAt r.mark d z := by
  obtain ⟨_, hu, sub, -⟩ := hc.mid_margin
  exact (hc.mid_data hz hd).map hr.mid.toCopy (hr.mid.source (c.start_maps hz)) hu
    (sub (c.start_maps hz))

/-! ## Placed tiles in the common manifold -/

variable [Lor.PathTheory] [Lor.PushAPI]

lemma inner_ok : (r.inner c).Ok X.h :=
  hc.mid_ok.image hr.mid.iso.toLocalIso hr.mid.source

lemma inner_full : (r.inner c).Full X.h :=
  hc.mid_full.image hc.mid_ok hr.mid.iso.toLocalIso hr.mid.source

lemma inner_sweep [Lor.LimitAPI] : (r.inner c).StrongSweep X.h :=
  hc.mid_sweep.image hr.mid.iso.toLocalIso hr.mid.source

variable [Far.FrameAPI]

lemma outer_ok : (r.outer c).Ok X.h :=
  hc.far_ok.image hr.far.iso.toLocalIso hr.far.source

lemma outer_full : (r.outer c).Full X.h :=
  hc.far_full.image hc.far_ok hr.far.iso.toLocalIso hr.far.source

lemma outer_sweep [Lor.LimitAPI] : (r.outer c).Sweep X.h :=
  hc.far_sweep.image hc.far_ok hr.far.iso.toLocalIso hr.far.source

end Placed

lemma outer_exit (r : Roof X) (c : Canopy) : (r.outer c).exit = ∅ := image_empty _

namespace Placed

variable (hr : r.Placed k c)
include hr

lemma mid_mem_D (hp : p ∈ c.mid.W) : r.mid p ∈ (r.inner c).D ↔ p ∈ c.mid.D :=
  r.mid.injOn.mem_image_iff (c.mid_DW.trans hr.mid.source) (hr.mid.source hp)

lemma far_mem_D (hp : p ∈ c.far.W) : r.far p ∈ (r.outer c).D ↔ p ∈ c.far.D :=
  r.far.injOn.mem_image_iff (c.far_DW.trans hr.far.source) (hr.far.source hp)

lemma mark_mem_D {z} (hz : z ∈ c.start) :
    r.mark z ∈ (r.inner c).D ↔ c.side (tx 0 z) < c.last :=
  (hr.mid_mem_D (c.start_maps hz)).trans (and_iff_right (c.start_maps hz).1)

lemma inner_one (x : X.N) (hx : x ∈ (r.inner c).W) : X.Ω x = 1 := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact hr.mid.omega p (hr.mid.source hp)

lemma inner_P : (r.inner c).P = X.Region (r.inner c).D := by
  refine Subset.antisymm (fun x hx => ⟨hx, ?_⟩) (fun _ hx => hx.1)
  have hw : x ∈ (r.inner c).W := image_mono c.mid_DW hx
  rw [hr.inner_one x hw]
  exact zero_lt_one

variable (hc : c.Ok k)
include hc

lemma outer_entry : (r.outer c).entry = (r.inner c).W ∩ (r.outer c).W :=
  (hr.seam hc).symm.trans hr.inter.symm

lemma outer_D (x : X.N) (hx : x ∈ (r.outer c).entry) :
    x ∈ (r.inner c).D ↔ x ∈ (r.outer c).D := by
  rw [← hr.seam hc] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [hr.mid_mem_D (c.mid_exit hp), hr.match_eq hp, hr.far_mem_D (hc.far_entry (hc.maps hp))]
  exact hc.regions p hp

lemma far_pos (hp : p ∈ c.far.W) : 0 < X.Ω (r.far p) ↔ 0 < p 0 := by
  erw [hr.far.omega p (hr.far.source hp)]
  exact Far.tab_Ω_pos hc.G_pos hc.len_pos

lemma outer_nonneg (x : X.N) (hx : x ∈ (r.outer c).W) : 0 ≤ X.Ω x := by
  obtain ⟨p, hp, rfl⟩ := hx
  erw [hr.far.omega p (hr.far.source hp)]
  exact (Far.tab_Ω_nonneg hc.G_pos hc.len_pos).mpr hp.2.1.1

lemma outer_P : (r.outer c).P = X.Region (r.outer c).D := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, c.far_PD hp, rfl⟩, (hr.far_pos hc (c.far_DW (c.far_PD hp))).mpr hp.2.1.1⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, h⟩
    exact ⟨p, ⟨hp.1, ⟨(hr.far_pos hc (c.far_DW hp)).mp h, hp.2.1.2⟩, hp.2.2⟩, rfl⟩

/-- Any development with this far patch and correctly marked opens is in
the scope of the Sky lemmas if Ω is positive on the remaining pieces. -/
lemma completed {P D : Set X.N}
    (ho : X.Ok 0 k univ) (hp : IsOpen P) (he : P = X.Region D)
    (hD : (r.outer c).D ⊆ D)
    (hrest : ∀ x ∈ D, 0 < X.Ω x ∨ x ∈ (r.outer c).D) :
    Far.Completed k c.h c.G c.last c.len X r.far P D where
  c_pos := hc.len_pos
  ok := ho
  patch := hr.far
  isOpen := hp
  nonneg x hx := (hrest x hx).elim le_of_lt fun h => hr.outer_nonneg hc x (image_mono c.far_DW h)
  region := he
  face := by
    rw [he]
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      have hw := Far.face_subset_core hc.G_pos hq
      exact ⟨hD ⟨q, ⟨hq.1, hw.2.1, hq.2.2⟩, rfl⟩,
        fun h => ((hr.far_pos hc hw).mp h.2).ne' hq.2.1⟩
    · rintro x ⟨hx, hn⟩
      obtain ⟨q, hq, rfl⟩ := (hrest x hx).resolve_left (fun h => hn ⟨hx, h⟩)
      exact ⟨q, ⟨hq.1, hq.2.1.1.eq_or_lt.resolve_right
        (fun h => hn ⟨hx, (hr.far_pos hc (c.far_DW hq)).mpr h⟩) |>.symm, hq.2.2⟩, rfl⟩
  maps q hq h := hD ⟨q, ⟨hq.1, hq.2.1, h⟩, rfl⟩

end Placed
end Roof

end

open _root_.Set _root_.Filter World World.Panel
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## The full assembly -/

section

variable [LowerAPI] [SurfaceAPI] [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI]
  [Far.FrameAPI] [CurvatureAPI] [PDE.RegularityPropagation]

/-- Verification in the final atlas, given correct base layout and roof
placement. -/
theorem layout_ok {k : ℕ} {gi ge : Metric} {s : Trim} {c : Canopy} {d : Data}
    (high : 40 ≤ k) (hc : c.Ok k)
    (le : ∀ z, c.side (tx 0 z) ≤ c.last ↔ z ∈ labels s.ann)
    (lt : ∀ z, c.side (tx 0 z) < c.last ↔ z ∈ labels s.phys)
    (L : Layout) (hu : L.u.Good d)
    (base : L.base.Ok 0 k gi ge s) (pl : L.roof.Placed k c)
    (germ : ∀ z ∈ c.start, L.base.mark =ᶠ[𝓝 z] L.roof.mark)
    (inter : L.base.kernel s ∩ L.roof.core c = L.base.mark '' c.start) :
    L.Ok k gi ge s c d := by
  have e : topics L.u s.ann = c.start :=
    (hu.topics _).trans (Set.ext le).symm
  have mark : EqOn L.base.mark L.roof.mark c.start :=
    fun _ hz => (germ _ hz).eq_of_nhds
  have seam : L.base.kernel s ∩ (L.roof.inner c).W = L.base.mark '' c.start := by
    rw [← inter]
    refine Subset.antisymm (fun _ h => ⟨h.1, Or.inl h.2⟩) ?_
    intro x hx
    refine ⟨hx.1, ?_⟩
    rw [inter, mark.image_eq] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact Roof.mark_mem hz
  rw [mark.image_eq] at inter
  have dj : Disjoint (L.base.kernel s) (L.roof.outer c).W := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨z, hz, rfl⟩ := inter.subset ⟨hx, Or.inr hy⟩
    exact pl.mark_notMem hz hy
  have flat : (L.outline c).Flat k gi ge s d := {
    base := base
    inner_ok := pl.inner_ok hc
    inner_closed := pl.mid.closed
    inner_P := pl.inner_P
    inner_entry := by
      rw [e]
      exact (L.roof.entry_eq c).trans mark.image_eq.symm
    seam := by rw [e]; exact seam
    seam_D := by
      rw [e]
      intro z hz
      change L.base.mark z ∈ (L.roof.inner c).D ↔ _
      rw [mark hz, pl.mark_mem_D hz, lt]
    inner_exit := pl.seam hc
    outer_ok := pl.outer_ok hc
    outer_closed := pl.far.closed
    outer_P := pl.outer_P hc
    disjoint := dj
    outer_entry := pl.outer_entry hc
    outer_D := pl.outer_D hc
    outer_exit := L.roof.outer_exit c
    under_good := hu
    inner_sweep := (pl.inner_sweep hc).sweep
    outer_sweep := pl.outer_sweep hc
    inner_full := pl.inner_full hc
    outer_full := pl.outer_full hc }
  have ok := flat.outline.chain_ok
  have cp : Far.Completed k c.h c.G c.last c.len L.Y L.roof.far
      (L.world c s).P (L.world c s).D := by
    apply pl.completed hc base.ok (ok.open_P base.ok.good) flat.outline.region
    · rw [Outline.D_eq]
      exact fun _ hx => .inr (.inr (.inr (.inr (.inr hx))))
    intro x hx
    apply Or.imp_left flat.outline.pos
    rw [Outline.D_eq] at hx
    rw [Outline.P_eq, flat.past_P]
    rcases hx with hx|hx|hx|hx|hx|hx
    · exact .inl (.inl hx)
    · exact .inl (.inr (.inl hx))
    · exact .inl (.inr (.inr (.inl hx)))
    · exact .inl (.inr (.inr (.inr (.inl hx))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl hx)))))
    · exact .inr hx
  refine ⟨high, hc, le, lt, pl, fun z hz => (germ z hz).symm, inter, flat, cp,
    flat.ready (by exact_mod_cast high) (hc.ready.sky_ok cp), flat.outline.upper_eq,
    ?_, ?_, ?_, ?_, fun _ => flat.outline.ec_symm_mem_D, fun _ => flat.outline.ec_symm_mem_P⟩
  · exact fun _ hp => (ok.mem_D (i := .inner) ⟨_, hp, rfl⟩).trans (pl.mid_mem_D hp)
  · exact fun _ hp => (ok.mem_P (i := .inner) ⟨_, hp, rfl⟩).trans (pl.mid_mem_D hp)
  · exact fun _ hp => (ok.mem_D (i := .outer) ⟨_, hp, rfl⟩).trans (pl.far_mem_D hp)
  · intro p hp
    apply (ok.mem_P (i := .outer) ⟨_, hp, rfl⟩).trans
    exact L.roof.far.injOn.mem_image_iff (fun _ h => pl.far.source (c.far_DW (c.far_PD h)))
      (pl.far.source hp)

public theorem makeLayoutAPI [UnderAPI] [SpliceAPI] [SecondAPI] : LayoutAPI := by
  constructor
  intro k gi ge s c d f high hc le lt hd payload data
  obtain ⟨u, hu⟩ := UnderAPI.exists_good hd
  have under := hu.ok hc.ready.min hc.ready.max
  obtain ⟨X, l, low⟩ := payload.lower under (fun z _ => hu.dataAt z)
  obtain ⟨Y, r, ok, pl⟩ := hc.exists_roof

  -- Apply the Cauchy seam gluing theorem at the rounded fold.
  have e : topics u s.ann = c.start := (hu.topics _).trans (Set.ext le).symm
  have below := low.below
  have ne := under.nonempty_topics s.ann
  rw [e] at below ne
  have margin := ok.margin (subset_univ _) pl.closed
  have stitch : ∀ z ∈ c.start, ∃ f, X.DataAt l.mark f z ∧ Y.DataAt r.mark f z := by
    intro z hz
    refine ⟨f, low.dataAt payload (e.symm ▸ hz) (fun _ => hu.dataAt z), pl.data hc hz ?_⟩
    have cont : ContinuousAt (tx 0) z := continuousAt_const.tx continuousAt_id
    filter_upwards [cont.eventually (hc.vac _ (c.start_maps hz)), data z hz] with y vac eq
    exact (Coord.sliceData_eq_induced vac.sliced).symm.trans eq
  obtain ⟨Z, a, b, hz, h⟩ := SpliceAPI.splice low.margin_kernel margin below
    (pl.above hc) ne stitch

  -- Make the final smooth placement; the copies and the overlap
  -- through this last atlas change retain all seam conditions.
  obtain ⟨F, j, ic, hj, -, base⟩ := (low.copy hz h.left).correct
  have sp := h.trans hj (subset_univ _)
  let L : Layout := ⟨u, F, ⟨(l.copy a).copy j, ic⟩, r.trans (b.trans j)⟩
  have mark : L.base.mark = (a.trans j) ∘ l.mark := by
    change ((l.copy a).copy j).mark = _
    rw [Lower.mark_copy, Lower.mark_copy]; rfl
  refine ⟨L, layout_ok high hc le lt L hu base (pl.trans sp.right Subset.rfl) ?_ ?_⟩
  · rw [mark]
    exact sp.match_germ
  rw [mark]
  change ((l.copy a).copy j).kernel s ∩ (r.trans (b.trans j)).core c = _
  rw [Lower.kernel_copy, Lower.kernel_copy, image_image, Roof.core_trans]
  exact sp.inter

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.makeLayoutAPI

end

/-! ## The launch stages -/

open Middle
open scoped Assembly.Target

/-- For arbitrary choice on rows not of interest. -/
public theorem nonempty_layout : Nonempty Layout :=
  let X : Tab := ⟨flat 4, Lor.ofSlice 0, 0⟩
  let u : Under := ⟨X, ∅, fun _ => (0 : V 4), ∅⟩
  let e := OpenPartialHomeomorph.refl (V 4)
  ⟨u, X, ⟨⟨e, e⟩, e⟩, ⟨e, e⟩⟩

attribute [local instance] nonempty_layout

section

variable [Run] [Deck] [Mids] [Labels] [Fars] [Trims]

@[instance_reducible, expose]
public noncomputable def makeLayouts [Chambers] [Rear] : Layouts where
  L n := Classical.epsilon fun L =>
    L.Ok (Run.r + 100) (Chambers.gi n) (Rear.g n) (Trims.trim n) (canopy n) (Run.d n)

lemma canopy_event [DeckOK] [MidsOK] [LabelsOK] [BridgesOK] [LaunchMode] [FarsOK] [TrimsOK] :
    ∀ᶠ n in atTop, (canopy n).Ok (Run.r + 100) := by
  obtain ⟨ε, M, he, hM, -, run⟩ := MidsOK.runs
  obtain ⟨C, -, f, -, far⟩ := FarsOK.reaches
  have geom := DeckOK.geom
  filter_upwards [TrimsOK.cuts, run, LabelsOK.valid.mark, BridgesOK.joins,
    MidsOK.unit.eventually (lt_mem_nhds one_pos), far] with n cut mid mark joins len out
  refine Canopy.ok rfl geom.gap (geom.mid_hi.trans geom.radial.center).le cut len
    (out.2.worldReady (by omega) (by omega) cut.low) ?_ ?_ (mark.of_le (by omega)) ?_
  · intro p hp
    filter_upwards [(geom.slab_open _ _).mem_nhds (Base.box_subset he hp)] with q hq
    exact (mid q hq).1.of_le (by omega)
  · exact ⟨M, hM, fun p hp => (mid p (Base.box_subset he hp)).2.1⟩
  · intro z hz hL
    obtain ⟨s, b⟩ := joins z hz hL
    exact ⟨s, b.of_le (by omega)⟩

public theorem makeLayoutsOK [Chambers] [Rear] [DeckOK] [MidsOK] [LabelsOK] [BridgesOK]
    [LaunchMode] [FarsOK] [TrimsOK]
    [LaunchBase] [LaunchConvergence] [Folds] [WideTrims] [WidePayload] [TrimsFit] [TraceOK]
    [LayoutAPI] :
    @LayoutsOK _ _ _ _ _ _ _ _ makeLayouts := by
  let := makeLayouts
  constructor
  filter_upwards [TrimsOK.cuts, LaunchConvergence.wide, canopy_event, WidePayload.event,
    TrimsFit.sub, TraceOK.traces] with n cut wide hc payload sub trace
  have hk : 30 ≤ Run.r + 100 := by omega
  have le : Run.r + 100 ≤ Run.foldOrder := Nat.add_le_add_left (by decide) _
  refine Classical.epsilon_spec (LayoutAPI.build (by omega) hc cut.bottom_le cut.bottom_lt
    wide.toSmoothVac ((payload _ (by exact_mod_cast hk) (by exact_mod_cast le)).narrow
      cut.good sub) ?_)
  intro z hz
  have hz' := cut.sub (tx 0 z) ((canopy n).start_maps hz).1 hz
  rw [sp_tx] at hz'
  filter_upwards [(DeckOK.geom.region_open _).mem_nhds hz'] with y hy
  exact trace hy

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.makeLayouts SmoothBranching.Glue.makeLayoutsOK

/-! ## Packaging the conclusions -/

attribute [local instance] makeWorlds makeSkies

section

variable [Run] [Chambers] [Rear] [Deck] [Mids] [Labels] [Fars] [Trims] [Layouts] [LayoutsOK]

public theorem makeWinStrong [LaunchMode] [FarsOK] [TrimsOK] [Far.FrameAPI] :
    WinStrong where
  success := by
    intro hd
    obtain ⟨C, -, f, -, far⟩ := FarsOK.reaches
    filter_upwards [TrimsOK.cuts, LayoutsOK.ok, far] with n cut hw out
    exact hw.canopy.ready.strong hw.completed (out.2.strongEst hd cut.low.le)

public theorem makeSwitchMap : SwitchMap where
  ok := by
    filter_upwards [LayoutsOK.ok] with n hw x hx
    exact (Layouts.L n).base.switch_germ (hw.base.ibox.source hx.1)

end

open Far.SkyChart in
lemma skyEnds {k : ℕ} {gi ge : Metric} {s : Trim} {c : Canopy} {d : Data} {L : Layout}
    (h : L.Ok k gi ge s c d) :
    Crease.SkyEnds (L.world c s) (L.sky c) := by
  intro θ
  obtain ⟨t, -, ht, tend⟩ := exists_seq_strictMono_tendsto c.last
  obtain ⟨ξ, φ, hφ, lim⟩ :=
    CompactSpace.tendsto_subseq fun n => Far.SkyChart.angle c.h (t n, θ)
  let p := cart 0 c.last ξ
  have end_t : Far.t p = c.last := t_cart ..
  have hw : p ∈ c.far.W := ⟨sp_cart_ne _ _ _, ⟨le_rfl, h.canopy.G_pos.le⟩, end_t.le⟩
  refine ⟨L.roof.far p, ⟨h.far_upper hw, fun hx =>
    ((h.far_D hw).mp hx).2.2.ne end_t⟩, ?_⟩

  have cont : Continuous fun x : ℝ × sph 2 => cart 0 x.1 x.2 := by
    have ci : Continuous (sph.incl : sph 2 → _) := continuous_subtype_val
    exact continuous_const.tx ((Real.continuous_exp.comp continuous_fst.neg).smul
      (ci.comp continuous_snd))
  have cp := L.roof.far.continuousAt (h.placed.far.source hw)
  refine mem_closure_of_tendsto (cp.tendsto.comp (cont.continuousAt.tendsto.comp
    ((tend.comp hφ.tendsto_atTop).prodMk_nhds lim))) ?_
  refine .of_forall fun i => ⟨_, strictMono_optical (ht (φ i)), ?_⟩
  change L.roof.far (cart 0 (logTime _) (Far.SkyChart.angle c.h (logTime _, θ))) = _
  rw [logTime_optical]
  rfl

public theorem makeSkyTop [Run] [Chambers] [Rear] [Deck] [Mids] [Labels] [Fars] [Trims]
    [Layouts] [LayoutsOK] : Crease.SkyTop :=
  ⟨LayoutsOK.ok.mono (fun _ hw => skyEnds hw)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.makeWinStrong SmoothBranching.Glue.makeSwitchMap
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Glue.makeSkyTop

lemma geometry [Lor.PathTheory] [LowerAPI]
    {k : ℕ} {gi ge : Metric} {c : Canopy} {d : Data} {L : Layout}
    (hw : L.Ok k gi ge Trim.full c d) (barrier : Geometry.Radial ge stop) :
    Crease.Geometry (L.world c Trim.full) := by
  have full := hw.base.tiles.e_full rfl barrier
  refine ⟨Trim.full_ann, hw.flat.past_W full, hw.flat.past_D full, ?_⟩
  intro x hx _ hne
  have hp := hw.base.ebox.mapsTo hx
  have hc := Trim.full.ann_subset hp
  rw [← hw.base.ebox.left_inv hx]
  apply (hw.ec_P hp).mpr
  rw [Trim.full_phys]
  exact ⟨hc, lt_of_le_of_ne hc.2.2 hne⟩

section

attribute [local instance] Crease.rear

variable [Run] [Chambers] [Deck] [Mids] [Labels] [Fars] [Layouts]

public theorem makeOutdoorC [Trims] [LayoutsOK] [LowerAPI] [SurfaceAPI]
    [Lor.PathTheory] [Lor.LimitAPI] [CurvatureAPI] [PDE.RegularityPropagation]
    [ClearRear] : OutdoorC where
  ready := by
    filter_upwards [LayoutsOK.ok, ClearRear.fine] with n hw fine
    exact hw.flat.ready_inf (by exact_mod_cast hw.high) hw.sky
      (fun p hp => fine p ((Trims.trim n).ann_subset hp))

attribute [local instance] fixedTrims

public theorem makeOuterWalls [LayoutsOK] [LowerAPI] [Lor.PathTheory] [Network] :
    Crease.OuterWalls where
  walls := by
    filter_upwards [LayoutsOK.ok, Network.tubes] with n hw tubes
    exact ⟨geometry hw tubes.2.outer, hw.base.match_e⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Glue.makeOutdoorC SmoothBranching.Glue.makeOuterWalls

attribute [local instance] Closed.rear

public theorem makeOutdoorA [Run] [Chambers] [Closed.Passage] [Deck] [Mids] [Labels]
    [Fars] [Trims] [Layouts] [LayoutsOK] [OptTrims] [Strips] [StripCorrect] :
    OutdoorA where
  ready := by
    filter_upwards [LayoutsOK.ok, OptTrims.opt, StripCorrect.strip] with n hw opt strip
    obtain ⟨δ, hδ⟩ := opt
    exact hw.readyA (Nat.add_le_add_left (by decide) _) hδ.covers strip

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Glue.makeOutdoorA

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
