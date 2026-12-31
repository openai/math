module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ.DZRigid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZKilling
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Perfect models for DZ

Identification of model data meeting the rigidity criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Energy Energy.Size EAlg EAlg.Weak Ultra Cyl Matrix Set Metric Filter WDZ WJ
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology

sb_fix_matrix

local notation "T" => V 4

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n l : ℕ}

/-! ## Regularity in frames -/

theorem cd_local {f : ι → T → E} {A : ℝ} (hf : ∀ i, CdBall n (f i) A) :
    LocalBounded n X f := by
  refine ⟨fun i _ hx => (hf i).isCd.contDiffAt hx, fun K hK hs => ?_⟩
  have : ContinuousOn (fun x => (max 1 (rad x)⁻¹)^n * A) K :=
    ((continuousOn_const.sup (continuous_rad.continuousOn.inv₀ (fun x hx =>
      (rad_pos_iff.mpr (hs hx)).ne'))).pow _).mul continuousOn_const
  obtain ⟨C, hc⟩ := hK.exists_bound_of_continuousOn this
  exact ⟨C, fun i x hx => (jnorm_le_cnorm (hf i).isCd (hs hx)).trans
    ((mul_le_mul_of_nonneg_left ((hf i).bound (hs hx)) (by positivity)).trans
      ((le_abs_self _).trans (hc x hx)))⟩

theorem scroll_local {f : T → E} (hf : (cdGauge n).mem f) :
    LocalBounded n X (fun i : ℤ => scroll i f) := by
  obtain ⟨_, h⟩ := hf
  exact cd_local (fun i => CdBall.recenter h i)

theorem unwrap_local [FiniteDimensional ℝ E] {f : ι → T → E} (hf : LocalBounded n X f)
    (l : ℕ) : LocalBounded n X (fun i => unwrap l (f i)) := by
  have r : Weak.Reg n X (fun x => ((rad x)^l)⁻¹) :=
    fun x hx => ((contDiffAt_rad hx).pow l).inv (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')
  exact (r.constant.prod hf).map (fun t => t.1 • t.2) (by fun_prop)

variable {p : ℕ} {g : Tensor} {w : VField} {b : BlockField}

/-- The gamma block agrees with the lower-order divergence coefficient in
cylindrical normalization. -/
def Match (g : Tensor) (w : VField) (b : BlockField) : Prop :=
  ∀ x ∈ X, unwrap 1 (fun t => (b t).gamma) x = inflation g w x

theorem Match.C_eq (h : Match g w b) {x : T} (hx : x ≠ 0) :
    C b x = (inflation g w x)ᵀ := by
  rw [← h x hx, unwrap, transpose_smul, pow_one]
  rfl

theorem Match.pull_local (h : Match g w b) (cb : (cdGauge n).mem b) :
    LocalBounded n X (fun i => pull 1 i (inflation g w)) := by
  have hb : LocalBounded n X (fun i => scroll i (fun x => (b x).gamma)) :=
    (scroll_local cb).map Block.gamma (by unfold Block.gamma; fun_prop)
  refine LocalBounded.of_local fun x hx =>
    ⟨X, isOpen_X.mem_nhds hx, _, unwrap_local hb 1, fun i y hy => ?_⟩
  rw [unwrap_scroll]
  simp only [pull, Pi.smul_apply, scroll_apply]
  rw [h _ ((dy_eq_zero i).not.mpr hy)]

theorem inflation_zero (g : Tensor) :
    inflation g 0 = fun x => chr (j1 g x) := by
  funext x
  simp [inflation, lump]

theorem match_zero (h : b.Adapted g) : Match g 0 b := by
  intro x hx
  rw [inflation_zero, unwrap, pow_one, h hx, rj1, chr_scale,
    inv_smul_smul₀ (rad_pos_iff.mpr hx).ne']

def natural (g : Tensor) (w : VField) : BlockField := tilt (-w) (block g w)

theorem match_natural (g : Tensor) (w : VField) : Match g w (natural g w) := by
  intro x hx
  rw [natural, block, tilt_tilt, two_smul ℝ, neg_add_cancel_left, unwrap,
    pow_one, tilt_gamma, canonical_adapted _ hx, rj1, chr_scale, smul_add,
    inv_smul_smul₀ (rad_pos_iff.mpr hx).ne', inflation]

theorem natural_mem (hr : Robust g) (cg : (cdGauge (n+1)).mem g) (cw : (cdGauge n).mem w) :
    (cdGauge n).mem (natural g w) :=
  tilt_mem ((cdGauge_valid n).neg_mem cw) (block_mem hr cg cw)

/-- Perfect model requirements. -/
structure Perfect (p : ℕ) (g : Tensor) (w : VField) (b : BlockField) : Prop where
  cg : IsCd 50 g
  cw : IsCd 50 w
  cb : IsCd 49 b
  good : Good g
  basis : Basis p (inflation g w) b

theorem cd {f : T → E} (h : (cdGauge n).mem f) : IsCd n f :=
  CdBall.isCd h.choose_spec

theorem reduce {f : T → E} (h : (cdGauge n).mem f) (hle : l ≤ n) :
    (cdGauge l).mem f :=
  ⟨_, CdBall.lower h.choose_spec hle⟩

def KillTest (g : Connection) : Prop :=
  ∀ z : VField, Weak.Reg 2 X z → EqOn (killOp g z) 0 X →
    (∃ C, ∀ x ∈ X, rad x * rad (z x) ≤ C) → EqOn z 0 X

theorem perfect [Tube.API] (hp : 0 < p)
    (cg : IsCd 50 g) (cw : IsCd 50 w) (cb : (cdGauge 49).mem b)
    (hr : Good g) (pos : b.Pos) (m : Match g w b) (h : KillTest (inflation g w)) :
    Perfect p g w b :=
  ⟨cg, cw, cd cb, hr, pos, m.C_eq, rigid p hp _
    ((m.pull_local (reduce cb (show 15 ≤ _ by decide))).pull _) h⟩

theorem ray_test (h : WDZ.Model g w) : KillTest (inflation g w) := by
  rintro y cy hk ⟨A, ha⟩ x hx
  obtain ⟨Ω, hl, c, hc, C, hb⟩ := h.test
  exact noWeightedKilling ⟨reduce h.cg (by decide), h.robust⟩ hc hb hl
    ((mul_nonneg (rad_nonneg _) (rad_nonneg _)).trans (ha x hx))
    (fun x hx => (cy x hx).differentiableAt (by decide)) (fun _ hx => hk hx) ha x hx

theorem of_model [Tube.API] (hp : 0 < p) (h : WDZ.Model g w) :
    Perfect p g w (natural g w) :=
  perfect hp (cd h.cg) (cd h.cw) (natural_mem h.robust h.cg (reduce h.cw (by decide)))
    h.robust.good (tilt_pos _ (block_pos ..)) (match_natural g w) (ray_test h)

variable {α : ℝ}

theorem witness_test [Coord.KillingAPI] (cg : IsCd 50 g) (hg : Good g)
    (h : Witness α g) : KillTest (inflation g 0) := by
  obtain ⟨z, r, hr, hs, hw⟩ := h
  have met2 : ∀ x ∈ X, Coord.IsMetricAt 2 (met g) x := fun x hx =>
    ⟨mat.contDiff.comp_contDiffAt x ((cg.contDiffAt hx).of_le (by decide)),
      .of_forall fun _ => isSymm_mat _, det_ne_of_good hg hx⟩
  have pc : IsPreconnected X :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [← Module.finrank_eq_rank]; norm_num) (0 : T)).isPreconnected
  have hw' := hw.larger isOpen_ball ⟨z,mem_ball_self hr⟩ isOpen_X pc met2
    (fun _ hx => (hs _ (ball_subset_closedBall hx)).1)
  intro y cy hk _
  have he : Healthy 1 X g :=
    ⟨fun _ hx => (cg.contDiffAt hx).of_le (by decide), fun _ hx => det_ne_of_good hg hx⟩
  rw [inflation_zero] at hk
  exact (on_witness isOpen_X he hw' (b := 0) (by simp) cy (by rw [zero_smul]; exact hk)).1

theorem damped_test [Damping.HamAPI] (hp : 0 < p) (cg : IsCd 50 g) (lg : Loops p g)
    (hg : Good g) (h : Damping.Damped 2 g) : KillTest (inflation g 0) := by
  have robust : Robust g := by
    refine ⟨_, window_compact.image_of_continuousOn (f := g) (s := window p)
      (fun _ hx => (cg.continuousAt (window_sub hx)).continuousWithinAt),
      ?_, forall_mem_image.mpr (fun x hx => hg x (window_sub hx))⟩
    intro x hx
    obtain ⟨i, hi⟩ := into hp hx
    exact ⟨_, interior_subset hi, by rw [← scroll_apply _ g, lg.scroll_mul]⟩
  have c : (cdGauge 50).mem g := lg.echo.cd_mem hp cg
  obtain ⟨a, C, ha, -, hb⟩ := Damping.hamilton_compact (k := 2)
    ((cdGauge_valid 2).compact_singleton (reduce c (by decide)))
    (by rintro _ rfl; exact ⟨h, _, hp, lg.echo⟩)
  specialize hb g rfl 0
  rw [recenter_zero] at hb
  refine ray_test ⟨c, (cdGauge_valid _).zero_mem, robust, fun _ => 1,
    ⟨fun _ _ => zero_lt_one, fun _ _ => differentiableAt_const _,
     fun _ _ _ => by simp [pd_const]⟩, a, ha, C, ?_⟩
  intro t z hz dz pz oo s hs
  rw [div_one, mul_one]
  exact hb t z hz dz pz oo s ⟨hs.1, hs.2.trans (by norm_num)⟩

theorem of_reference [Tube.API] [Damping.HamAPI] [Coord.KillingAPI]
    (hp : 0 < p) (h : Reference α p g b) : Perfect p g 0 b := by
  have cb : (cdGauge 50).mem b := h.loop_b.echo.cd_mem hp h.cb
  exact perfect hp h.cg .zero (reduce cb (by decide)) h.good h.pos (match_zero h.adapted)
    (h.rigid.elim (witness_test h.cg h.good) (damped_test hp h.cg h.loop_g h.good))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ
