module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence.Stitch
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreCadenceDrift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
Pairwise exponential synchronization in E.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix
sb_fix_matrix

open SmoothBranching
open Set Filter SmoothBranching.Merger SmoothBranching.BaseStation SmoothBranching.PDE
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.Merger.Splice
open scoped SmoothBranching.Assembly.Target
local notation "X" => V 4
local notation "M" => Mat 4 4
open SmoothBranching.World SmoothBranching.Gate SmoothBranching.Gate.Auxiliary ExpansionAux

/-!
# Two inputs, two prototypes

If two approved requests are exponentially synchronized on the I side,
including drift derivatives, the prototypes are synchronized on the E side.

Indeed, at switched points on the active radial band, *increments* of drift
synchronize exponentially — the constant ambiguity at infinity drops out.
The spacetime-dependent switch coefficients in the formula for transferring
the normalized field depend only on the spatial variables. The common
periodic background cancels.
-/

section

private lemma smooth_pair {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter I} {t : I → ℝ} {u v : I → E} {f : E → F} {B : ℝ}
    (ht : Tendsto t l atTop) (hf : ContDiff ℝ ∞ f) (hu : ∀ᶠ i in l, ‖u i‖ ≤ B)
    (h : Decay l t (fun i => u i - v i)) :
    Decay l t (fun i => f (u i) - f (v i)) := by
  have close : Tendsto (fun i => ‖u i - v i‖) l (𝓝 0) :=
    h.norm.tendsto (tendsto_abs_atTop_atTop.comp ht)
  have hl := (hf.of_le (by decide)).locallyLipschitz
  obtain ⟨K, hK⟩ := hl.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:E) (B+1))
  apply h.of_mul K
  filter_upwards [hu, close.eventually (ge_mem_nhds zero_lt_one)] with i hi hc
  rw [← dist_eq_norm, ← dist_eq_norm]
  apply hK.dist_le_mul
  · exact mem_closedBall_zero_iff.mpr (hi.trans (le_add_of_nonneg_right zero_le_one))
  · exact mem_closedBall_zero_iff.mpr
      (by conv_lhs => rw [← sub_sub_cancel (u i) (v i)]
          exact (norm_sub_le ..).trans (add_le_add hi hc))

private def jump (c : ℝ → ℝ) (x : X) := c (τ x) - c (t' x)

private def dataIn (r : ERequest) (x : X) := (sp x, r.i (switch x), jump r.c x)

@[expose] public def move (T : ℝ) (x : X) := tx (-T) 0 + x

public lemma t_move (T) (x) : t' (move T x) = T+t' x := out_valid.shift T x

private lemma space (T) (x) : sp (move T x) = sp x := by
  rw [move, sp_add, sp_tx, zero_add]

private lemma clock_move (T) (x) : clock (move T x) = clock x := by rw [clock, space]; rfl

private lemma τ_eq (x) : τ x = clock x + t' x := switch_time x

private lemma dist_τ (x) : dist (t' x) (τ x) = |clock x| := by
  rw [dist_comm, Real.dist_eq, τ_eq, add_sub_cancel_right]

section

variable {r s : ERequest} {T : ℝ} {l : Filter X}

private lemma constant_offset (h : InSync T r s) (hr : Gentle r.c) (hs : Gentle s.c) :
    ∃ b : ℝ, Decay atTop id (fun t => r.c t - s.c (T+t) - b) :=
  Decay.asymptote (fun t => (hr.smooth.differentiable (by simp) t).hasDerivAt.sub
    ((hs.smooth.differentiable (by simp) _).hasDerivAt.comp_const_add T t)) h.drift

private lemma sync_in (h : InSync T r s) (hr : Gentle r.c) (hs : Gentle s.c)
    (ht : Tendsto t' l atTop) (hi : Tendsto switch l inLane.tail)
    (hc : ∀ᶠ x in l, |clock x| ≤ 2) :
    Decay l t' (fun x => dataIn r x - dataIn s (move T x)) := by
  have hτ : Tendsto (inLane.clock ∘ switch) l atTop := tendsto_comap_iff.mp (tendsto_inf.mp hi).1
  change Tendsto τ l atTop at hτ
  have hd := hc.mono fun x hx => (dist_τ x).le.trans hx
  obtain ⟨b, hb⟩ := constant_offset h hr hs
  have f := (h.field.comp hi).retime_of_dist _ hd
  have j := ((hb.comp hτ).retime_of_dist _ hd).sub (hb.comp ht)
  refine (Decay.zero (E := V 3) |>.prodMk (f.prodMk j)).congr ?_
  filter_upwards with x
  have sw : switch (move T x) = tx T 0 + switch x := by
    rw [move, add_comm, switch_add (sp_tx ..), tx_opp, sub_neg_eq_add, add_comm]
  have ts : τ (move T x) = T+τ x := by rw [τ_eq, τ_eq, clock_move, t_move, add_left_comm]
  simp only [Function.comp_apply, dataIn, Prod.mk_sub_mk, space, sw, jump, ts, t_move,
    sub_self, sub_sub_sub_cancel_right]
  rw [sub_sub_sub_comm (r.c _)]
  rfl

end

variable [BaseStation] [IZone]

private def post (z : V 3 × M × ℝ) :=
  sash (clock (tx 0 z.1)) • transfer (tx 0 z.1, z.2.1, z.2.2, 0)

private def castOver (r : ERequest) (x : X) :=
  sash (clock x) • cross r.i r.c x

private lemma post_data (r) (x) : post (dataIn r x) = castOver r x := by
  have e : jacmat switch (tx 0 (sp x)) = jacmat switch x := by
    simp only [jacmat, pd, fderiv_switch_eq (sp_tx ..)]
  simp only [post, dataIn, castOver, cross, transfer, clock, sp_tx, e, sub_zero, jump]

private lemma cd_post : ContDiff ℝ ∞ post := by
  have v : ContDiff ℝ ∞ (fun z : V 3 × M × ℝ => (tx 0 z.1 : X)) :=
    (txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_fst)
  exact (cd_sash.comp (cd_clock.comp v)).smul (cd_transfer.comp
    (v.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk contDiff_const))))

variable [Target] [ShelfBg] [BiGauge] [ECore] [Plus] [Desk]
variable {r s : ERequest} {T : ℝ}

private lemma sync_on (hr : Approved r) (hs : Approved s) (h : InSync T r s)
    {l : Filter X} (ht : Tendsto t' l atTop) (ha : ∀ᶠ x in l, clock x ∈ Icc (-hem) 2) :
    Decay l t' (fun x => castOver r x - castOver s (move T x)) := by
  have hc := ha.mono fun x hx => abs_le.mpr
    ⟨(neg_le_neg (hem_le.trans (by norm_num))).trans hx.1, hx.2⟩
  have hi : Tendsto switch l inLane.tail := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · change Tendsto τ l atTop
      apply tendsto_atTop_mono' _ _ (tendsto_atTop_add_const_left _ (-(2:ℝ)) ht)
      exact hc.mono fun x hx => (τ_eq x).symm ▸ add_le_add (abs_le.mp hx).1 le_rfl
    · filter_upwards [ha] with x hx
      change rad (sp (switch x)) < _
      rw [sp_switch]
      exact small_rad hx.2
  obtain ⟨C, hC⟩ := hr.bound
  have hu : ∀ᶠ x in l, ‖dataIn r x‖ ≤ max C 1 := by
    filter_upwards [ha, hc, hi.eventually hC] with x hx hcx hi
    refine max_le (le_max_of_le_right ((norm_le_rad _).trans
      ((small_rad hx.2).le.trans (by norm_num)))) (max_le (le_max_of_le_left hi)
        (le_max_of_le_right ((hr.gentle.slow ..).trans ?_)))
    rw [τ_eq, add_sub_cancel_right]
    exact (div_le_div_of_nonneg_right hcx (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  refine (smooth_pair ht cd_post hu (sync_in h hr.gentle hs.gentle ht hi hc)).congr ?_
  filter_upwards with x
  rw [post_data, post_data]

omit [BaseStation] [IZone] [Target] [ShelfBg] [BiGauge] [ECore] [Plus] [Desk] in
public lemma tail_t : Tendsto t' outLane.tail atTop :=
  tendsto_comap.mono_left inf_le_left

variable [BaseOK]

private lemma sync_cast (hr : Approved r) (hs : Approved s) (h : InSync T r s) :
    Decay outLane.tail t' (fun x => castOver r x - castOver s (move T x)) := by
  let A := {x : X | clock x ∈ Icc (-hem) 2}
  rw [show outLane.tail =
      (outLane.tail ⊓ principal A) ⊔ (outLane.tail ⊓ principal Aᶜ) by
    rw [← inf_sup_left, sup_principal, union_compl_self, principal_univ, inf_top_eq]]
  refine (sync_on hr hs h (tail_t.mono_left inf_le_left)
    (mem_inf_of_right (mem_principal_self A))).sup (Decay.zero.congr ?_)
  refine eventually_inf_principal.mpr (.of_forall fun x hx => ?_)
  change 0 = castOver r x - castOver s (move T x)
  rw [castOver, castOver, clock_move, (sash_off hx).self_of_nhds, zero_smul, zero_smul, sub_self]

open SmoothBranching.Merger.ShelfBg

private lemma deep_proto (hr : Approved r) {x} (hx : 0 ≤ t' x) :
    proto r x = symmMat
      ((bg r.n x - sash (clock (Cyl.picker x)) • bg r.n (Cyl.picker x)) +
       castOver r (Cyl.picker x)) := by
  have low : Cyl.picker x 0 ≤ hem/4 :=
    by simpa using (show x 0 ≤ hem/4 from (neg_nonneg.mp hx).trans (by linarith only [hem_pos]))
  rw [proto_eq hr.fresh, trim, taper_one hem_pos low, one_mul, smul_sub, castOver,
    add_sub, add_sub_right_comm]

public lemma sync_proto [Stock] (hr : Approved r) (hs : Approved s) (h : InSync T r s)
    (hn : r.n = s.n) (hp : ∃ k : ℤ, T = k*P) :
    Decay outLane.tail t' (fun x => proto r x - proto s (move T x)) := by
  have eq : t' ∘ Cyl.picker = t' := by funext x; simp [t']
  have hi : Tendsto Cyl.picker outLane.tail outLane.tail :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr
      (show Tendsto (t' ∘ Cyl.picker) _ _ from eq.symm ▸ tail_t), tendsto_principal.mpr
      (.of_forall fun _ => trivial)⟩
  have hb (x) : bg s.n (move T x) = bg s.n x := by
    obtain ⟨k, rfl⟩ := hp
    rw [move, add_comm, period_neg (period_z (Stock.time _) _) x]
  have hc := (sync_cast hr hs h).comp hi
  rw [eq] at hc
  refine hc.of_mul ‖(symmMat : M →L[ℝ] M)‖ ?_
  filter_upwards [tail_t.eventually (eventually_ge_atTop 0),
    tail_t.eventually (eventually_ge_atTop (-T))] with x hx ht
  have low : 0 ≤ t' (move T x) := by rw [t_move]; exact neg_le_iff_add_nonneg'.mp ht
  have pk : Cyl.picker (move T x) = move T (Cyl.picker x) := by
    rw [move, add_comm, Cyl.picker_add_tx, add_comm]; rfl
  rw [deep_proto hr hx, deep_proto hs low, pk, clock_move, hn, hb, hb,
    ← map_sub, add_sub_add_left_eq_sub]
  exact (symmMat : M →L[ℝ] M).le_opNorm _

end

/-!
# Echo through the auxiliary solver

The prototype comparison is above; here we add the scaling
comparison, completing `Duet`.
-/

section

variable [BaseStation] [IZone] [ShelfBg] {r s : ERequest} {T : ℝ}

private def hour : X →L[ℝ] ℝ := -ContinuousLinearMap.proj 0

private lemma scale_formula (hr : Gentle r.c) (x : X) :
    (feed r).dσ x = (2*(-1+deriv r.c (t' x))) • gradRead hour := by
  let f (t : ℝ) := 2 * stamp r.c t
  have h : HasDerivAt f (2*(-1+deriv r.c (t' x))) (t' x) :=
    ((hasDerivAt_id _).neg.add (hr.smooth.differentiable (by simp) _).hasDerivAt).const_mul 2
  change gradRead (fderiv ℝ (f ∘ hour) x) = _
  rw [(show HasDerivAt f _ (hour x) from h).hasFDerivAt.comp x hour.hasFDerivAt |>.fderiv,
    ← map_smul]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  exact mul_comm _ _

private lemma sync_scale (hr : Gentle r.c) (hs : Gentle s.c) (h : InSync T r s) :
    Decay outLane.tail t' (fun x => (feed r).dσ x - (feed s).dσ (move T x)) := by
  refine (h.drift.comp tail_t).of_mul (2*‖gradRead hour‖) (.of_forall fun x => ?_)
  rw [scale_formula hr, scale_formula hs, t_move, ← sub_smul, ← mul_sub,
    add_sub_add_left_eq_sub, norm_smul, norm_mul, mul_right_comm]
  norm_num

variable [BaseOK]

private lemma vanish (hr : Gentle r.c) {φ : X → X} (T : ℝ)
    (ht : ∀ x, t' (φ x) = T+t' x) :
    Decay outLane.tail t' (fun x => (feed r).lam (φ x)) := by
  refine Decay.mk (C := |r.lambda| * Real.exp (-T)) zero_lt_one ?_
  filter_upwards [tail_t.eventually (eventually_ge_atTop (-T)),
    tail_t.eventually (eventually_ge_atTop 0)] with x hx hx'
  have h0 : φ x 0 ≤ 0 := neg_nonneg.mp (show 0 ≤ t' (φ x) from
    (ht x).symm ▸ neg_le_iff_add_nonneg'.mp hx)
  rw [Row.lam, active _ (h0.trans_lt (show 0 < topMargin from
    div_pos hem_pos (by norm_num))), norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg hx', neg_one_mul, mul_assoc, ← Real.exp_add, ← neg_add, ← ht,
    t', neg_neg]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hr.upper h0)) (abs_nonneg _)

variable [Target] [BiGauge] [ECore] [Plus] [Desk] [Stock]

attribute [local instance] worker

public theorem duet : Duet where
  sync {T r s} hr hs hn hp h := by
    change Approved _ at hr hs
    rw [out_decay]
    apply Desk.valid.sync (p := feed r) (q := feed s) _ hr.good hs.good
    · exact (out_decay _).mp (sync_proto hr hs h hn hp)
    · exact (out_decay _).mp (sync_scale hr.gentle hs.gentle h)
    · exact (out_decay _).mp ((vanish hr.gentle (φ := id) 0 (by simp)).sub
        (vanish hs.gentle T (t_move T)))
    · obtain ⟨k, rfl⟩ := hp
      exact ⟨-k, by rw [Int.cast_neg, neg_mul]; rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.duet

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence
