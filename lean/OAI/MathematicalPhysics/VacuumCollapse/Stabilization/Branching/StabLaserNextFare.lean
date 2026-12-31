module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Return
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Cost of returning along rays

On a lane we have an optical frame with very mild growth. Wherever we need
to transport data (before darkness), reverse motion for fixed time simply
translates frame coordinates. We use this to avoid any potentially strong
exponential loss for the trajectory jets.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

section
namespace Ultra
open SmoothBranching SmoothBranching.Ultra

sb_fix_matrix

/-! ## Power bookkeeping -/

variable {R : Hy (ℕ → ℝ)} {q i j k : ℕ}

/-- Price levels that can afford q-th powers at one-level cost. -/
public structure Ladder (q : ℕ) (R : Hy (ℕ → ℝ)) : Prop where
  large : 4 ≤ q
  base (i : ℕ) : Ev (1 ≤ R i)
  step (i : ℕ) : Ev (R i ^ q ≤ R (i+1))

namespace Ladder

variable (h : Ladder q R)
include h

local notation "b" => Budget.base

public theorem one (i : ℕ) : 1 ≲[b] R i :=
  .of_le (.of_forall zero_le_one) (h.base _)

public theorem pow (i : ℕ) (hk : k ≤ q) : R i ^ k ≲[b] R (i+1) := by
  refine .of_le ((h.base i).mono fun hi => pow_nonneg (zero_le_one.trans hi) _) ?_
  filter_upwards [h.base i, h.step i] with a hi hq
  exact (pow_le_pow_right₀ hi hk).trans hq

public theorem mono (hij : i ≤ j) : R i ≲[b] R j := by
  induction j, hij using Nat.le_induction with
  | base => exact .rfl
  | succ j _ ih =>
    exact ih.trans (by simpa only [pow_one] using h.pow j ((by decide : 1 ≤ 4).trans h.large))

public theorem mul (i : ℕ) : R i * R i ≲[b] R (i+1) := by
  simpa only [sq] using h.pow i ((by decide : 2 ≤ 4).trans h.large)

public theorem pow2 (i : ℕ) (hk : k ≤ 4*q) : R i ^ k ≲[b] R (i+2) := by
  have h₁ := ((h.pow i h.large).pow q).trans (h.pow _ le_rfl)
  simp only [← pow_mul] at h₁
  exact .trans (.of_le ((h.base i).mono fun hi => pow_nonneg (zero_le_one.trans hi) _)
    ((h.base i).mono fun hi => pow_le_pow_right₀ hi hk)) h₁

end Ladder

/-- Fourth-order costs in dimension four. -/
public theorem matrix_four {A : Hy (Mat 4 4)} {r : Hy ℝ} (hr : 1 ≲[.base] r)
    (ha : ‖A‖ ≲[.base] r) :
    A.det ≲[.base] r^4 ∧ ((A.det)⁻¹ ≲[.base] r → ‖A⁻¹‖ ≲[.base] r^4) := by
  obtain ⟨C, _, hC⟩ : ‖r⁻¹ • A‖ ≲ 1 := by vgrow [ha]
  have hb : Ev (r⁻¹ • A ∈ Metric.closedBall 0 C) := by simpa using hC
  have hd := (JetAt.of_compact (b := .base) (k := 0) (isCompact_closedBall ..)
    (fun _ _ => contDiff_det.contDiffAt) hb).val
  have hj := (JetAt.of_compact (b := .base) (k := 0) (isCompact_closedBall ..)
    (fun _ _ => contDiff_adjugate.contDiffAt) hb).val
  simp only [Matrix.det_smul, Fintype.card_fin] at hd
  simp only [Matrix.adjugate_smul, Fintype.card_fin, show 4-1 = 3 from rfl] at hj
  refine ⟨by vgrow [hd, hr], fun hi => ?_⟩
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  vgrow [hi, hj, hr]

end Ultra
end

namespace Stab.Laser.Next.Deck
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra _root_.Set

sb_fix_matrix

variable {d : Deck} {q b : ℕ} {x : Hy Sp}

@[expose] public def fareRate (q i : ℕ) : ℝ := Tiny q * (q : ℝ)^i

@[expose] public def fare (d : Deck) (q : ℕ) (x : Sp) (i : ℕ) : ℝ :=
  Real.exp (fareRate q i * d.wait x)

public theorem fare_pos (d : Deck) (q : ℕ) (x : Sp) (i : ℕ) : 0 < d.fare q x i :=
  Real.exp_pos _

namespace Firm

variable (hd : d.Firm q b)
include hd

public theorem rate_pos (i : ℕ) : 0 < fareRate q i :=
  mul_pos (tiny_pos (zero_lt_one.trans hd.one_lt))
    (pow_pos (by exact_mod_cast (zero_lt_one.trans hd.one_lt)) _)

public theorem ladder (hx : Ev (x ∈ d.tube)) : Ladder q (d.fare q x) where
  large := le_trans (by decide) hd.large
  base i := hx.mono fun hx =>
    Real.one_le_exp_iff.mpr (mul_pos (hd.rate_pos _) (hd.wait_pos hx)).le
  step i := .of_forall (by
    intro
    simp only [fare, fareRate, pow_succ, ← Real.exp_nat_mul]
    exact le_of_eq (congrArg Real.exp (by ring)))

public theorem wait_cost (hx : Ev (x ∈ d.tube)) : d.wait x ≲[.base] d.fare q x 0 := by
  have : fareRate q 0 * d.wait x ≲[.base] d.fare q x 0 :=
    .of_le (hx.mono fun hx => (mul_pos (hd.rate_pos _) (hd.wait_pos hx)).le)
      (.of_forall ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  ugrow [this, hd.rate_pos 0]

private theorem basic : hd.bond * Real.exp (Tiny q * d.beam.age x) ≲[.base] d.fare q x 0 := by
  simp only [fare, wait, fareRate, pow_zero, mul_one, mul_add, Real.exp_add]
  ugrow [Real.exp_pos (Tiny q * d.anchor)]

variable (hx : Ev (x ∈ d.tube))
include hx

public theorem cost_ρ : JetAt .base q (d.fare q x 0) d.beam.ρ x :=
  .of_bound hd.basic (hx.mono fun hx => ⟨(hd.paved hx).cd_ρ, (hd.paved hx).j_ρ⟩)

public theorem cost_φ : JetAt .base q (d.fare q x 0) d.beam.φ x :=
  .of_bound hd.basic (hx.mono fun hx => ⟨(hd.paved hx).cd_φ, (hd.paved hx).j_φ⟩)

public theorem cost_age : JetAt .base q (d.fare q x 0) d.beam.age x :=
  .of_bound hd.basic (hx.mono fun hx => ⟨(hd.paved hx).cd_age, (hd.paved hx).j_age⟩)

public theorem cost_label : JetAt .base q (d.fare q x 0) hd.label x :=
  .of_bound hd.basic (hx.mono fun hx => ⟨(hd.paved hx).cd_L, (hd.paved hx).j_L⟩)

public theorem cost_frame : JetAt .base q (d.fare q x 0)
    (fun y => Beam.frame hd.label y - Beam.frame hd.label x) x := by
  have h₀ : JetAt .base q (d.fare q x 0) (fun y : Sp => y 0 - x 0) x :=
    (JetAt.id_minus_base.apply 0).mono ((hd.ladder hx).one _)
  apply ((h₀.prodMk (hd.cost_label hx).minus_base).map
    (txCLE 3).toContinuousLinearMap).congr
  exact .of_forall (Eventually.of_forall fun y => ((txCLE 3).map_sub
    (y 0, hd.label y) (x 0, hd.label x)).symm)

public theorem cost_time_inv : (d.speed x)⁻¹ ≲[.base] d.fare q x 0 :=
  .trans (.of_abs_le (hx.mono fun hx =>
    (abs_inv _).trans_le ((hd.paved hx).time.trans (le_abs_self _)))) hd.basic

public theorem cost_det_inv : ((jacmat (Beam.frame hd.label) x).det)⁻¹ ≲[.base] d.fare q x 0 :=
  .trans (.of_abs_le (hx.mono fun hx =>
    (abs_inv _).trans_le ((hd.paved hx).det.trans (le_abs_self _)))) hd.basic

private theorem cost_jac :
    ‖jacmat (Beam.frame hd.label) x‖ ≲[.base] d.fare q x 0 := by
  have h := ((hd.cost_frame hx).of_le (j := 0+1) (ev_const.mpr hd.one_lt.le)).fderiv_of_sub_const
  have hb := (h.map (matCL 4 4).symm.toContinuousLinearMap).val
  simp only [ContinuousLinearEquiv.coe_coe, ← matCL_jacmat,
    ContinuousLinearEquiv.symm_apply_apply] at hb
  exact hb

public theorem cost_det : (jacmat (Beam.frame hd.label) x).det ≲[.base] d.fare q x 1 :=
  (matrix_four ((hd.ladder hx).one _) (hd.cost_jac hx)).1.trans
    ((hd.ladder hx).pow 0 (hd.ladder hx).large)

public theorem undo_frame :
    ∃ M : Hy (Sp →L[ℝ] Sp), Ev (M ∘L fderiv ℝ (Beam.frame hd.label) x = .id ℝ Sp) ∧
      ‖M‖ ≲[.base] d.fare q x 1 := by
  refine ⟨matCL _ _ (jacmat (Beam.frame hd.label) x)⁻¹, ?_, ?_⟩
  · filter_upwards [hx] with i hx
    rw [← matCL_jacmat]
    exact ContinuousLinearMap.ext fun y => inv_mv (hd.paved hx).det_ne y
  have p := hd.ladder hx
  have hi := ((matrix_four (p.one _) (hd.cost_jac hx)).2
    (hd.cost_det_inv hx)).trans (p.pow 0 p.large)
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall ((matCL 4 4).toContinuousLinearMap.le_opNorm _)))
    ((Budget.Bound.const _).mul_left hi)

variable {k : ℕ}

public theorem cost_ray (hk : k < q) : JetAt .base k (d.fare q x 0) d.ray x := by
  have hg : JetAt .base k (d.fare q x 0) (grad d.beam.φ) x :=
    JetAt.pi fun i => ((hd.cost_φ hx).of_le (ev_const.mpr hk)).pd i
  have ha : JetAt .base k 1 d.baseA x :=
    hd.folds_active.bound ((jump_periodic hd.base_per).comp Reduced.psym)
      (fun x hx => Reduced.psym_cd (hd.cd_base hk x) (hd.good hx)) x hx.left
  exact (ha.bilinear mulVecB hg (.const k)).mono (.of_ev_eq (.of_forall (one_mul _)))

public theorem cost_speed : d.speed x ≲[.base] d.fare q x 0 := by
  unfold speed
  vgrow [((hd.cost_ray hx hd.one_lt).apply 0).val]

public theorem cost_load (hk : k < q) : JetAt .base k (d.fare q x 2) d.load x := by
  have p := hd.ladder hx
  have hv := (((hd.cost_ray hx hk).apply 0).inv_real_large
    (hd.cost_time_inv hx) (hx.mono hd.speed_ne) (p.one _)).mono
    (p.pow2 0 (by omega))
  have ht : JetAt .base k 1 d.throttle x :=
    hd.folds_active.bound (hd.echo.comp (fun t => Real.smoothTransition (t+1)))
      (fun x _ => Real.smoothTransition.contDiff.contDiffAt.comp x
        ((hd.cd_height.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).add contDiffAt_const))
        x hx.left
  unfold load speed
  simpa only [div_eq_mul_inv, one_mul] using! ht.mul hv (.const k)

end Firm

public theorem fare_mono {x y : Sp} (h : d.beam.age x ≤ d.beam.age y) (q i : ℕ) :
    d.fare q x i ≤ d.fare q y i :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add_left h _)
    (by unfold fareRate Tiny; positivity))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {B : Sp → E →L[ℝ] E} {k : ℕ} {t : Hy ℝ}

namespace Fair

variable (h : d.Fair B k)
include h

public theorem cheaper (hx : Ev (x ∈ d.lane)) (ht : Ev (0 ≤ t)) (q i : ℕ) :
    d.fare q (d.past B x t).1 i ≲[.base] d.fare q x i := by
  apply Budget.Bound.of_le (.of_forall (fare_pos ..).le)
  filter_upwards [hx, ht] with a hx ht
  exact fare_mono (h.younger (d.lane_tube hx) ht) _ _

public theorem within (hx : Ev (x ∈ d.lane)) (ht : Ev (0 ≤ t)) :
    Ev ((d.past B x t).1 ∈ d.tube) := by
  filter_upwards [hx, ht] with i hx ht using d.lane_tube (h.lane hx ht)

public theorem cost_past (hd : d.Firm q b) (hk : k < q)
    (hx : Ev (x ∈ d.lane)) (ht : Ev (0 ≤ t)) (he : Ev (0 < d.h (d.past B x t).1)) :
    JetAt .base k (d.fare q x 3)
      (fun y => (d.past B y t).1 - (d.past B x t).1) x := by
  have hx' := hx.mono fun hx => d.lane_tube hx
  have p := hd.ladder hx'
  have hy := h.within hx ht
  obtain ⟨M, hM, hM'⟩ := hd.undo_frame hy
  have pf : d.fare q x 0 ≲[.base] d.fare q x 1 := p.mono zero_le_one
  refine (JetAt.inverse_large (p.one 1) (hM'.trans (h.cheaper hx ht q 1)) hM
    (((hd.cost_frame hy).of_le (ev_const.mpr hk.le)).mono
      ((h.cheaper hx ht q 0).trans pf))
    (f := fun y => (d.past B y t).1) ?_ ?_).mono (p.pow2 _ (by omega))
  · filter_upwards [hx', ht] with i hx ht
    exact ((h.cd_past hx ht).comp x (contDiffAt_id.prodMk contDiffAt_const)).fst
  · apply (((hd.cost_frame hx').of_le (ev_const.mpr hk.le)).mono pf).congr
    filter_upwards [hx, ht, he] with i hx ht he
    have hc := (hd.cd_height.continuous.continuousAt.comp
      ((h.cd_past (d.lane_tube hx) ht).fst.comp x
        (contDiffAt_id.prodMk contDiffAt_const)).continuousAt)
    filter_upwards [hd.lane_open.mem_nhds hx, hc.eventually (lt_mem_nhds he)] with y hy hey
    unfold Beam.frame
    rw [h.time hy ht hey.le, h.time hx ht he.le, h.label hd hy ht, h.label hd hx ht]
    change txCLE 3 (_, _) - txCLE 3 (_, _) = txCLE 3 (_, _) - txCLE 3 (_, _)
    rw [← map_sub, ← map_sub, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_sub_sub_cancel_right]

private theorem kernel {x : Sp} (hx : x ∈ d.lane) (T : ℝ) :
    JetAt.Kernel k x T (fun y s => (d.past B y s).2)
      (fun y s => (d.wind B (d.past B y s).1).2) where
  cd_K _ hs := (h.cd_past (d.lane_tube hx) hs.1).snd
  cd_A s hs := ((h.wind_cd (d.lane_tube (h.lane hx hs.1))).comp (g := d.wind B) (x, s)
    (h.cd_past (d.lane_tube hx) hs.1).fst).snd
  initial := Eventually.of_forall fun y => by simp only [past_zero]
  ode := by
    obtain ⟨_, _, hd, _⟩ := h.firm
    filter_upwards [hd.lane_open.mem_nhds hx] with y hy
    exact fun _ hs => (moves (h.lives (d.lane_tube hy) hs.1)).2

public theorem wait_gt {x : Sp} (hx : x ∈ d.lane) {t : ℝ}
    (he : 0 < d.h (d.past B x t).1) : t < d.wait x :=
  lt_of_not_ge fun hn => he.not_ge (h.dark hx hn).le

end Fair

/-! ## Thermal estimates via adjoint kernel tests -/

public structure Chilly (d : Deck) (q k : ℕ) (B : Sp → E →L[ℝ] E) (α : ℝ) : Prop
    extends d.Fair B k where
  room : k < q
  decay {x : Hy Sp} {t : Hy ℝ}
    (hx : Ev (x ∈ d.lane)) (ht : Ev (0 ≤ t)) (he : Ev (0 < d.h (d.past B x t).1)) :
    JetAt .base k (Real.exp (-α*t) * d.fare q x 7) (fun y => (d.past B y t).2) x

variable {α : ℝ}

public theorem Fair.chilly (h : d.Fair B k) (hd : d.Firm q b) (hk : k < q)
    (hB : ∀ x : Hy Sp, Ev (x ∈ d.tube) → JetAt .base k (d.fare q x 0) B x)
    (test : ∀ x : Hy Sp, Ev (x ∈ d.lane) → ∀ t : Hy ℝ, Ev (0 ≤ t) →
      Ev (0 < d.h (d.past B x t).1) → ∃ Q : Hy (ℝ → E →L[ℝ] E),
      Ev (JetAt.KernelTest t (fun s => (d.wind B (d.past B x s).1).2) Q) ∧
      ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → ‖Q s‖ ≲[.base] Real.exp (-α * (t-s)) * d.fare q x 5) :
    d.Chilly q k B α where
  toFair := h
  room := hk
  decay {x t} hx ht he := by
    have hx' := hx.mono fun hx => d.lane_tube hx
    have p := hd.ladder hx'
    have hbright (s : Hy ℝ) (hs : Ev (s ∈ Icc 0 t)) :
        Ev (0 < d.h (d.past B x s).1) := by
      filter_upwards [hx, he, hs] with i hx he hs using h.bright hx he hs
    have ht' : t ≲[.base] d.fare q x 5 := by
      refine .trans (.of_le ht ?_) ((hd.wait_cost hx').trans (p.mono (by decide)))
      filter_upwards [hx, he] with i hx he using (h.wait_gt hx he).le
    refine (JetAt.kernel_decay (hx.mono fun hx => h.kernel hx t) ht
      (fun s hs => test x hx s hs.left (hbright s hs))
      ?_ ht' (p.one _)).mono (.mul .rfl (p.pow2 5 (by omega)))
    intro s hs
    have hy := h.within hx hs.left
    have hw : JetAt .base k (d.fare q x 3) (fun y => (d.wind B y).2) (d.past B x s).1 :=
      (((hd.cost_load hy hk).mono (h.cheaper hx hs.left q _)).neg.smul
        ((hB _ hy).mono ((h.cheaper hx hs.left q _).trans (p.mono (i := 0) (j := 2) (by decide))))
        (.const k)).mono (p.mul 2)
    exact (((h.cost_past hd hk hx hs.left (hbright s hs)).comp_large_centered hw
      (p.one _)).mono ((Budget.Bound.mul (p.mono (i := 3) (j := 4) (by decide))
        (p.pow _ hk.le)).trans (p.mul 4))).minus_base

public theorem Firm.chilly_zero (hd : d.Firm q b) (hk : k < q) (hp : 0 < k) :
    d.Chilly q k (fun _ => (0 : E →L[ℝ] E)) 0 := by
  refine Fair.chilly
    ⟨⟨_, _, hd, hk⟩, hp, fun _ => rfl, fun _ _ => contDiffAt_const⟩
    hd hk (fun _ _ => JetAt.zero) ?_
  intro x hx t _ _
  have p := hd.ladder (hx.mono fun hx => d.lane_tube hx)
  refine ⟨fun _ => 1, .of_forall ?_, fun s _ => ?_⟩
  · intro i
    exact ⟨rfl, fun s _ => by
      simp only [wind, smul_zero, zero_mul, neg_zero]
      exact hasDerivWithinAt_const ..⟩
  · simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using
      (Budget.Bound.const ‖(1 : E →L[ℝ] E)‖).trans (p.one 5)

/-- In a short lane one does not need tests. -/
public theorem Fair.chilly_short (h : d.Fair B k) (hd : d.Firm q b) (hk : k < q)
    (short : d.rate ≤ 0) : d.Chilly q k B 1 where
  toFair := h
  room := hk
  decay {x t} hx ht he := by
    have v := hd.west_valid short
    obtain ⟨c, hc⟩ := (hd.folds_active.image v.per_age
      (fun y hy => (v.cd_age y hy).continuousAt.continuousWithinAt)).bddAbove
    let T := c + d.anchor
    have hj : JB (d.hold c ×ˢ Icc 0 T) k 1 (fun z => (d.past B z.1 z.2).2) :=
      ((hd.hold_folds c).prod isCompact_Icc).bound
        (fun z => by simp only [Prod.fst_add, Prod.snd_add, add_zero, h.jump_past])
        (fun z hz => (h.cd_past hz.1.1 hz.2.1).snd)
    have hx' := hx.mono fun hx => d.lane_tube hx
    have hh : Ev (x ∈ d.hold c) := hx'.mono fun hx => ⟨hx, hc (mem_image_of_mem _ hx.1)⟩
    have hT : Ev (t ≤ T) := by
      filter_upwards [hx, hh, he] with i hx hh he
      exact (h.wait_gt hx he).le.trans (add_le_add_left hh.2 _)
    have hw : Ev (Real.exp (-T) ≤ Real.exp (-1*t)) :=
      hT.mono fun hi => Real.exp_le_exp.mpr (by rw [neg_one_mul]; exact neg_le_neg hi)
    exact (hj (x, t) (hh.and (ht.and hT))).partial_left.mono
      (by ugrow [Real.exp_pos (-T), hw, (hd.ladder hx').one 7])

/-! ## Source-weighted estimate on pass -/

private theorem parcel_dark (h : d.Fair B k) {j} (hj : j ≤ k) {f : Pad → E}
    (hf : d.RaySource j f) {z : Pad} (hx : z.1 ∈ d.lane)
    {s : ℝ} (hs : 0 ≤ s) (hu : d.h (d.past B z.1 s).1 ≤ 0) :
    jnorm j (Function.uncurry (d.parcel B f)) (z, s) = 0 := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  apply tendsto_nhds_unique
    (((h.parcel_joint hj hf hx hs).continuousAt_jnorm.tendsto).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto _ (𝓝[>] s) _)))
  apply tendsto_const_nhds.congr'
  filter_upwards [h.later_dark hx hs hu, self_mem_nhdsWithin] with s' hu hs'
  have hs'' := hs.trans (le_of_lt hs')
  have he : Function.uncurry (d.parcel B f) =ᶠ[𝓝 (z, s')] fun _ => 0 := by
    have hc := ((h.cd_past (d.lane_tube hx) hs'').fst.comp (z, s')
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).continuousAt
    filter_upwards [hc (hd.open_row.mem_nhds ⟨(h.lane hx hs'').1, hu⟩)] with p hp
    have hz : ((d.past B p.1.1 p.2).1, p.1.2) ∈ padded d.row := hp
    rw [Function.uncurry_apply_pair, parcel, hf.dark hz, Pi.zero_apply, smul_zero, map_zero]
  exact (jnorm_congr he |>.trans (by rw [jnorm_const, norm_zero])).symm

omit [CompleteSpace E] in
private theorem pad_param {j : ℕ} {a : Hy ℝ} {u : Hy (Sp → E)} {z : Hy Pad}
    (h : JetAt .base j a u z.1) : JetAt .base j a (fun y => u y.1) z :=
  h.comp_centered (f := Prod.fst) JetAt.id_minus_base.fst (.const j)

namespace Chilly

variable (h : d.Chilly q k B α) (hd : d.Firm q b)
    {j : ℕ} (hj : j ≤ k) {a : Hy ℝ} {f : Hy (Pad → E)} {z : Hy Pad}
    (hf : Ev (d.RaySource j f)) (hx : Ev (z.1 ∈ d.lane))
    (hb : ∀ s : Hy ℝ, Ev (0 ≤ s) → Ev (0 < d.h (d.past B z.1 s).1) →
      JetAt .base j (Real.exp (α*s) * a) f ((d.past B z.1 s).1, z.2))
include h hd hj hf hx hb

private theorem cost_parcel (ht : Ev (0 ≤ t)) :
    JetAt .base j (a * d.fare q z.1 9) (fun y => d.parcel B f y t) z := by
  have hs : Ev (0 < d.h (d.past B z.1 t).1 ∨ d.h (d.past B z.1 t).1 ≤ 0) :=
    .of_forall (lt_or_ge _ _)
  rcases ev_or.mp hs with he | hn
  · have hx' := hx.mono fun hx => d.lane_tube hx
    have p := hd.ladder hx'
    have hk := hj.trans_lt h.room
    have ld := (hd.cost_load (h.within hx ht) hk).mono (h.cheaper hx ht q 2)
    have pack := (pad_param (z := ((d.past B z.1 t).1, z.2)) ld).smul (hb t ht he) (.const j)
    have jp := pad_param (z := z)
      ((h.cost_past hd h.room hx ht he).of_le (ev_const.mpr hj))
    have jK := pad_param (z := z) ((h.decay hx ht he).of_le (ev_const.mpr hj))
    refine (jK.clm_apply (JetAt.comp_large_centered
      (f := fun y => ((d.past B y.1 t).1, y.2))
      (jp.prodMk (JetAt.id_minus_base.snd.mono (p.one _))) pack (p.one _)) (.const j)).mono ?_
    have ec : Ev (Real.exp (-α*t) * Real.exp (α*t) = 1) :=
      .of_forall (by intro; rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero])
    ugrow [ec, p.pow 3 hk.le, p.mono (i := 2) (j := 4) (by decide),
      p.mul 4, p.mono (i := 5) (j := 7) (by decide), p.mul 7,
      p.mono (i := 8) (j := 9) (by decide)]
  · refine JetAt.partial_left (f := Function.uncurry (d.parcel B f)) (y := t)
      (JetAt.of_bound .zero ?_)
    filter_upwards [hf, hx, ht, hn] with i hf hx ht hn
    exact ⟨h.parcel_joint hj hf hx ht, (parcel_dark h.toFair hj hf hx ht hn).le⟩

open MeasureTheory in
/-- Raw solver cost at any point of the lane. -/
public theorem cost_pass (hp : 0 < j) :
    JetAt .base j (a * d.fare q z.1 10) (d.pass B f) z := by
  let T : Hy ℝ := d.wait z.1 + 1
  have hx' := hx.mono fun hx => d.lane_tube hx
  have p := hd.ladder hx'
  have hT := hx.mono fun hx => (add_nonneg (h.wait_pos hx).le zero_le_one : 0 ≤ T)
  have ji := JetAt.setIntegral_compact' (μ := volume) (K := Icc 0 T)
    (Ev.of_forall (by intro; exact isCompact_Icc))
    (fun t ht => by
      filter_upwards [hf, hx, ht] with i hf hx ht
      exact h.parcel_joint hj hf hx ht.1)
    (fun _ ht => cost_parcel h hd hj hf hx hb ht.left)
  have hc : volume.real (Icc 0 T) ≲[.base] d.fare q z.1 9 := by
    simp only [Real.volume_real_Icc, sub_zero]
    exact ((hd.wait_cost hx').add (p.one 0)).max .zero |>.trans (p.mono (by decide))
  apply (ji.mono (by simp only [mul_assoc]; exact .mul .rfl ((Budget.Bound.mul .rfl hc).trans
    (p.mul _)))).congr
  filter_upwards [hf, hx, hT] with i hf hx hT
  have cw : ContinuousAt d.wait z.1 :=
    (hd.paved (d.lane_tube hx)).cd_age.continuousAt.add continuousAt_const
  filter_upwards [continuousAt_fst (hd.lane_open.mem_nhds hx),
    continuousAt_fst (cw (ge_mem_nhds (show d.wait z.1 < T from lt_add_one _)))]
    with y hy hy'
  exact (h.pass_eq (hf.low hp) hy (show d.wait y.1 ≤ T from hy')).trans
    ((intervalIntegral.integral_of_le hT).trans integral_Icc_eq_integral_Ioc.symm)

end Chilly
end Stab.Laser.Next.Deck

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
