module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet.StationDiagonal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs

/-!
# The growth tests at sink and bridge, and the short seam diagram

Ih (sink Jacobi pairing with a contracting sheet direction; bridge
strictly faster growth). See `grey_sink` and `grey_bridge`. For the
chain classification (`Route.trip`), we take a topological order
of the bridge DAG, placing the poles first. Past approach to the
sheet gives a label whose orbit converges to a pole by north-south.
Together with the Frame spectrum this gives all the portrait and
classification tests needed for the emission analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet

set_option autoImplicit false
noncomputable section

open Filter Set Geometry Bichar
open Slope hiding Lives
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

namespace Sink
open Geometry.Sheet

variable {i g : Met} {D : Set (V 3)} {P ξ : ℝ} {h : Sheet} {q : ℝ → V 3}

/-! ### Upper estimate -/

lemma reverse (hq : h.Orbit i q) {f k : Sheet.Score} {r : ℝ}
    (hd : Decay (-1) (weight (-1) r * f)) (he : ∀ s t, f t (q t) s = k s (q s) t) :
    DecayAt 1 (k * exponential r) q := by
  intro ε hε
  obtain ⟨T, hT⟩ := hd ε hε
  refine ⟨T, fun s t ht => ?_⟩
  rw [one_mul] at ht
  have hf := hT t (q t) s (hq.rad _) (by rwa [neg_one_mul, neg_sub])
  simp only [Pi.mul_apply, weight, neg_one_mul, neg_sub, he] at hf
  simp only [Pi.mul_apply, exponential]
  rwa [mul_comm]

lemma shrink {f : Sheet.Score} {r s : ℝ}
    (hd : DecayAt 1 (f * exponential s) q) (hs : r ≤ s) :
    DecayAt 1 (f * exponential r) q := by
  intro ε hε
  obtain ⟨T, hT⟩ := hd ε hε
  refine ⟨max 0 T, fun x y ht => ?_⟩
  obtain ⟨ht, h⟩ := max_le_iff.mp ht
  rw [one_mul] at ht
  simp only [Pi.mul_apply, exponential]
  rcases le_total 0 (f x (q x) y) with hx|hx
  · refine le_trans ?_ (hT x y h)
    simp only [Pi.mul_apply, exponential]; gcongr
  exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le).trans hε.le

lemma balance {f k : Sheet.Score} {r s : ℝ} :
    f * k * exponential (r+s) = (f * exponential r) * (k * exponential s) := by
  funext _ _ _
  simp only [Pi.mul_apply, exponential, add_mul, Real.exp_add]
  exact mul_mul_mul_comm ..

lemma phase_bound [RayAPI] [QuotientAPI]
    (hv : h.Valid i) (hp : h.Periodic i P)
    (hg : h.Gentle i (-1) ξ) (hq : h.Orbit i q) (hx : ξ ≤ 0.01) :
    DecayAt 1 (h.phaseNorm i * exponential (-(1/2))) q := by
  have hm : DecayAt 1 (h.m i * exponential (-1.1*ξ)) q :=
    reverse hq hg.m_lo (fun s t => by simp only [Pi.inv_apply, hv.raw.m_inv, hq.step])
  apply decayAt_phase hv hp (by simp) hq (tame_exponential _)
  · exact shrink hm (by linarith only [hx])
  · have ha : DecayAt 1 (h.a i * exponential (-0.001*ξ)) q :=
      reverse hq hg.slow_b (fun s t => by rw [a, hq.step])
    apply shrink (s := -1.1*ξ + -0.001*ξ) _ (by linarith only [hx])
    rw [balance]
    exact hm.mul ha (fun s t => mul_nonneg (h.a_nonneg ..) (Real.exp_pos _).le)
  · exact shrink (reverse hq hg.slow_a (fun s t => by rw [a, hq.step])) (by linarith only [hx])

lemma toward {f : Sheet.Score} (hd : DecayAt 1 f q) (hn : ∀ t, 0 ≤ f 0 (q 0) t) (hp : 0 < P) :
    Tendsto (fun n : ℕ => f 0 (q 0) (n • P)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => n • P) atTop atTop := by
    simp_rw [nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hp
  refine tendsto_order.2 ⟨fun _ hx => Eventually.of_forall (fun _ => hx.trans_le (hn _)), fun _ hx => ?_⟩
  obtain ⟨_, he, he'⟩ := exists_between hx
  obtain ⟨T, hT⟩ := hd _ he
  filter_upwards [ht.eventually (eventually_ge_atTop T)] with n hn
  exact lt_of_le_of_lt (hT 0 (n • P) (by simpa using hn)) he'

public lemma period_phase (hp : h.Periodic i P) : Function.Periodic h.phase P :=
  fun s => congrArg (fun h => Sheet.phase h s) hp.sheet

variable (hv : h.Valid i) (hp : h.Periodic i P)
    (hq : h.Orbit i q) (hf : Function.Periodic q P)

section
include hp

lemma shiftD (t : ℝ) (e : Phase) :
    phaseD (pRay i) P e (t+P) = phaseD (pRay i) 0 e t := by
  have eq x : pRay i P x (t+P) = pRay i 0 x t := by
    have hf := pRay_shift P i 0 x t
    rw [zero_add, hp.metric] at hf
    exact hf.symm
  simp only [phaseD, eq]

variable [RayAPI]
include hv hq hf

lemma shoot_pow (n : ℕ) (hn : 1 ≤ n) :
    h.phaseJac i 0 (q 0) (n • P) = shootD i (h.phase 0 (q 0)) P ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, one_smul]; rfl
  | succ n _ ih =>
    rw [succ_nsmul, hv.raw.phaseJac_comp _ _ P, hq.step, hf.eq, pow_succ, ← ih]
    rw [phaseJac, (period_phase hp).eq, shiftD hp]
    rfl

lemma upper [QuotientAPI] (hg : h.Gentle i (-1) ξ) (hx : ξ ≤ 0.01) :
    ¬ Grows (shootD i (h.phase 0 (q 0)) P) (loom (h.phase 0 (q 0))) (Real.exp (P/2)) := by
  let A := shootD i (h.phase 0 (q 0)) P
  have ht : Tendsto (fun n : ℕ => ‖A ^ n‖ / Real.exp (P/2) ^ n) atTop (𝓝 0) := by
    apply (toward (phase_bound hv hp hg hq hx) (fun _ =>
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hp.pos).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Pi.mul_apply, phaseNorm, shoot_pow hv hp hq hf n hn, exponential]
    rw [nsmul_eq_mul, show -(1/2)*(n*P-0) = -(n*(P/2)) by ring, Real.exp_neg, Real.exp_nat_mul, ← div_eq_mul_inv]
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  intro hg
  obtain ⟨x, _, n, hn⟩ := hg C
  exact hn.not_ge (((A^n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp (hC (mem_range_self n))) (norm_nonneg _)))

end

/-! ### The growing pairing -/

lemma dot_unit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {f : X → Phase} {f' : X →L[ℝ] Phase} (hd : HasFDerivAt f f' x)
    (hu : ∀ᶠ y in 𝓝 x, rad (f y).2 = 1) (v : X) :
    (f x).2 ⬝ᵥ (f' v).2 = 0 := by
  have hn : (f x).2 ≠ 0 := rad_pos_iff.mp (by rw [hu.self_of_nhds]; exact zero_lt_one)
  have he := ((contDiffAt_rad hn).differentiableAt one_ne_zero).hasFDerivAt.comp x hd.snd
  have h : fderiv ℝ rad (f x).2 (f' v).2 = 0 :=
    DFunLike.congr_fun ((he.congr_of_eventuallyEq (EventuallyEq.symm hu)).unique
      (hasFDerivAt_const ..)) v
  rwa [fderiv_rad hn, dir_eq hu.self_of_nhds] at h

include hv
variable {x : V 3}

lemma phase_diff (s : ℝ) (hx : rad x = 1) :
    DifferentiableAt ℝ (h.phase s) x :=
  ((hv.reg.phase s hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)

lemma move (s : ℝ) (hx : rad x = 1) :
    ∃ v, fderiv ℝ (h.phase s) x v ∈ loom (h.phase s x) ∧
      (fderiv ℝ (h.phase s) x v).1 ≠ 0 := by
  let J := fderiv ℝ (h.phase s) x
  let L : V 3 →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v => (x ⬝ᵥ v, taut (h.phase s x) (J v))
      map_add' := fun _ _ => by simp [taut, dotProduct_add]
      map_smul' := fun _ _ => by simp [taut, dotProduct_smul] }
  have hL : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [V])
  obtain ⟨v, hv', hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  change L v = 0 at hv'
  have hd := (phase_diff hv s hx).hasFDerivAt
  have hz : x ⬝ᵥ v = 0 := congrArg Prod.fst hv'
  refine ⟨v, mem_loom.mpr ⟨congrArg Prod.snd hv', dot_unit hd (Eventually.of_forall (hv.unit s)) _⟩, fun hh => hn ?_⟩
  have he := (((contDiffAt_angle (hv.phase_ne s x)).differentiableAt one_ne_zero).hasFDerivAt.comp x hd.fst)
  have hf : fderiv ℝ angle x v = fderiv ℝ angle (h.phase s x).1 (J v).1 :=
    DFunLike.congr_fun ((he.congr_of_eventuallyEq (Eventually.of_forall (fun y => (hv.angle_phase s y).symm))).fderiv) v
  rw [fderiv_angle (rad_pos_iff.mp (hx ▸ zero_lt_one)), hx, angle_eq hx, hz] at hf
  simpa [J, hh] using hf

variable [RayAPI]

lemma tangent (s t : ℝ) (hx : rad x = 1) (v : V 3) :
    h.phaseJac i s x t (fderiv ℝ (h.phase s) x v) =
      fderiv ℝ (h.phase t) (h.step i s x t) (h.jac i s x t v) := by
  have hd : DifferentiableAt ℝ (fun x => h.step i s x t) x :=
    ((hv.raw.cd_step s hx t).comp x
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt one_ne_zero
  exact Bichar.square (phase_diff hv s hx).hasFDerivAt
    (phaseD_deriv (hv.lives s x t).p_cd1) hd.hasFDerivAt (phase_diff hv t (h.rad_step ..)).hasFDerivAt
    (Eventually.of_forall fun _ => hv.invariant ..) v

include hp hf
lemma fading (ha : h.Attractor i 1 q) (v : V 3) :
    Tendsto (fun n : ℕ => (shootD i (h.phase 0 (q 0)) P ^ n) (fderiv ℝ (h.phase 0) (q 0) v))
      atTop (𝓝 0) := by
  have hd := toward ha.decays (fun _ => norm_nonneg _) hp.pos
  have ht : Tendsto (fun n : ℕ => h.jac i 0 (q 0) (n • P) v) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (h.jac i 0 (q 0) (n • P)).le_opNorm _) (by
      simpa only [Sheet.b, zero_mul] using hd.mul_const ‖v‖)
  have ht' := ((fderiv ℝ (h.phase 0) (q 0)).continuous.tendsto 0).comp ht
  rw [map_zero] at ht'
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Function.comp_apply]
  rw [← shoot_pow hv hp ha.orbit hf n hn, tangent hv _ _ (ha.orbit.rad _), ha.orbit.step,
    (hf.nsmul n).eq, ((period_phase hp).nsmul n).eq]

lemma lower (ha : h.Attractor i 1 q) (hl : Loop D i P (h.phase 0 (q 0))) :
    Grows (shootD i (h.phase 0 (q 0)) P) (loom (h.phase 0 (q 0))) (mult i 0 (h.phase 0 (q 0)) P) := by
  obtain ⟨v, hx, hn⟩ := move hv 0 (ha.orbit.rad _)
  let x := fderiv ℝ (h.phase 0) (q 0) v
  have hy : ((0, x.1) : Phase) ∈ loom (h.phase 0 (q 0)) :=
    mem_loom.mpr ⟨dotProduct_zero _, (mem_loom.mp hx).1⟩
  refine Growth.dual hl.through.lives.mult_pos dtautB (fun _ => hl.loom_map)
    (fun _ h _ => hl.dtaut_map h) hx hy ?_ (fading hv hp hf ha v)
  change x.2 ⬝ᵥ 0 - x.1 ⬝ᵥ x.1 ≠ 0
  rw [dotProduct_zero, zero_sub, Ne, neg_eq_zero, dotProduct_self_eq_zero]
  exact hn

end Sink

variable {i g : Met} {D : Set (V 3)} {P κ : ℝ}

open Geometry.Sheet in
public lemma Day.grey_sink [RayAPI] [QuotientAPI] [Concord] [Slope.API] [ContactAPI]
    (d : Day D P i g)
    {a : ℕ} {h : Sheet} {src sink : ℝ → V 3} {b : V 2} {k ξ : ℝ}
    (hp : h.Pole i P a src sink κ b k)
    (hf : Function.Periodic sink P) (hg : h.Gentle i (-1) ξ) (hx : ξ ≤ 0.01)
    (hl : Loop D i P (h.phase 0 (sink 0))) :
    Grey P g κ (toSlope g 0 (h.phase 0 (sink 0))) := by
  have hk := hp.numbers.k_lo
  have hm : mult i 0 (h.phase 0 (sink 0)) P = Real.exp (P*k) := by rw [mul_comm]; exact hp.m_sink
  have hs := hp.ns.sinkPole
  right
  refine ⟨k, lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hk, d.theta_loop hl hm,
    (d.growth_iff hl (Real.exp_pos _).le).mpr ?_,
    Real.exp (P/2), ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (half_lt_self hp.periodic.pos)⟩, fun h => ?_⟩
  · rw [← hm]
    exact Sink.lower hp.valid hp.periodic hf hs hl
  exact Sink.upper hp.valid hp.periodic hs.orbit hf hg hx ((d.growth_iff hl (Real.exp_pos _).le).mp h)

/-! ### The unstable bridge block -/

namespace Bridge

open Hb hiding Phase

variable {c : Cut} {e : Phase}

lemma chart_loom (hc : c.Valid e) (hu : rad e.2 = 1) {v} (hv : v ∈ loom e)
    (hz : fderiv ℝ c.chart e v = 0) : v = 0 := by
  have ht : c.There (c.chart e).1 := hc.1.there
  have hf := (diff_normed ht.valid.ne).comp (c.chart e) (ht.cd_ofChart.differentiableAt one_ne_zero)
  have hd := hf.hasFDerivAt.comp e (hc.cd_chart.differentiableAt one_ne_zero).hasFDerivAt
  have he := (hd.congr_of_eventuallyEq (f₁ := normed) (hc.eventually.mono fun x h => by
    dsimp only [Function.comp_apply]
    rw [h.ofChart, normed_rescale (inv_pos.mpr h.2)]
    )).fderiv
  rw [← fderiv_normed_fix hu (mem_loom.mp hv).2, he, ContinuousLinearMap.comp_apply, hz, map_zero]

variable {l : BP ≃L[ℝ] Hb.Phase} {b : Block × Block}

lemma chart_end (hc : c.Valid e) (i : Met) (P : ℝ) :
    c.chart (pRay i 0 e P) = hop c P i (c.chart e) := by
  obtain ⟨r, hr, h⟩ := exists_rescale (ray i 0 e P)
  have hw := inv_pos.mpr hc.2
  rw [pRay, h, c.chart_rescale hr.ne', hop, hc.ofChart, ray_rescale hw, c.chart_rescale hw.ne']

lemma diff_hop (hb : IsBasis (hop c P i) (c.chart e) l b) :
    DifferentiableAt ℝ (hop c P i) (c.chart e) := by
  by_contra h
  have he := hb.step 1 0 0
  rw [fderiv_zero_of_not_differentiableAt h, zero_apply] at he
  have hn := l.injective (he.symm.trans (map_zero l).symm)
  exact one_ne_zero (congrArg (fun x : BP => x.1.1) hn)

lemma square (hc : c.Valid e) (hl : Loop D i P e)
    (hb : IsBasis (hop c P i) (c.chart e) l b) (v : Phase) :
    fderiv ℝ c.chart e (shootD i e P v) =
      fderiv ℝ (hop c P i) (c.chart e) (fderiv ℝ c.chart e v) := by
  have hd := (hc.cd_chart.differentiableAt one_ne_zero).hasFDerivAt
  have h : HasFDerivAt c.chart (fderiv ℝ c.chart e) (pRay i 0 e P) := by rwa [hl.fixed]
  exact Bichar.square (phaseD_deriv hl.through.lives.p_cd1) h hd (diff_hop hb).hasFDerivAt
    (hc.eventually.mono fun _ hv => chart_end hv i P) v

lemma seen (hc : c.Valid e) (hu : rad e.2 = 1) (l : BP ≃L[ℝ] Hb.Phase) :
    ∃ v ∈ loom e, (l.symm (fderiv ℝ c.chart e v)).2 ≠ 0 := by
  let L := l.symm.toContinuousLinearMap.comp (fderiv ℝ c.chart e)
  let M : loom e →ₗ[ℝ] ℝ × Side :=
    (ContinuousLinearMap.fst ℝ _ _ |>.comp L).toLinearMap.comp (loom e).subtype
  have hk : M.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt ((by simp [Side, show 3 < 4 by decide] :
    Module.finrank ℝ (ℝ × Side) < 4).trans_le (loom_dim e))
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨v, v.2, fun hz => hn (Subtype.ext (chart_loom hc hu v.2 (l.symm.injective ?_)))⟩
  rw [map_zero]
  exact Prod.ext hv hz

lemma step (hc : c.Valid e) (hl : Loop D i P e)
    (hb : IsBasis (hop c P i) (c.chart e) l b) (v : Phase) :
    (l.symm (fderiv ℝ c.chart e (shootD i e P v))).2 =
      b.2 (l.symm (fderiv ℝ c.chart e v)).2 := by
  rw [square hc hl hb]
  obtain ⟨⟨⟨a, x⟩, y⟩, he⟩ := l.surjective (fderiv ℝ c.chart e v)
  change l (bp ..) = _ at he
  rw [← he, hb.step, l.symm_apply_apply, l.symm_apply_apply]
  rfl

lemma growth {r s : ℝ} (hr : 0 < r) (hs : r < s)
    (hb : AtBridge P i e b) (hl : Loop D i P e)
    (hg : ∀ w, w ≠ 0 → s * ‖w‖ < ‖b.2 w‖) :
    Grows (shootD i e P) (loom e) r := by
  obtain ⟨c, hc, _, _, l, h⟩ := hb.basis
  obtain ⟨v, hv, hv'⟩ := seen hc hb.unit l
  let L := (ContinuousLinearMap.snd ℝ _ _).comp
    (l.symm.toContinuousLinearMap.comp (fderiv ℝ c.chart e))
  have he x : L (shootD i e P x) = b.2 (L x) := step hc hl h x
  refine Growth.visible hr hs hv L hv' (fun n => ?_)
  rw [he]
  by_cases hz : L ((shootD i e P ^ n) v) = 0
  · rw [hz, norm_zero, mul_zero]; exact norm_nonneg _
  exact (hg _ hz).le

end Bridge

public lemma Day.grey_bridge [Concord] [Slope.API] [ContactAPI]
    (d : Day D P i g) {e} (hl : Loop D i P e)
    {b : Hb.Block × Hb.Block} (hb : Hb.AtBridge P i e b)
    {rate gap} (hp : Hb.Pinched rate gap P b) (hr : 1 < rate-gap) :
    Grey P g κ (toSlope g 0 e) := by
  obtain ⟨r, h₁, h₂⟩ := exists_between (Real.exp_lt_exp.mpr ((one_mul P).symm.trans_lt
    (mul_lt_mul_of_pos_right hr hb.pos)))
  have h := (Real.exp_pos _).trans h₁
  left
  refine ⟨d.theta_loop hl ?_, r, h₁, (d.growth_iff hl h.le).mpr
    (Bridge.growth h h₂ hb hl fun w hw => (hp.unstable w hw).1)⟩

  rw [mult, hb.fixed, hb.unit, div_one, mul_zero, Real.exp_zero]

/-! ### The red portrait -/

section
variable {a : ℕ} {e : Phase} {r : Frame.Rates}

lemma ramp_choice (hv : r.Valid a) (j : Fin 4) :
    ∃ u, ramp r.κ (r.α 0) (r.α 1) j = r.b u ∨
      ramp r.κ (r.α 0) (r.α 1) j = r.κ - r.b u := by
  have h i : r.κ * (1-r.α i) = r.κ - r.b i := by rw [mul_sub, mul_one, hv.κ_mul_α]
  fin_cases j
  · exact ⟨0, .inr (h 0)⟩
  · exact ⟨1, .inr (h 1)⟩
  · exact ⟨1, .inl (hv.κ_mul_α 1)⟩
  · exact ⟨0, .inl (hv.κ_mul_α 0)⟩

public lemma Day.portrait [Frame.ReadingAPI] [Concord] [Slope.API]
    (d : Day D P i g) (hr : Frame.Red a P i e r) (hx : r.κ < 1/100)
    (ht : Through i (Hull (interior D)) 0 e P) :
    Portrait D P g (toSlope g 0 e) r.κ (r.α 0) (r.α 1) := by
  have hv := hr.valid
  have hl : Loop (interior D) i P e := ⟨⟨by rw [← hr.fixed]; exact hr.lives.rad_pRay, ht⟩, hr.fixed⟩
  have d' := d.subset interior_subset
  obtain ⟨⟨hs, hn⟩, hf⟩ := d'.project_loop hl
  refine ⟨⟨hv.κ_pos, hx, hv.α_pos _, hv.α_lt, (hv.α_small _).trans (by norm_num)⟩,

    hr.pos, d.turn, hs, hf, hn, d'.theta_loop hl hr.mult, fun j => ?_⟩
  obtain ⟨u, hu⟩ := ramp_choice hv j
  obtain ⟨v, hv, he, h⟩ := (Frame.ReadingAPI.red hr).contact_eigen _ hu
  exact d'.eigen hl (mem_loom.mpr h) hv he
end

/-! ### Pole/bridge diagram -/

open Hb hiding Phase
open Code

namespace Route
open Geometry.Sheet

variable {R : ℝ} {c : Circuit} {h : Sheet} {B : Node → Phase} {s k : ℝ → V 3}

lemma top (hp : 0 < P) : Tendsto (fun j : ℤ => (j : ℝ)*P) atTop atTop :=
  tendsto_intCast_atTop_atTop.atTop_mul_const hp

lemma bot (hp : 0 < P) : Tendsto (fun j : ℤ => (j : ℝ)*P) atBot atBot :=
  (tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const hp

lemma zero_seam {X : Type} {f : ℝ → X} (hf : Function.Periodic f P) (j : ℤ) :
    f (j * P) = f 0 := by simpa [zsmul_eq_mul] using (hf.zsmul j).eq

variable (a : DAG c P R i h B) (p : TwoPoles P i h s k)
         {q : ℝ → V 3} {v : ℤ → Phase} (m : SeamChain P R i univ v)

def dot (h : Sheet) (q : ℝ → V 3) : Phase := h.phase 0 (q 0)

def trail (h : Sheet) (i : Met) (P : ℝ) (x : V 3) (j : ℤ) : Phase :=
  h.phase (j*P) (h.step i 0 x (j*P))

include a
lemma trail_fixed (hq : h.Orbit i q) (hf : Function.Periodic q P) (j : ℤ) :
    trail h i P (q 0) j = dot h q := by
  rw [trail, hq.step, zero_seam hf, zero_seam (Sink.period_phase a.setting.periodic)]
  rfl

lemma trail_limit {x : V 3} {σ : ℝ} {l : Filter ℤ}
    (hb : h.Basin i σ q 0 x) (hq : h.Orbit i q) (hf : Function.Periodic q P)
    (ht : Tendsto (fun j : ℤ => σ * (j*P)) l atTop) :
    Tendsto (trail h i P x) l (𝓝 (dot h q)) := by
  have hstep : Tendsto (fun j : ℤ => h.step i 0 x (j*P)) l (𝓝 (q 0)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    obtain ⟨T, hT⟩ := hb δ hδ
    filter_upwards [ht.eventually (eventually_ge_atTop T)] with j hj
    rw [← zero_seam hf j] -- rewrites only q 0
    exact lt_of_le_of_lt (hT _ (by rwa [sub_zero])) hδε
  apply ((Sink.phase_diff a.setting.valid 0 (hq.rad _)).continuousAt.tendsto.comp hstep).congr
  intro j
  rw [trail, zero_seam (Sink.period_phase a.setting.periodic)]
  rfl

omit a in
include m in
lemma sample (j : ℤ) : pRay i 0 (v 0) (j * P) = v j := by
  simpa only [Int.cast_zero, sub_zero] using m.arrive (mem_univ 0) (mem_univ j)

include m
lemma eternal (t : ℝ) : Through i (shell 0 R) 0 (v 0) t := by
  have hj (j : ℤ) : Through i (shell 0 R) 0 (v 0) (j*P) := by
    simpa only [Int.cast_zero, sub_zero] using m.go (mem_univ 0) (mem_univ j)
  rcases le_total 0 t with ht|ht
  · obtain ⟨j, hj'⟩ := ((top a.pos).eventually (eventually_ge_atTop t)).exists
    exact (hj j).sub (mem_uIcc_of_le ht hj')
  · obtain ⟨j, hj'⟩ := ((bot a.pos).eventually (eventually_le_atBot t)).exists
    exact (hj j).sub (mem_uIcc_of_ge hj' ht)

lemma tail [LabelAPI] (ha : h.Approaches i 0 (v 0)) :
    ∃ x, rad x = 1 ∧ Tendsto (fun j => v j - trail h i P x j) atBot (𝓝 0) := by
  obtain ⟨ξ, hg⟩ := a.gentle
  have hl := a.setting.labeling hg
  refine ⟨_, hl.label_unit ha, ?_⟩
  have he : Tendsto (fun j : ℤ => 0.7*ξ*-(j*P)) atBot atTop :=
    (tendsto_neg_atBot_atTop.comp (bot a.pos)).const_mul_atTop (mul_pos (by norm_num) hg.pos)
  have ht := ((Real.tendsto_exp_atTop.comp he).inv_tendsto_atTop).smul
    ((hl.track ha).tendsto.comp ((bot a.pos).prodMk tendsto_const_nhds))
  rw [zero_smul] at ht
  apply ht.congr
  intro j
  dsimp only [Function.comp_apply, Pi.inv_apply]
  rw [sample m, inv_smul_smul₀ (Real.exp_ne_zero _)]
  rfl

omit m
include p
lemma trail_north {x : V 3} (hx : rad x = 1) (hn : x ≠ k 0) :
    Tendsto (trail h i P x) atBot (𝓝 (dot h s)) := by
  refine trail_limit a (p.ns.backward hx hn) p.ns.sourcePole.orbit p.periodic_src ?_
  simp_rw [neg_one_mul]
  exact tendsto_neg_atBot_atTop.comp (bot a.pos)

lemma trail_south {x : V 3} (hx : rad x = 1) (hn : x ≠ s 0) :
    Tendsto (trail h i P x) atTop (𝓝 (dot h k)) := by
  refine trail_limit a (p.ns.forward hx hn) p.ns.sinkPole.orbit p.periodic_sink ?_
  simp_rw [one_mul]
  exact top a.pos

include m in
lemma backward [LabelAPI] (ha : h.Approaches i 0 (v 0)) :
    Tendsto v atBot (𝓝 (dot h s)) ∨ Tendsto v atBot (𝓝 (dot h k)) := by
  obtain ⟨x, hx, ht⟩ := tail a m ha
  by_cases he : x = k 0
  · right
    subst x
    simp_rw [trail_fixed a p.ns.sinkPole.orbit p.periodic_sink] at ht
    simpa only [sub_add_cancel, zero_add] using ht.add_const (dot h k)
  left
  simpa only [sub_add_cancel, zero_add] using ht.add (trail_north a p hx he)

lemma dots_ne : dot h k ≠ dot h s := by
  intro he
  have hf := congrArg (fun e => angle e.1) he.symm
  dsimp only [dot] at hf
  rw [a.setting.valid.angle_phase, a.setting.valid.angle_phase, angle_eq (p.ns.sourcePole.orbit.rad _),
    angle_eq (p.ns.sinkPole.orbit.rad _)] at hf
  exact p.ns.ne _ hf

omit p in
lemma marker_ne {x} (hx : x ∈ c.nodes) : B x ≠ dot h q := by
  intro he
  have ht := a.inside x hx 0
  rw [pRay_self, normed_eq (a.bridge x hx).unit, he] at ht
  exact ht.ne (a.setting.valid.gap_pt ..)

structure Ordered (c : Circuit) (B : Node → Phase) (x y : Phase) (f : Phase → ℕ) : Prop where
  field_lt : f x < f y
  edge {z} : z ∈ c.nodes → f y < f (B z)
  adjacent {z w} : Adjacent c z w → f (B z) < f (B w)

lemma order : ∃ f, Ordered c B (dot h s) (dot h k) f := by
  classical
  let prec x := c.nodes.filter (fun y => c.Reaches y x)
  let f (e : Phase) :=
    if hz : ∃ x ∈ c.nodes, B x = e then
      2 + (prec hz.choose).card
    else if e = dot h s then 0 else 1
  have fe {x} (hx : x ∈ c.nodes) : f (B x) = 2 + (prec x).card := by
    have hz : ∃ y ∈ c.nodes, B y = B x := ⟨_, hx, rfl⟩
    unfold f
    rw [dite_eq_left hz, a.distinct hz.choose_spec.1 hx hz.choose_spec.2]

  have hn q : ¬ ∃ x ∈ c.nodes, B x = dot h q := by
    rintro ⟨_, hx, he⟩
    exact marker_ne a hx he
  have fk : f (dot h k) = 1 := by unfold f; rw [dite_eq_right (hn k), ite_eq_right (dots_ne a p)]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [fk]
    unfold f
    rw [dite_eq_right (hn s), ite_eq_left rfl]
    decide
  · intro z hz
    rw [fk, fe hz]
    omega
  · intro z w hw
    have h := hw.reaches
    rw [fe h.mem.1, fe h.mem.2]
    refine Nat.add_lt_add_left (Finset.card_lt_card ⟨fun x hx => ?_, fun he => ?_⟩) 2
    · obtain ⟨hx, hr⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, hr.trans h⟩
    have hm : w ∈ prec w := Finset.mem_filter.mpr ⟨h.mem.2, c.reaches_refl h.mem.2⟩
    exact hw.ne (h.antisymm (Finset.mem_filter.mp (he hm)).2)

def spots (c : Circuit) (B : Node → Phase) (x y : Phase) : Set Phase :=
  insert x (insert y (B '' c.nodes))

def Trip (f : Phase → ℕ) (S : Set Phase) (v : ℤ → Phase) : Prop :=
  (∃ x ∈ S, ∀ j, v j = x) ∨
    ∃ x ∈ S, ∃ y ∈ S, Tendsto v atBot (𝓝 x) ∧ Tendsto v atTop (𝓝 y) ∧ f x < f y

include m

variable {f : Phase → ℕ} (o : Ordered c B (dot h s) (dot h k) f)
include o

local notation "S" => spots c B (dot h s) (dot h k)

lemma trip_sheet (hd : h.defect 0 (v 0) = 0) : Trip f S v := by
  let x := angle (v 0).1
  have hx : rad x = 1 := rad_angle _
  have hv := a.setting.valid
  have he : v = trail h i P x := by
    funext j
    have h0 : v 0 = h.phase 0 x := (hv.defect_eq_zero ..).mp hd
    rw [← sample m, h0, hv.invariant]
    rfl
  rw [he]
  have hs : dot h s ∈ S := .inl rfl
  have hk : dot h k ∈ S := .inr (.inl rfl)
  by_cases u : x = s 0
  · rw [u]
    exact .inl ⟨_, hs, trail_fixed a p.ns.sourcePole.orbit p.periodic_src⟩
  by_cases w : x = k 0
  · rw [w]
    exact .inl ⟨_, hk, trail_fixed a p.ns.sinkPole.orbit p.periodic_sink⟩
  exact .inr ⟨_, hs, _, hk, trail_north a p hx w, trail_south a p hx u, o.field_lt⟩

lemma trip [LabelAPI] [EndAPI] : Trip f S v := by
  have u := (m.state (mem_univ 0)).2
  rcases a.future 0 _ u (fun t _ => eternal a m t) with hd | ⟨y, hy, e⟩
  · exact trip_sheet a p m o hd
  have spot {x} (hx : x ∈ c.nodes) : B x ∈ S := .inr (.inr ⟨_, hx, rfl⟩)
  have ty : Tendsto v atTop (𝓝 (B y)) := (e.seam (a.closedRay hy)).congr (sample m)
  rcases a.past 0 _ u (fun t _ => eternal a m t) with hg | ⟨x, hx, e'⟩
  · right
    rcases backward a p m hg with hs|hk
    · exact ⟨_, .inl rfl, _, spot hy, hs, ty, o.field_lt.trans (o.edge hy)⟩
    exact ⟨_, .inr (.inl rfl), _, spot hy, hk, ty, o.edge hy⟩
  rcases a.links _ _ u _ hx _ hy e' e with ⟨-, he⟩|⟨he, -⟩
  · left
    refine ⟨_, spot hx, fun j => ?_⟩
    rw [← sample m, he, (a.closedRay hx).zero, (a.closedRay hx).seam]
  right
  exact ⟨_, spot hx, _, spot hy, (e'.seam (a.closedRay hx)).congr (sample m), ty, o.adjacent he⟩

omit m o
variable {e : Phase}

lemma healthy (he : e ∈ S) :
    rad e.2 = 1 ∧ Lives i 0 e P ∧ pRay i 0 e P = e := by
  have hv := a.setting.valid
  have hp {q} (hq : h.Orbit i q) (hf : Function.Periodic q P) :
      pRay i 0 (dot h q) P = dot h q := by
    rw [dot, hv.invariant, hq.step, hf.eq, (Sink.period_phase a.setting.periodic).eq]
  rcases he with he | he | ⟨x, hx, rfl⟩
  · rw [he]; exact ⟨hv.unit .., hv.lives .., hp p.ns.sourcePole.orbit p.periodic_src⟩
  · rw [he]; exact ⟨hv.unit .., hv.lives .., hp p.ns.sinkPole.orbit p.periodic_sink⟩
  have t := a.bridge x hx
  exact ⟨t.unit, t.lives, by rw [pRay, t.fixed, normed_eq t.unit]⟩

lemma loop_of_limit {l : Filter ℤ} [l.NeBot] (hc : IsClosed D) (he : e ∈ S)
    (hs : ∀ j, Span D i P (v j)) (ht : Tendsto v l (𝓝 e)) :
    Loop D i P e := by
  obtain ⟨hu, hv, hf⟩ := healthy a p he
  refine ⟨⟨hu, hv, fun t h => ?_⟩, hf⟩
  have ha := (hv.sub h).cd1.continuousAt
  have hm : Tendsto (fun j => ((0:ℝ), v j, t)) l (𝓝 (0, e, t)) :=
    tendsto_const_nhds.prodMk_nhds (ht.prodMk_nhds tendsto_const_nhds)
  have hj := ha.tendsto.comp hm
  simp only [inputs,Function.comp_def] at hj
  change sp _ ∈ D
  rw [sp_tx]
  refine hc.mem_of_tendsto hj.fst_nhds (.of_forall fun j => ?_)
  have hz : sp (tx t (ray i 0 (v j) t).1) ∈ D := (hs j).through.mem t h
  rwa [sp_tx] at hz

variable [SeamAPI] (hs : ∀ x ∈ D, rad x ≤ R)
include hs

omit p in
lemma seam (spans : ∀ j, Span D i P (v j)) (step : ∀ j, pRay i 0 (v j) P = v (j+1)) :
    SeamChain P R i univ v :=
  SeamChain.of_step a.per a.setting.setup ordConnected_univ
    (fun j _ => ⟨hs _ (spans j).start, (spans j).unit⟩)
    (fun j _ _ => ⟨(spans j).through.mono (fun _ hx => ⟨rad_nonneg _, hs _ hx⟩), step j⟩)

variable [LabelAPI] [EndAPI]

lemma spot (hl : Loop D i P e) : e ∈ S := by
  obtain ⟨_, o⟩ := order a p
  rcases trip a p (seam a hs (v := fun _ => e) (fun _ => hl.toSpan) (fun _ => hl.fixed)) o with
      ⟨_, hx, h⟩ | ⟨_, hx, _, _, ht, -⟩
  · dsimp only at h; rwa [h 0]
  · rwa [tendsto_nhds_unique tendsto_const_nhds ht]

variable [Concord] (d : Day D P i g)
include d

lemma finite : (loop D g P).Finite := by
  have hf : (S).Finite := ((c.nodes.finite_toSet.image _).insert _).insert _
  exact (hf.image (toSlope g 0)).subset (fun _ hz =>
    ⟨_, spot a p hs (d.lift_loop hz), (d.lift_pass hz.1).2⟩)

lemma diagram (hc : IsClosed D) : Diagram D g P := by
  obtain ⟨f, o⟩ := order a p
  refine ⟨fun z => f (ofSlope g 0 z), fun u hu => ?_⟩
  let v j := ofSlope g 0 (u j)
  have spans j : Span D i P (v j) := (d.lift_pass (hu.1 j)).1
  have eq j : toSlope g 0 (v j) = u j := (d.lift_pass (hu.1 j)).2
  have seam := seam a hs spans (fun j => by dsimp only [v]; rw [d.lift_end (hu.1 j), hu.2 j])
  rcases trip a p seam o with ⟨_, _, h⟩|⟨_, hx, _, hy, tx, ty, h⟩
  · have hh j : u j = u 0 := by rw [← eq, ← eq 0, h, h]
    exact .inl ⟨_, ⟨hu.1 0, (hu.2 0).trans (hh _)⟩, hh⟩
  have map {l : Filter ℤ} {x} (span : Span D i P x) (t : Tendsto v l (𝓝 x)) :
      Tendsto u l (𝓝 (toSlope g 0 x)) := by
    have hd := (d.atSlice 0 span.start).toSlope_diff span.through.lives.start.2
    exact (hd.continuousAt.tendsto.comp t).congr eq
  have x := loop_of_limit a p hc hx spans tx
  have y := loop_of_limit a p hc hy spans ty
  right
  refine ⟨_, d.project_loop x, _, d.project_loop y, map x.toSpan tx, map y.toSpan ty, ?_⟩
  dsimp only
  rwa [(d.project_span x.toSpan).2, (d.project_span y.toSpan).2]

end Route

open Geometry.Sheet Facet.Route Code.Route in
public lemma Day.classify [SeamAPI] [EndAPI] [LabelAPI] [RayAPI] [QuotientAPI]
    [Concord] [Slope.API] [ContactAPI] {R : ℝ} {c : Circuit} {h : Sheet} {B : Node → Phase}
    {src sink : ℝ → V 3} {a : ℕ} {b : V 2} {k : ℝ}
    (d : Day D P i g) (hc : IsClosed D) (hs : ∀ x ∈ D, rad x ≤ R)
    (ha : DAG c P R i h B) (p : TwoPoles P i h src sink)
    (hp : h.Pole i P a src sink κ b k)
    (hg : h.Gentle i (-1) κ) (hx : κ ≤ 0.01)
    (hb : ∀ x ∈ c.nodes, ∃ b r σ, AtBridge P i (B x) b ∧ Pinched r σ P b ∧ 1 < r - σ) :
    (loop D g P).Finite ∧ Diagram D g P ∧
      ∀ z ∈ loop D g P, z ≠ toSlope g 0 (h.phase 0 (src 0)) → Grey P g κ z := by
  refine ⟨finite ha p hs d, diagram ha p hs d hc, fun z hz => ?_⟩
  rw [← (d.lift_pass hz.1).2]
  have hl := d.lift_loop hz
  generalize ofSlope g 0 z = e at *
  rcases spot ha p hs hl with he | he | ⟨x, hx, rfl⟩
  · subst e; exact fun hn => (hn rfl).elim
  · subst e; exact fun _ => d.grey_sink hp p.periodic_sink hg hx hl
  obtain ⟨_, _, _, a, u, v⟩ := hb x hx
  exact fun _ => d.grey_bridge hl a u v

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet
