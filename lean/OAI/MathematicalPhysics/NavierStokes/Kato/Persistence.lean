module

public import OAI.MathematicalPhysics.NavierStokes.Kato.Estimates
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical

/-!
# Kato persistence and smoothing into the space of bounded functions

After any positive restart the Kato solution is the bounded mild one,
so in particular we inherit smoothing. For equality of lifespans we
also need persistence of L⁶ through bounded mild evolution. We do this
by freezing one factor in L∞: the resulting linear Volterra equation
is soluble in L⁶; the solution also solves in L∞ and so agrees with
the bounded mild solution.

The short-time estimate in `fit` maps a ball of L³ data into a uniform ball.
-/

open OAI.Analysis.HeatKernel

open OAI.Analysis HeatKernel NormEstimates VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.BoundedMild

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open _root_.MeasureTheory Set Filter
open scoped Topology

namespace Kato

open Mixed
open Volterra hiding Solves life sol
open scoped FastNormed FastVector FastLp

section

variable {ν a b t T : ℝ} {f : X 3} {u v : ℝ → X 6} {x : X 6} {y : X ⊤}

/-! ## L⁶ persistence -/

private lemma frozen {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {w : ℝ → E} (hw : Traj 0 T w) :
    NonlinOn 0 T (fun t x => B (w t) x) ∧
      ∃ C, ∀ t ∈ Icc 0 T, ∀ x, ‖B (w t) x‖ ≤ C * (1 + ‖x‖) := by
  obtain ⟨M, hM, b⟩ := hw.bdd_nonneg
  have hL : 0 ≤ ‖B‖ * M := mul_nonneg (norm_nonneg _) hM
  have le t (ht : t ∈ Icc 0 T) x := (B (w t)).le_of_opNorm_le (B.le_opNorm_of_le (b ht)) x
  refine ⟨fun _ _ => ⟨_, hL, ?_, ?_, ?_⟩, _, fun t ht x => (le t ht x).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hL)⟩
  · intro x
    exact (B.flip x).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable
  · exact fun _ _ => by simpa only [map_zero, norm_zero] using hL
  · intro t ht x y _ _
    rw [← map_sub]
    exact le t ht _

variable (hν : 0 < ν)
include hν

theorem persist_general {p r : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ⊤) (hle : r ≤ p) (hs : p⁻¹ + p⁻¹ = r⁻¹) (ho : -1 < power p ⊤)
    {x : X p} {w : ℝ → X ⊤} (hw : BoundedMild.Solves ν y T w) (hx : x =ᵐ[volume] y) :
    ∃ v : ℝ → X p, ContinuousOn v (Icc 0 T) ∧
      EqOn v (response ν p x (stress r v)) (Icc 0 T) ∧
      ∀ t ∈ Ioc 0 T, v t =ᵐ[volume] w t := by
  -- Linear equation
  obtain ⟨_, k⟩ := kernelOn hν (r := p) le_rfl (by rw [power_self]; norm_num)
  specialize k T
  obtain ⟨hn, grow⟩ := frozen (BoundedMild.outerLp ⊤ p p ℝ) hw.toTraj
  obtain ⟨v, hv⟩ := k.exists_of_growth hn (free_traj hν x T) grow
  let F t := BoundedMild.outerLp ⊤ p p ℝ (w t) (v t)
  have eq : EqOn v (response ν p x F) (Icc 0 T) := hv.eqn
  obtain ⟨hm, _, hb⟩ := hn.comp hv.toTraj
  have val : Valid ν p T F := ⟨le_rfl, fun ht => k.integrable hm hb ht⟩
  -- Transfer to L∞
  let z := response ν ⊤ y F
  obtain ⟨_, l⟩ := kernelOn hν le_top ho
  specialize l T
  have val' : Valid ν ⊤ T F := ⟨le_top, fun ht => l.integrable hm hb ht⟩
  have vz t (ht : t ∈ Ioc 0 T) : v t =ᵐ[volume] z t := by
    rw [eq (Ioc_subset_Icc_self ht)]
    exact val.response_ae hν val' le_rfl le_rfl hx (fun _ _ => .rfl) ht
  -- Uniqueness for the linear problem in L∞
  let N t := (BoundedMild.outerLp ⊤ ⊤ ⊤ ℝ (w t) : X ⊤ → Y ⊤)
  have hz : Volterra.Solves 0 T (kernel ν ⊤ ⊤) N (free ν ⊤ ⊤ y) z := by
    refine ⟨(Mixed.free_traj hν y T).add (.of_continuousOn (l.duhamel_continuousOn hm hb)), ?_⟩
    exact (val'.transfer hν le_top y (G := fun t => N t (z t))
      (fun t ht => outer_ae (by simp) (by simp) .rfl (vz t ht))).2
  obtain ⟨_, kl⟩ := BoundedMild.kernelOn hν
  have vw t (ht : t ∈ Ioc 0 T) : v t =ᵐ[volume] w t := by
    have e : EqOn z w (Icc 0 T) := hz.unique (kl T)
      (frozen (BoundedMild.outerLp ⊤ ⊤ ⊤ ℝ) hw.toTraj).1 ⟨hw.toTraj, hw.eqn⟩
    rw [← e (Ioc_subset_Icc_self ht)]
    exact vz t ht
  -- Thus v solves the nonlinear problem
  refine ⟨v, hv.continuousOn k hn
    ((free_self_cont hν hp x).mono Icc_subset_Ici_self), eq.trans ?_, vw⟩
  exact (val.transfer hν hle x (G := stress r v) (fun t ht =>
    outer_ae (by simp) hs (vw t ht).symm .rfl)).2

theorem persist {w : ℝ → X ⊤} (hw : BoundedMild.Solves ν y T w) (hx : x =ᵐ[volume] y) :
    ∃ v : ℝ → X 6, ContinuousOn v (Icc 0 T) ∧
      EqOn v (response ν 6 x (stress 3 v)) (Icc 0 T) ∧
      ∀ t ∈ Ioc 0 T, v t =ᵐ[volume] w t :=
  persist_general hν (by norm_num) triple_six.le triple_six.square triple_top.order hw hx

/-! ## Extension and lifespan -/

theorem Solves.extend (ha : 0 < a) (hu : Solves ν f a u)
    (hb : 0 ≤ b) (hy : y =ᵐ[volume] u a) (lt : b < BoundedMild.lifespan ν y) :
    ∃ w, Solves ν f (a + b) w := by
  obtain ⟨v, cv, eq, _⟩ := persist hν (BoundedMild.solves hν lt) hy.symm
  have init : v 0 = u a := by
    rw [eq ⟨le_rfl, hb⟩, response, Pi.add_apply, Mixed.free_zero, duhamel_self, add_zero]
  -- Glue by summing extensions held constant beyond each piece, subtracting the common value.
  let w t := u (min t a) + v (max (t - a) 0) - u a
  have left : EqOn w u (Ioc 0 a) := by
    intro t ht
    simp [w, ht.2, init]
  have right : EqOn (fun t => w (a + t)) v (Icc 0 b) := by
    intro t ht
    simp [w, ht.1]
  have pre := hu.congr left
  have van : Vanishes (weight 6) (a + b) w := by
    refine ⟨(ContinuousOn.add (hu.cont.comp' (by fun_prop)
      (fun _ h => ⟨lt_min h.1 ha, min_le_right ..⟩)) (cv.comp' (by fun_prop)
        (fun _ h => ⟨le_max_right .., max_le ((sub_le_iff_le_add').mpr h.2) hb⟩))).sub
          continuousOn_const, ?_⟩
    rw [nhdsWithin_Ioc_eq_nhdsGT (add_pos_of_pos_of_nonneg ha hb),
      ← nhdsWithin_Ioc_eq_nhdsGT ha]
    exact pre.van.lim
  refine ⟨w, Solves.iff_response.mpr ⟨van, ?_⟩⟩
  intro t ht
  rcases le_total t a with h | h
  · exact pre.fixed ⟨ht.1, h⟩
  obtain ⟨s, hs, rfl⟩ := exists_nonneg_add_of_le h
  have hs' : s ∈ Icc 0 b := ⟨hs, le_of_add_le_add_left ht.2⟩
  rw [(triple_six.valid hν van).split hν triple_six.start ha
      (pre.fixed ⟨ha, le_rfl⟩) hs', left ⟨ha, le_rfl⟩]
  refine (right hs').trans ((eq hs').trans ?_)
  exact pic_congr (K := kernel ν 3 6) (N := flux 6 3) (v := free ν 6 6 (u a))
    (right.symm.mono Ioo_subset_Icc_self) hs'

theorem Solves.lt_life (hu : Solves ν f T u) : T < life ν f := by
  rcases le_or_gt T 0 with hT | hT
  · exact (EReal.coe_nonpos.mpr hT).trans_lt (life_pos hν f)
  obtain ⟨b, hb, lt⟩ := EReal.exists_between_coe_real (BoundedMild.lifespan_pos hν (toTop ν f u T))
  rw [EReal.coe_pos] at hb
  obtain ⟨_, h⟩ := hu.extend hν hT hb.le (hu.top_ae hν ⟨hT, le_rfl⟩) lt
  exact (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right T hb)).trans_le
    (h.le_life (add_pos hT hb).le)

theorem solTop_ae (ha : 0 < a) (lt : a < life ν f) :
    solTop ν f a =ᵐ[volume] sol ν f a :=
  (solves hν lt).top_ae hν ⟨ha, le_rfl⟩

theorem restart_life (ha : 0 < a) (lt : a < life ν f) :
    ↑(a + b : ℝ) < life ν f ↔ b < BoundedMild.lifespan ν (solTop ν f a) := by
  rcases le_or_gt 0 b with hb | hb
  · have e := solTop_ae hν ha lt
    refine ⟨fun hl => ((solves hν hl).tail_ae hν ha hb e).1, fun hl => ?_⟩
    obtain ⟨_, h⟩ := (solves hν lt).extend hν ha hb e hl
    exact h.lt_life hν
  · exact iff_of_true ((EReal.coe_lt_coe_iff.mpr (add_lt_of_neg_right a hb)).trans lt)
      ((EReal.coe_neg'.mpr hb).trans (BoundedMild.lifespan_pos hν _))

omit hν in
private lemma eq_of_test {u v : EReal} (h : ∀ t : ℝ, t < u ↔ t < v) : u = v := by
  apply le_antisymm <;> by_contra! lt <;>
    obtain ⟨t, a, b⟩ := EReal.exists_between_coe_real lt
  · exact a.not_gt ((h t).mp b)
  · exact a.not_gt ((h t).mpr b)

theorem life_of_restart (ha : 0 < a) (lt : a < life ν f)
    (hb : BoundedMild.lifespan ν (solTop ν f a) = b) :
    life ν f = ↑(a + b : ℝ) :=
  eq_of_test fun t => by
    simpa only [add_sub_cancel, hb, EReal.coe_lt_coe_iff, sub_lt_iff_lt_add']
      using restart_life hν ha lt (b := t - a)

/-! ## The velocity -/

lemma vel_eq {y : X ⊤} (hb : b ∈ BoundedMild.positiveTimes ν y)
    (e : BoundedMild.solution ν y b =ᵐ[volume] sol ν f t) :
    vel ν f t = BoundedMild.velocity ν y b ∧ vel ν f t =ᵐ[volume] sol ν f t := by
  have ae := (BoundedMild.velocity_ae hν hb).trans e
  have eq : vel ν f t = BoundedMild.velocity ν y b :=
    DFunLike.coe_fn_eq.mpr (contRep_eq (g := contRep (BoundedMild.solution ν y b)) ae.symm)
  rw [eq]
  exact ⟨rfl, ae⟩

theorem restart_vel (ha : 0 < a) (hb : 0 < b) (lt : ↑(a + b : ℝ) < life ν f) :
    vel ν f (a + b) = BoundedMild.velocity ν (solTop ν f a) b ∧
    vel ν f (a + b) =ᵐ[volume] sol ν f (a + b) := by
  have h := solves hν lt
  obtain ⟨lt', ae⟩ := h.tail_ae hν ha hb.le (h.top_ae hν ⟨ha, le_add_of_nonneg_right hb.le⟩)
  exact vel_eq hν ⟨hb, lt'⟩ ae

theorem vel_ae (ht : 0 < t) (lt : t < life ν f) : vel ν f t =ᵐ[volume] sol ν f t := by
  rw [← add_halves t] at lt ⊢
  exact (restart_vel hν (half_pos ht) (half_pos ht) lt).2

theorem vel_le (ht : 0 < t) (lt : t < life ν f) (x : R3) :
    ‖vel ν f t x‖ ≤ ‖solTop ν f t‖ :=
  norm_le_lpTop ((solTop_ae hν ht lt).trans (vel_ae hν ht lt).symm) (contRep _).continuous x

theorem solenoidal (hf : Solenoidal f) (ht : 0 < t) (lt : t < life ν f) :
    Solenoidal (solTop ν f t) := by
  obtain ⟨val, eq⟩ := (solves hν lt).top_rule hν
  have mem : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  rw [solTop, eq mem, response, Pi.add_apply]
  have freeSol : Solenoidal (free ν 3 ⊤ f t) :=
    solenoidal_heatLp (hf := hf) le_top (mul_pos hν ht)
  refine (freeSol.add ?_).congr (Lp.coeFn_add ..).symm
  refine solenoidal_interval ht.le (val.integ mem) ?_
  intro s hs
  have hz : 0 < RCLike.re (ν * (t - s)) := mul_pos hν (sub_pos.mpr hs.2)
  exact (solenoidal_stokesLp le_top hz _).neg.congr (Lp.coeFn_neg _).symm

/-- Smooth velocity-pressure pair. -/
theorem smoothFlowAt (hf : Solenoidal f) (ht : 0 < t) (lt : t < life ν f) :
    BoundedMild.SmoothFlowAt ν (vel ν f) t := by
  obtain ⟨a, ha, at'⟩ := exists_between ht
  have lt' := (EReal.coe_lt_coe_iff.mpr at').trans lt
  have mem : t - a ∈ BoundedMild.positiveTimes ν (solTop ν f a) :=
    ⟨sub_pos.mpr at', (restart_life hν ha lt').mp (by rwa [add_sub_cancel])⟩
  apply (BoundedMild.smoothFlowAt hν (solenoidal hν hf ha lt') mem).translate
  filter_upwards [(continuousAt_id.sub_const a) ((BoundedMild.isOpen_positiveTimes _ _).mem_nhds mem)]
    with r hr
  change r - a ∈ BoundedMild.positiveTimes _ _ at hr
  have e := (restart_vel hν ha hr.1 ((restart_life hν ha lt').mpr hr.2)).1
  rwa [add_sub_cancel] at e

/-! ## Compatibility for all data in the overlap -/

variable (e : f =ᵐ[volume] y)
include e

omit hν in
lemma mem_six : MemLp f 6 volume := by
  have f₃ := Lp.memLp f
  have fTop := (Lp.memLp y).ae_eq e.symm
  apply (memLp_norm_rpow_iff (q := 2) f₃.aestronglyMeasurable (by norm_num) (by norm_num)).mp
  have eq : (6 : ENNReal) / 2 = 3 := by
    rw [show (6 : ENNReal) = 3 *
      2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  simp only [eq, ENNReal.toReal_ofNat, Real.rpow_two, pow_two]
  exact f₃.norm.fun_mul fTop.norm

theorem overlap (ht : 0 < t) (lt : t < BoundedMild.lifespan ν y) :
    t < life ν f ∧ solTop ν f t = BoundedMild.solution ν y t ∧
      vel ν f t = BoundedMild.velocity ν y t := by
  have ae := (mem_six e).coeFn_toLp
  obtain ⟨v, cv, eq, agree⟩ := persist hν (BoundedMild.solves hν lt) (ae.trans e)
  have h : Solves ν f t v := by
    refine Solves.iff_response.mpr ⟨(Traj.of_continuousOn cv).vanishes pos_six, ?_⟩
    intro s hs
    rw [eq (Ioc_subset_Icc_self hs)]
    simp only [response, Pi.add_apply]
    rw [Lp.ext (free_ae hν le_rfl triple_six.start ae hs.1)]
  have ae' := agree t ⟨ht, le_rfl⟩
  rw [h.eq_sol hν ⟨ht, le_rfl⟩] at ae'
  exact ⟨h.lt_life hν, Lp.ext ((solTop_ae hν ht (h.lt_life hν)).trans ae'),
    (vel_eq hν ⟨ht, lt⟩ ae'.symm).1⟩

theorem life_eq : life ν f = BoundedMild.lifespan ν y := by
  obtain ⟨a, ha, lt⟩ := EReal.exists_between_coe_real (BoundedMild.lifespan_pos hν y)
  rw [EReal.coe_pos] at ha
  obtain ⟨lt', eq, _⟩ := overlap hν e ha lt
  apply eq_of_test
  intro t
  rw [← add_sub_cancel a t, restart_life hν ha lt', BoundedMild.restart_lifespan hν ha.le lt, eq]

end

/-! ## Fitting the balls

We show the stability transfers to the L³ ball, as long as we have overlap
and strong continuity in L∞ through zero for the center.
Fit the short-time image inside the uniform ball, then restart.
-/

variable {ν C : ℝ} (hν : 0 < ν)
include hν

variable {b : X 3} {a : X ⊤} (e : b =ᵐ[volume] a)
  (lim : Tendsto (BoundedMild.solution ν a) (𝓝[>] 0) (𝓝 a))
include e lim

lemma fit {r : ℝ} (hr : 0 < r) :
    ∃ τ > (0 : ℝ), ∃ δ > 0, ∃ M > 0, ∃ L > (0 : ℝ),
      (∀ {f}, ‖f - b‖ < δ → τ < life ν f ∧ ‖solTop ν f τ - a‖ < r) ∧
      (∀ {f}, ‖f - b‖ < δ → ∀ t ∈ Ioc 0 τ, ∀ x, ‖vel ν f t x‖ ≤ M * (1 / Real.sqrt t)) ∧
      ∀ {f g}, ‖f - b‖ < δ → ‖g - b‖ < δ →
        ‖solTop ν f τ - solTop ν g τ‖ ≤ L * ‖f - g‖ := by
  obtain ⟨T, hT, near⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (lim (Metric.ball_mem_nhds a hr))
  obtain ⟨τ, ht, ρ, hρ, solves, _, c⟩ := short hν b hT
  obtain ⟨M, hM, bound⟩ := c.bounded hρ
  obtain ⟨K, hK, change⟩ := c.lip
  let F f := solTop ν f τ
  let L := K * τ ^ (-weight ⊤)
  have hL : 0 < L := mul_pos hK (Real.rpow_pos_of_pos ht.1 _)
  have lt {f} (hf : ‖f - b‖ < ρ) := (solves hf).lt_life hν
  have hb : ‖b - b‖ < ρ := by simpa
  have center : F b ∈ Metric.ball a r := by
    rw [show F b = _ from (overlap hν e ht.1 ((life_eq hν e) ▸ lt hb)).2.1]
    exact near ht
  have lip {f g} (hf : ‖f - b‖ < ρ) (hg : ‖g - b‖ < ρ) :
      ‖F f - F g‖ ≤ L * ‖f - g‖ := by
    dsimp [L]
    rw [mul_right_comm]
    exact (((c.van hf).sub (c.van hg)).le ⟨ht.1, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_right (change hf hg) (Real.rpow_nonneg ht.1.le _))
  have cont : ContinuousAt F b := by
    refine continuousAt_of_locally_lipschitz hρ L ?_
    simp only [dist_eq_norm]
    exact fun _ hf => lip hf hb
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (Metric.ball_mem_nhds b hρ)
    (cont (Metric.isOpen_ball.mem_nhds center)))
  simp only [subset_def, mem_inter_iff, mem_preimage, Metric.mem_ball, dist_eq_norm] at sub
  refine ⟨τ, ht.1, δ, hδ, M, hM, L, hL, fun {f} hf => ⟨lt (sub _ hf).1, (sub _ hf).2⟩,
    ?_, fun hf hg => lip (sub _ hf).1 (sub _ hg).1⟩
  intro f hf t ht x
  have lt' := (EReal.coe_le_coe ht.2).trans_lt (lt (sub _ hf).1)
  rw [one_div, Real.sqrt_eq_rpow, ← weight_top, ← Real.rpow_neg ht.1.le]
  exact (vel_le hν ht.1 lt' x).trans (((c.van (sub _ hf).1).le ht).trans
    (mul_le_mul_of_nonneg_right (bound (sub _ hf).1) (Real.rpow_nonneg ht.1.le _)))


end Kato

end

end OAI.MathematicalPhysics.NavierStokes
