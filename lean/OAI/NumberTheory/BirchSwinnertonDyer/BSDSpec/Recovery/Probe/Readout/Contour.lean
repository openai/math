module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Signal
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
Residue decoding via contours.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open Polynomial

variable {c a : ℂ} {r E : ℝ} {f g : ℂ → ℂ}

open scoped Real in
private def readCircle (c : ℂ) (r : ℝ) (f : ℂ → ℂ) :=
  (2 * π * Complex.I)⁻¹ • (∮ z in C(c, r), f z)

/-- One possible simple pole with given residue, using boundary data. -/
private def One (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (a m : ℂ) : Prop :=
  a ∈ ball c r ∧ ∃ G, DifferentiableOn ℂ G (closedBall c r) ∧ G a = m ∧
    ∀ z ∈ sphere c r, f z = G z / (z-a)

variable {u : ℂ}

private lemma no_boundary (ha : a ∈ ball c r) {z : ℂ} (hz : z ∈ sphere c r) :
    z-a ≠ 0 :=
  sub_ne_zero.mpr fun h => (mem_ball.mp ha).ne (h ▸ mem_sphere.mp hz)

private lemma One.cont (h : One c r f a u) : ContinuousOn f (sphere c r) := by
  obtain ⟨ha,G,hG,_,he⟩ := h
  exact ((hG.continuousOn.mono sphere_subset_closedBall).div
    (continuousOn_id.sub continuousOn_const) fun _ hz => no_boundary ha hz).congr
      fun z hz => he z hz

private lemma One.read (h : One c r f a u) : readCircle c r f = u := by
  obtain ⟨ha,G,hG,rfl,he⟩ := h
  have I := (hG.mono closure_ball_subset_closedBall).diffContOnCl
  unfold readCircle
  refine Eq.trans ?_ (I.two_pi_i_inv_smul_circleIntegral_sub_inv_smul ha)
  congr 1
  exact circleIntegral.integral_congr (pos_of_mem_ball ha).le fun z hz =>
    by rw [he z hz]; simp [div_eq_inv_mul]

private lemma One.test (h : One c r f a u) {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (closedBall c r)) :
    One c r (fun z => p z * f z) a (p a * u) := by
  obtain ⟨ha,G,hG,rfl,he⟩ := h
  exact ⟨ha,_,hp.mul hG,rfl,fun z hz => by simp [he z hz, mul_div_assoc]⟩

private lemma One.zero (hf : DifferentiableOn ℂ f (closedBall c r)) (ha : a ∈ ball c r) :
    One c r f a 0 := by
  refine ⟨ha,(fun z => f z * (z-a)),by fun_prop,by simp,fun z hz => ?_⟩
  rw [mul_div_cancel_right₀ _ (no_boundary ha hz)]

private lemma mass_error {b v : ℂ} (hf : One c r f a u) (hg : One c r g b v)
    (hr : r ≤ 1/2) (hE : 0 ≤ E) (h : ∀ z ∈ sphere c r, ‖f z - g z‖ ≤ E) : ‖u-v‖ ≤ E := by
  have r0 := (pos_of_mem_ball hf.1).le
  rw [← hf.read, ← hg.read]
  unfold readCircle
  rw [← smul_sub, ← circleIntegral.integral_sub (hf.cont.circleIntegrable r0)
    (hg.cont.circleIntegrable r0)]
  exact (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const r0 h).trans
    (mul_le_of_le_one_left hE (by linarith))

private lemma pole_error {b v : ℂ} (hf : One c r f a u) (hg : One c r g b v)
    (hr : r ≤ 1/2) (hE : 0 ≤ E) (h : ∀ z ∈ sphere c r, ‖f z - g z‖ ≤ E) :
    ‖a-b‖ * ‖v‖ ≤ E := by
  have p : DifferentiableOn ℂ (fun z => a-z) (closedBall c r) := by fun_prop
  have e := mass_error (hf.test p) (hg.test p) hr hE
  simp only [sub_self, zero_mul, zero_sub, norm_neg, norm_mul, ← mul_sub] at e
  apply e
  intro z hz
  have : ‖a-z‖ ≤ 1 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right a z c, mem_sphere.mp hz, mem_ball.mp hf.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (h z hz)

variable {d : ℕ}

private lemma exact_one {m l : Fin d → ℂ} {i : Fin d} (hi : l i ∈ ball c r)
    (hout : ∀ j, j ≠ i → l j ∉ closedBall c r) :
    One c r (principal m l) (l i) (m i) := by
  let G (z : ℂ) := ∑ j ∈ Finset.univ.erase i, m j / (z-l j)
  have hG : DifferentiableOn ℂ G (closedBall c r) := by
    apply DifferentiableOn.fun_sum
    intro j hj
    exact (differentiableOn_const _).div (differentiableOn_id.sub_const _) fun z hz =>
      sub_ne_zero.mpr fun h => hout j (Finset.mem_erase.mp hj).1 (h ▸ hz)
  refine ⟨hi,fun z => m i + G z * (z-l i),by fun_prop,by simp,fun z hz => ?_⟩
  rw [add_div, mul_div_cancel_right₀ _ (no_boundary hi hz)]
  exact (Finset.add_sum_erase _ (fun j => m j / (z-l j)) (Finset.mem_univ i)).symm

private lemma fitted_one {p q : ℂ[X]} {w : Fin d → ℂ} {i : Fin d}
    (hq : q = ∏ j, (X - C (w j))) (hi : w i ∈ ball c r)
    (hout : ∀ j, j ≠ i → w j ∉ closedBall c r) :
    One c r (fun z => p.eval z / q.eval z) (w i)
     (p.eval (w i) / (derivative q).eval (w i)) := by
  let s := ∏ j ∈ Finset.univ.erase i, (X - C (w j))
  have he : q = (X-C (w i)) * s := hq.trans
    (Finset.mul_prod_erase _ (fun j => X - C (w j)) (Finset.mem_univ i)).symm
  have ne (z) (hz : z ∈ closedBall c r) : s.eval z ≠ 0 := by
    simp only [s, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
      hout j (Finset.mem_erase.mp hj).1 (h ▸ hz)
  refine ⟨hi,fun z => p.eval z / s.eval z,p.differentiableOn.div s.differentiableOn ne,?_,?_⟩
  · rw [he, derivative_mul]; simp
  · intro z _
    dsimp only
    rw [he, eval_mul, eval_sub, eval_X, eval_C, div_div, mul_comm (s.eval z)]

private lemma separate {L : Fin d → ℂ} (hL : Function.Injective L) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧
     ∀ i j z, z ∈ closedBall (L i) r → z ∈ closedBall (L j) r → i = j := by
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  refine Eventually.and self_mem_nhdsWithin (Eventually.and
    (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num))) ?_)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  obtain rfl|h := eq_or_ne i j
  · simp
  have : 0 < dist (L i) (L j) / 2 := half_pos (dist_pos.mpr (hL.ne h))
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [gt_mem_nhds this] with r hr z h1 h2
  exact False.elim (by
    rw [mem_closedBall] at h1 h2
    linarith [dist_triangle_left (L i) (L j) z])

lemma Signal.residues {m : Fin d → ℂ} {l : ℕ → Fin d → ℂ} {Y : ℕ → ℕ → ℂ}
    {h : ℕ → ℝ} (H : Signal m l Y h) :
    ∀ᶠ b in atTop, ∃ w : Fin d → ℂ, Function.Injective w ∧ ∀ i,
      (botPoly d (Y b)).eval (w i) = 0 ∧ ‖w i - l b i‖ ≤ loss b (h b) 12 ∧
      ‖(topPoly d (Y b)).eval (w i) / (derivative (botPoly d (Y b))).eval (w i) - m i‖
        ≤ loss b (h b) 11 := by
  obtain ⟨L,hL,hl⟩ := H.track
  obtain ⟨r,r0,r1,sep⟩ := separate hL
  have avoid i : ∀ z ∈ sphere (L i) r, ∀ j, z ≠ L j := by
    rintro _ hz j rfl
    obtain rfl := sep _ _ _ (sphere_subset_closedBall hz) (mem_closedBall_self r0.le)
    simp [r0.ne] at hz
  have mass i := norm_pos_iff.mpr (H.nz i)
  filter_upwards [eventually_all.mpr fun i =>
      H.accuracy hl (isCompact_sphere _ _) (avoid i),
    eventually_all.mpr fun i =>
      (tendsto_pi_nhds.mp hl i).eventually (ball_mem_nhds _ r0),
    eventually_all.mpr fun i => (loss_tendsto H.pace 11).eventually (gt_mem_nhds (mass i)),
    eventually_all.mpr fun i => grows ‖m i‖⁻¹] with b app loc nz big
  have pole i : One (L i) r (principal m (l b)) (l b i) (m i) :=
    exact_one (loc i) fun j hj hz => hj (sep _ _ _ (ball_subset_closedBall (loc j)) hz)
  have approx i z hz := (app i z hz).2
  have root i : ∃ z ∈ ball (L i) r, (botPoly d (Y b)).eval z = 0 := by
    by_contra! bad
    have dz : DifferentiableOn ℂ (fit d (Y b)) (closedBall (L i) r) := by
      refine Polynomial.differentiableOn _ |>.div (Polynomial.differentiableOn _) ?_
      intro z hz
      rcases (mem_closedBall.mp hz).lt_or_eq with lt | eq
      · exact bad z lt
      · exact (app i z eq).1
    have err := mass_error (One.zero dz (loc i)) (pole i) r1 loss_nonneg (approx i)
    rw [zero_sub, norm_neg] at err
    exact err.not_gt (nz i)
  choose w hw he using root
  have inj : Function.Injective w :=
    fun {i j} e => sep i j _ (ball_subset_closedBall (hw i))
      (e.symm ▸ ball_subset_closedBall (hw j))
  have full := full_roots (botPoly_monic _ _) (botPoly_degree _ _) inj he
  refine ⟨w,inj,fun i => ⟨he i,?_⟩⟩
  have fit1 := fitted_one (p := topPoly d (Y b)) full (hw i)
    fun j hj hz => hj (sep _ _ _ (ball_subset_closedBall (hw j)) hz)
  refine ⟨?_,mass_error fit1 (pole i) r1 loss_nonneg (approx i)⟩
  have e := pole_error fit1 (pole i) r1 loss_nonneg (approx i)
  rw [← le_div_iff₀ (mass i), div_eq_inv_mul] at e
  exact e.trans (loss_step (big i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout
