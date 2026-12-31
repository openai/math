module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Tail
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Calibrated scalar classes

Here we package the scalar calculus for use with polynomial Hamiltonians:
unitless coefficients, pure base Hamiltonians, and linear calibration
conditions on the latter. The Poisson bracket with a pure Hamiltonian
respects both classes, adding the exponents with a further gain of 0.1.
In particular the bracket of two calibrated base Hamiltonians has
calibration zero.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
open Filter Asymptotics
open AGerm

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}
  {J : ι → Type} [∀ i, Fintype (J i)]
  {D : Dim} {M : Model D l} {p q : ℝ} {r v : ι → ℝ}

/-! ## Unitless coefficients -/

private theorem bounded {r : ι → ℝ} (M : Model D l) (h : r =O[l] (1 : ι → ℝ)) :
    r =O[l] M.w 0 :=
  M.w_zero ▸ h

namespace Unitless

variable {f g : NGerm D l ℝ}

theorem mono (h : M.Unitless p f) (hp : p ≤ q) : M.Unitless q f := by
  obtain ⟨_, _, h⟩ := h
  exact (h.coeff_mono hp).unitless

theorem zero : M.Unitless p 0 := ⟨_, _, Info.zero⟩

theorem add (h : M.Unitless p f) (k : M.Unitless p g) : M.Unitless p (f + g) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, k⟩ := k
  exact ⟨_, _, h.add k⟩

theorem neg (h : M.Unitless p f) : M.Unitless p (-f) := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, h.neg⟩

theorem sub (h : M.Unitless p f) (k : M.Unitless p g) : M.Unitless p (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem scale (h : M.Unitless p f) (hr : r =O[l] M.w q) :
    M.Unitless (p + q) (const r * f) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.coeff_scale hr).unitless

theorem scale_bdd (h : M.Unitless p f) (hr : r =O[l] (1 : ι → ℝ)) :
    M.Unitless p (const r * f) :=
  (h.scale (bounded M hr)).mono (add_zero p).le

theorem const_smul (h : M.Unitless p f) (c : ℝ) : M.Unitless p (c • f) := by
  rw [Algebra.smul_def, ← const_const]
  exact h.scale_bdd (isBigO_const_one ..)

theorem rat_smul (h : M.Unitless p f) (c : ℚ) : M.Unitless p (c • f) := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact h.const_smul _

theorem sum {A : Type} {s : Finset A} {F : A → NGerm D l ℝ}
    (h : ∀ i ∈ s, M.Unitless p (F i)) : M.Unitless p (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem reidx (h : M.Unitless p f) (e : Tendsto ρ u l) : (M.reindex e).Unitless p (f.reidx e) := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, h.reidx e⟩

theorem aggregate {F : NGerm D (widen l J) ℝ} (h : (M.wide J).Unitless p F)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] M.w q) :
    M.Unitless (p + q) (F.aggregate J v) := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, (h.aggregate hv).mono le_rfl (by est) (by est)⟩

theorem aggregate_bdd {F : NGerm D (widen l J) ℝ} (h : (M.wide J).Unitless p F)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] (1 : ι → ℝ)) :
    M.Unitless p (F.aggregate J v) :=
  (h.aggregate (bounded M hv)).mono (add_zero p).le

theorem est (h : M.Unitless p f) : Est M.scale p f := by
  obtain ⟨_, _, h⟩ := h
  exact h.est (by est)

theorem invariant (h : M.Unitless p f) : NB.Invariant 0 f := by
  obtain ⟨_, _, h⟩ := h
  exact h.invariant

theorem of_lift {a : AlphaGerm l ℝ} (h : Est M.scale p a) :
    M.Unitless p (NB.lift D a) := (CoeffInfo.of_lift h).unitless

theorem one : M.Unitless 0 1 := by
  rw [← (NB.lift D).map_one]
  exact of_lift .one

theorem const (hr : r =O[l] M.w p) : M.Unitless p (AGerm.const r) := by
  rw [← lift_const]
  exact of_lift (.const hr)

theorem mul (h : M.Unitless p f) (k : M.Unitless q g) :
    M.Unitless (p + q) (f * g) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, k⟩ := k
  exact ⟨_, _, h.mul k (by est) (by est) (by est) (by est) (by est)⟩

theorem pb_pure (h : M.Unitless p f) (k : M.Pure q g) :
    M.Unitless (p + q - 0.1) (M.tensor.pb f g) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, k⟩ := k
  exact (h.pb_base k).unitless

theorem to_pure (h : M.Unitless p f) : M.Pure (p - 0.005) (M.s.val ^ 2 * f) := by
  obtain ⟨_, _, h⟩ := h
  unfold Pure BaseInfo
  rw [M.s_sq, mul_assoc, renorm, mul_comm]
  exact ⟨_, _, (h.mul_lift M.est_action (e := p - 0.005 - 0.99) (by est) (by est)).mono
    (by est) le_rfl (by est)⟩

end Unitless

/-- Unitless classification after dividing by action when there's no comparison part. -/
theorem Info.offset {d a : ℝ} {f : NGerm D l ℝ} {b}
    (h : M.Info p d a (M.valid.scInv * f) 0 b) (ha : a + 2.0001 ≤ q + 1.975) :
    M.Unitless q (M.s⁻¹.val ^ 2 * f) := by
  rw [s_inv_sq, mul_right_comm]
  exact ⟨_, _, (h.tidal_mul M.est_action_inv (r := q) (e := q + 1.001)).mono le_rfl le_rfl ha⟩

/-! ## Pure base Hamiltonians -/

namespace Pure

variable {f g : NGerm D l ℝ}

theorem mono (h : M.Pure p f) (hp : p ≤ q) : M.Pure q f := by
  obtain ⟨_, _, h⟩ := h
  exact (h.mono hp).pure

theorem zero : M.Pure p 0 := BaseInfo.zero.pure

theorem add (h : M.Pure p f) (k : M.Pure p g) : M.Pure p (f + g) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, k⟩ := k
  exact (h.add k).pure

theorem neg (h : M.Pure p f) : M.Pure p (-f) := by
  obtain ⟨_, _, h⟩ := h
  unfold Pure BaseInfo
  rw [mul_neg]
  exact ⟨_, _, h.neg⟩

theorem sub (h : M.Pure p f) (k : M.Pure p g) : M.Pure p (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem scale (h : M.Pure p f) (hr : r =O[l] M.w q) :
    M.Pure (p + q) (const r * f) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.base_scale hr).pure

theorem rat_smul (h : M.Pure p f) (c : ℚ) : M.Pure p (c • f) := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, Algebra.smul_def, ← const_const]
  exact (h.scale (bounded M (isBigO_const_one ..))).mono (add_zero p).le

theorem reidx (h : M.Pure p f) (e : Tendsto ρ u l) : (M.reindex e).Pure p (f.reidx e) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.base_reidx e).pure

theorem aggregate {F : NGerm D (widen l J) ℝ} (h : (M.wide J).Pure p F)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] M.w q) :
    M.Pure (p + q) (F.aggregate J v) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.base_aggregate hv).pure

theorem est (h : M.Pure p f) : Est M.scale p f := by
  obtain ⟨_, _, h⟩ := h
  rw [← M.denorm f]
  exact ((M.valid.gest_sc.est _).mul (h.est (by est))).mono (zero_add _).le

theorem invariant (h : M.Pure p f) : NB.Invariant 2 f := by
  obtain ⟨_, _, h⟩ := h
  exact h.invariant_base

theorem pb (h : M.Pure p f) (k : M.Pure q g) :
    M.Pure (p + q - 0.1) (M.tensor.pb f g) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, k⟩ := k
  exact (h.pb k).pure.mono (by est)

theorem pb_unitless (h : M.Pure p f) (k : M.Unitless q g) :
    M.Unitless (p + q - 0.1) (M.tensor.pb f g) := by
  rw [Tensor.pb_skew, add_comm p]
  exact (k.pb_pure h).neg

end Pure

/-! ### Estimate of the field -/

section
variable {f : NGerm D l ℝ} {g : AlphaGerm l ℝ} {b : ℕ → AlphaGerm l ℂ}

private theorem BaseInfo.duration_est (h : M.BaseInfo p f g b) :
    Est M.scale p (M.duration g) :=
  ((M.est_j.mul h.delta).mono (by est)).sub h.cmp
private theorem BaseInfo.decompose (h : M.BaseInfo p f g b) :
    ∃ R : NGerm D l D.NB, Est M.scale (p - 10) R ∧ M.tensor.ham f =
      NB.lift D (M.valid.delta g) • NB.yaw + (NB.q : NGerm D l ℝ) • R := by
  obtain ⟨t, ht, eq⟩ := h.diff
  let e := M.valid.sc * (NB.q ^ 2 * t)
  have he : Est M.scale (p - 22) e :=
    ((M.valid.gest_sc.est _).mul (((NB.gest_q.est _).pow _).mul ht)).mono (by rw [zero_mul]; est)
  have dec : f = M.valid.sc * NB.lift D g + NB.q * e := by
    unfold e
    rw [mul_left_comm NB.q, ← mul_assoc NB.q, ← pow_succ',
      ← eq, ← mul_add, add_sub_cancel, denorm]
  rw [dec, map_add, M.ham_lift, Tensor.ham_mul, M.valid.ham_q, smul_zero, add_zero, add_assoc,
    NBScale.Valid.lam, mul_comm (const _), mul_assoc, mul_smul, ← smul_add]
  have hd := (Est.const M.dq_upper).mul (h.duration_est.lift D)
  exact ⟨_, ((hd.smul (M.valid.gest_propField.est _)).mono (by est)).add
    ((M.est_tensor.ham he).mono (by est)), rfl⟩

end

namespace Pure

variable {f : NGerm D l ℝ}

theorem ham (h : M.Pure p f) : Est M.scale (p - 0.99) (M.tensor.ham f) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, hR, eq⟩ := h.decompose
  rw [eq]
  exact (((h.delta.lift D).smul (NB.gest_yaw.est _)).mono (by est)).add
    (((NB.gest_q.est _).smul hR).mono (by est))

theorem ham_at_zero (h : M.Pure p f) :
    ∀ᶠ z in (ADom.local l D.nbDom).filter, z.2.q = 0 →
      ∃ c : ℝ, (M.tensor.ham f).rep z.1 z.2 = c • z.2.yawField := by
  obtain ⟨g, _, h⟩ := h
  obtain ⟨R, _, eq⟩ := h.decompose
  rw [eq]
  let c := NB.lift D (M.valid.delta g)
  have rep := ((c.rep_ok.smul NB.yaw_rep).add (NB.q_rep.smul R.rep_ok)).rep_eq
  filter_upwards [rep] with z hz hq
  rw [hz, hq, zero_smul, add_zero]
  exact ⟨_, rfl⟩

end Pure

/-! ## Thin bracket rules

In the offset algebra we also need the thin bracket with an action
factor and the bracket with the logarithm of the offset scale.
-/

section

variable {R : Type} [CommRing R] [Algebra ℝ R] [Poisson R] (s : Rˣ)
open PolyHam

private theorem thin_eq (f : R) :
    thin s f = (1 / 2 : ℝ) • pb f (s.val ^ 2) := by
  rw [thin, logPb, sq, mul_assoc, ← mul_assoc s.val s⁻¹.val, s.mul_inv, one_mul,
    Poisson.pb_mul, mul_comm (pb ..), ← two_smul ℝ, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by est, one_smul]

private theorem logPb_eq (f : R) :
    logPb s f = (1 / 2 : ℝ) • (s⁻¹.val ^ 2 * pb f (s.val ^ 2)) := by
  rw [← mul_smul_comm, ← thin_eq, thin, ← mul_assoc, ← mul_pow, s.inv_mul, one_pow, one_mul]

end

private theorem action_pure (M : Model D l) : M.Pure (-0.005) (M.s.val ^ 2) := by
  have h := (Unitless.one (M := M)).to_pure
  rwa [mul_one, zero_sub] at h

namespace Unitless

variable {f g : NGerm D l ℝ}

private theorem pb_action (h : M.Unitless p f) :
    M.Unitless (p - 0.1) (M.tensor.pb f (M.s.val ^ 2)) :=
  (h.pb_pure M.action_pure).mono (by est)

theorem thin (h : M.Unitless p f) :
    letI := M.tensor.poisson
    M.Unitless (p - 0.1) (PolyHam.thin M.s f) := by
  let := M.tensor.poisson
  rw [thin_eq]
  exact h.pb_action.const_smul _

theorem thinPb (h : M.Unitless p f) (k : M.Unitless q g) :
    letI := M.tensor.poisson
    M.Unitless (p + q - 0.1) (PolyHam.thinPb M.s f g) := by
  change M.Unitless _ (M.s.val ^ 2 * M.tensor.pb f g)
  rw [← add_sub_cancel_left (M.tensor.pb f (M.s.val ^ 2) * g) (M.s.val ^ 2 * _),
    ← Tensor.pb_mul]
  exact ((h.pb_pure k.to_pure).mono (by est)).sub ((h.pb_action.mul k).mono (by est))

end Unitless

namespace Pure

variable {f : NGerm D l ℝ}

theorem logPb (h : M.Pure p f) :
    letI := M.tensor.poisson
    M.Unitless (p - 0.1) (PolyHam.logPb M.s f) := by
  let := M.tensor.poisson
  rw [logPb_eq]
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, k⟩ := M.action_pure
  exact ((h.pb k).offset (q := p - 0.1) (by est)).const_smul _

end Pure

/-! ## Linear calibration -/

namespace Pure

variable {f : NGerm D l ℝ}

/-- A power saving suffices for zero calibration. -/
theorem calibrated (h : M.Pure p f) (hp : p < 0) : M.Calibrated 0 f := by
  obtain ⟨g, b, h⟩ := h
  refine ⟨g, b, h.mono (by est [hp]), ?_, ?_, fun hm => ?_⟩
  · rw [zero_mul, const_zero, sub_zero]
    exact Close.of_small h.delta (M.little (show p - 0.99 < -0.99 by est [hp]))
  · rw [zero_mul, const_zero, sub_zero]
    have ho : M.w p =o[l] 1 := M.w_zero ▸ M.little hp
    exact Close.of_small h.duration_est (ho.trans_isBigO M.omega_lower)
  · rw [zero_smul, const_zero, sub_zero]
    have ho : M.w p =o[l] 1 := M.w_zero ▸ M.little hp
    exact Close.of_small (h.amp hm) (ho.trans_isBigO (M.moment_lower hm).norm_right)

end Pure

namespace Aligned

variable {c d c' d' : ι → ℝ} {f g : NGerm D l ℝ}

theorem pure (h : M.Aligned c d f) : M.Pure 0.0001 f := by
  obtain ⟨_, _, h, _⟩ := h
  exact h.pure

theorem zero : M.Aligned 0 0 0 := Pure.zero.calibrated (show (-1 : ℝ) < 0 by est)

theorem congr (h : M.Aligned c d f) (ec : c =ᶠ[l] c') (ed : d =ᶠ[l] d') :
    M.Aligned c' d' f := by
  obtain ⟨_, _, h, k⟩ := h
  refine ⟨_, _, h, ?_, ?_, fun hm => ?_⟩
  · rw [← const_congr (ec.mul .rfl)]
    exact k.yaw
  · rw [← const_congr (ec.mul .rfl)]
    exact k.clock
  · have e (w : ι → ℂ) : d • w =ᶠ[l] d' • w := ed.smul .rfl
    rw [← const_congr (e _)]
    exact k.moment hm

private theorem duration_add (M : Model D l) (a b : AlphaGerm l ℝ) :
    M.duration (a + b) = M.duration a + M.duration b := by
  rw [duration, map_add, mul_add, add_sub_add_comm]
  rfl

theorem add (h : M.Aligned c d f) (k : M.Aligned c' d' g) :
    M.Aligned (c + c') (d + d') (f + g) := by
  obtain ⟨_, _, h, hh⟩ := h
  obtain ⟨_, _, k, kk⟩ := k
  refine ⟨_, _, h.add k, ?_, ?_, fun hm => ?_⟩
  · rw [map_add, add_mul, const_add, add_sub_add_comm]
    exact hh.yaw.add kk.yaw
  · rw [duration_add, add_mul, const_add, add_sub_add_comm]
    exact hh.clock.add kk.clock
  · rw [Pi.add_apply, add_smul, const_add, add_sub_add_comm]
    exact (hh.moment hm).add (kk.moment hm)

theorem sum {A : Type} {s : Finset A} {b e : A → ι → ℝ} {F : A → NGerm D l ℝ}
    (h : ∀ i ∈ s, M.Aligned (b i) (e i) (F i)) :
    M.Aligned (∑ i ∈ s, b i) (∑ i ∈ s, e i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (M := M))
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem duration_scale (M : Model D l) (a : AlphaGerm l ℝ) :
    M.duration (const r * a) = const r * M.duration a := by
  rw [duration, delta_scale, mul_left_comm, duration, mul_sub]

theorem scale (h : M.Aligned c d f) (hr : r =O[l] (1 : ι → ℝ)) :
    M.Aligned (r * c) (r * d) (const r * f) := by
  obtain ⟨_, _, h, k⟩ := h
  refine ⟨_, _, (h.base_scale (bounded M hr)).mono (add_zero _).le, ?_, ?_, fun hm => ?_⟩
  · rw [delta_scale, mul_assoc, const_mul, ← mul_sub]
    exact k.yaw.scale hr
  · rw [duration_scale, mul_assoc, const_mul, ← mul_sub]
    exact k.clock.scale hr
  · rw [mul_smul, const_smul, ← smul_sub]
    exact (k.moment hm).scale hr

private theorem reidx_j (M : Model D l) (e : Tendsto ρ u l) :
    M.valid.j.reidx e = (M.reindex e).valid.j :=
  (M.valid.j_rep.reidx e).eq' (M.reindex e).valid.j_rep

private theorem duration_reidx (M : Model D l) (a : AlphaGerm l ℝ) (e : Tendsto ρ u l) :
    (M.duration a).reidx e = (M.reindex e).duration (a.reidx e) := by
  rw [duration, reidx_sub, reidx_mul, reidx_j, reidx_delta]
  rfl

theorem reidx (h : M.Aligned c d f) (e : Tendsto ρ u l) :
    (M.reindex e).Aligned (c ∘ ρ) (d ∘ ρ) (f.reidx e) := by
  obtain ⟨_, _, h, k⟩ := h
  refine ⟨_, _, h.base_reidx e, ?_, ?_, fun hm => ?_⟩
  · have t := k.yaw.reidx e
    rw [reidx_sub, reidx_delta, reidx_const] at t
    exact t
  · have t := k.clock.reidx e
    rw [reidx_sub, duration_reidx, reidx_const] at t
    exact t
  · have t := (k.moment hm).reidx e
    rw [reidx_sub, reidx_const] at t
    exact t

private theorem duration_aggregate (M : Model D l) (a : AlphaGerm (widen l J) ℝ) :
    ((M.wide J).duration a).aggregate J v = M.duration (a.aggregate J v) := by
  rw [duration, aggregate_sub, duration, ← aggregate_delta, ← aggregate_mul_right, reidx_j]
  rfl

private theorem close_aggregate {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : AlphaGerm (widen l J) W} {w : ι → ℝ}
    (c : (Σ i, J i) → ℝ) (t : ι → W)
    (h : Close (w ∘ Sigma.fst) (a - const (c • (t ∘ Sigma.fst))))
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] (1 : ι → ℝ)) :
    Close w (a.aggregate J v - const ((fun i => v i * ∑ j, c ⟨i, j⟩) • t)) := by
  have eq : (fun i => v i • ∑ j : J i, (c • (t ∘ Sigma.fst) : (Σ i, J i) → W) ⟨i, j⟩) =
      (fun i => v i * ∑ j, c ⟨i, j⟩) • t := by
    funext i
    change v i • ∑ j, c ⟨i, j⟩ • t i = (v i * _) • t i
    rw [← Finset.sum_smul, mul_smul]
  rw [← eq, ← aggregate_const, ← aggregate_sub]
  exact h.aggregate hv

theorem aggregate {b e : (Σ i, J i) → ℝ} {F : NGerm D (widen l J) ℝ}
    (h : (M.wide J).Aligned b e F)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] (1 : ι → ℝ)) :
    M.Aligned (fun i => v i * ∑ j, b ⟨i, j⟩) (fun i => v i * ∑ j, e ⟨i, j⟩)
      (F.aggregate J v) := by
  obtain ⟨_, _, h, k⟩ := h
  refine ⟨_, _, (h.base_aggregate (bounded M hv)).mono (add_zero _).le, ?_, ?_, fun hm => ?_⟩
  · rw [← aggregate_delta]
    exact close_aggregate b M.sigma k.yaw hv
  · rw [← duration_aggregate]
    exact close_aggregate b M.omega k.clock hv
  · exact close_aggregate e (M.moment _) (k.moment hm) hv

end Aligned

/-!
## Inverting a unitless coefficient

For inverting a coefficient near one (such as the cubic correction in
§CH), a geometric series about its *comparison* gives the classification
of the inverse. We retain the remainder, but it is fully eligible as a
high tail.
-/

private theorem inv_invariant {u : (NGerm D l ℝ)ˣ} (h : NB.Invariant 0 u.val) :
    NB.Invariant 0 u⁻¹.val := by
  have hm := ((u.val.rep_ok.mul u⁻¹.val.rep_ok).iff AGerm.one_rep).mp u.val_inv
  filter_upwards [h, NB.twin1.eventually hm, NB.twin2.eventually hm]
    with z hz h1 h2 g hd he
  rw [hz g hd he, zpow_zero, one_smul] at h2
  rw [zpow_zero, one_smul]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)

variable {d e g t : NGerm D l ℝ}

private theorem unit_pow (h : M.Unitless 0 d) (n : ℕ) : M.Unitless 0 (d ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih =>
      rw [pow_succ]
      exact (ih.mul h).mono (add_zero 0).le

private theorem high
    (hd : M.Unitless 0 d) (eq : d = NB.q * t) (ht : Est M.scale (-20) t)
    (hg : Est M.scale 0 g) (hi : NB.Invariant 0 g) :
    M.Unitless 0 (d ^ (D.maxMoment + 3) * g) := by
  have z : M.CoeffInfo 0 0 0 0 := Info.zero
  have inv := (unit_pow hd (D.maxMoment + 3)).invariant.mul hi
  rw [add_zero] at inv
  refine ⟨0, 0, inv, z.cmp, z.delta, z.amp, ?_⟩
  intro m _
  rw [map_zero, sub_zero, edge, Pi.zero_apply, map_zero, mul_zero, mul_zero, sub_zero,
    eq, mul_pow, mul_assoc, map_mul, map_pow]
  exact Tail.high (((ht.pow _).mul hg).ofReal.mono
    (by rw [Nat.cast_add, Nat.cast_ofNat]; est [Nat.cast_nonneg (α := ℝ) D.maxMoment]))

private theorem solve
    (he : M.Unitless 0 e)
    (hd : M.Unitless 0 d) (eq : d = NB.q * t) (ht : Est M.scale (-20) t)
    (hg : Est M.scale 0 g) (hi : NB.Invariant 0 g)
    (step : g = e + d * g) :
    M.Unitless 0 g := by
  have rem (n : ℕ) (hn : n ≤ D.maxMoment + 3) : M.Unitless 0 (d ^ n * g) := by
    induction hn using Nat.decreasingInduction with
    | self => exact high hd eq ht hg hi
    | of_succ _ _ ih =>
        rw [step, mul_add, ← mul_assoc, ← pow_succ]
        exact (((unit_pow hd _).mul he).mono (add_zero 0).le).add ih
  simpa only [pow_zero, one_mul] using rem 0 (Nat.zero_le _)

/-- Near one, the inverse is unitless too. -/
theorem Unitless.unit_near_one {f : NGerm D l ℝ}
    (h : M.Unitless p (f - 1)) (hp : p < 0) :
    ∃ v : (NGerm D l ℝ)ˣ, v.val = f ∧ M.Unitless 0 v⁻¹.val := by
  obtain ⟨v, rfl, hv⟩ := h.est.unit_near_one hp
  refine ⟨v, rfl, ?_⟩
  have hf : M.Unitless 0 v.val := sub_add_cancel v.val 1 ▸ (h.mono hp.le).add .one
  obtain ⟨a, b, hab⟩ := h
  have ha : Est M.scale p (a + 1 - 1) := (add_sub_cancel_right a 1).symm ▸ hab.cmp
  obtain ⟨u, hu, hu'⟩ := ha.unit_near_one hp
  let e := NB.lift D u⁻¹.val
  have he : M.Unitless 0 e := Unitless.of_lift hu'
  let d := 1 - v.val * e
  have hd : M.Unitless 0 d := Unitless.one.sub ((hf.mul he).mono (zero_add _).le)
  obtain ⟨t, ht, ht'⟩ := hab.diff
  have diff : v.val - NB.lift D u.val = NB.q ^ 3 * t := by
    rw [hu, map_add, map_one, add_comm _ 1, ← sub_sub]
    exact ht'
  have one : NB.lift D u.val * e = 1 := by
    unfold e
    rw [← map_mul, u.mul_inv, map_one]
  have eq : d = NB.q * -(NB.q ^ 2 * t * e) := by
    unfold d
    rw [← one, ← sub_mul, ← neg_sub, diff, neg_mul,
      mul_neg, ← mul_assoc, ← mul_assoc, ← pow_succ']
  refine solve he hd eq ?_ hv (inv_invariant hf.invariant) ?_
  · have hq := (NB.gest_q (D := D)).est M.scale
    exact ((((hq.pow _).mul ht).mul he.est).neg).mono (by rw [zero_mul]; est [hp])
  · unfold d
    rw [sub_mul, mul_right_comm, v.mul_inv, one_mul, one_mul, add_sub_cancel]

end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model

open Filter Asymptotics

variable {D : Dim} {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}

variable (M : Model D l)

/-! ## Translation marker -/

theorem marker_rep (z : D.Z) :
    (marker M z).Rep (fun i x => Pairs.bracket (M.V i x.alpha) z) := by
  apply AGerm.safe_rep
  refine .of_forall fun w => ?_
  exact (((Pairs.bracket.flip z).toContinuousLinearMap.comp (M.V w.1)).comp
    (NB.projAlpha D)).analyticAt _

theorem reidx_marker (e : Tendsto ρ u l) (z : D.Z) :
    (marker M z).reidx e = marker (M.reindex e) z :=
  ((marker_rep M z).reidx e).eq' (marker_rep ..)

theorem marker_zero : marker M 0 = 0 :=
  (marker_rep ..).eq AGerm.zero_rep (.of_forall fun _ => map_zero _)

theorem marker_add (z y : D.Z) :
    marker M (z + y) = marker M z + marker M y :=
  (marker_rep ..).eq ((marker_rep ..).add (marker_rep ..)) (.of_forall fun _ => map_add ..)

theorem marker_smul (c : ℝ) (z : D.Z) :
    marker M (c • z) = c • marker M z :=
  (marker_rep ..).eq ((marker_rep ..).const_smul _) (.of_forall fun _ => map_smul ..)

/-- Column formula, with sign as in `component`. -/
theorem marker_basis (a : Axis D.d) :
    marker M (Pi.single a 1) = (a.sign : ℝ) • NB.lift D (M.probe a.swap) := by
  refine (marker_rep ..).eq
    (((M.probe_rep _).pull NB.alpha_rep NB.alpha_into).const_smul _) (.of_forall fun w => ?_)
  change Pairs.bracket _ _ = _ * M.V _ _ _
  cases a <;> simp [Pairs.bracket_apply, Pairs.pq_apply, Pi.single_apply, Axis.sign]

theorem marker_eq_sum (z : D.Z) :
    marker M z = ∑ a, z a • marker M (Pi.single a 1) := by
  let φ : D.Z →ₗ[ℝ] NGerm D l ℝ :=
    ⟨⟨marker M, marker_add M⟩, marker_smul M⟩
  change φ z = ∑ a, z a • φ _
  simp_rw [← map_smul, ← map_sum]
  congr 1
  funext a
  simp [Pi.single_apply]

theorem unitless_marker (z : D.Z) :
    M.Unitless (-0.001) (marker M z) := by
  rw [marker_eq_sum]
  refine .sum fun a _ => ?_
  rw [marker_basis]
  exact .const_smul (.const_smul (.of_lift (M.est_probe _)) _) _

/-! ## Quality -/

variable {M}

namespace Quality

open AGerm (const)

variable {c d c' d' r : ι → ℝ} {f g : D.Z → NGerm D l ℝ}

theorem reindex (h : Quality M c d f) (e : Tendsto ρ u l) :
    Quality (M.reindex e) (c ∘ ρ) (d ∘ ρ) (fun z => (f z).reidx e) where
  base := h.base.reidx e
  offset z := by
    simpa only [AGerm.reidx_sub, AGerm.reidx_mul, AGerm.reidx_pow,
      M.reidx_s_inv, AGerm.reidx_const, reidx_marker] using (h.offset z).reidx e

theorem congr (h : Quality M c d f) (ec : c =ᶠ[l] c') (ed : d =ᶠ[l] d') :
    Quality M c' d' f where
  base := h.base.congr ec ed
  offset z := by
    rw [← AGerm.const_congr ec]
    exact h.offset z

theorem zero : Quality M 0 0 0 where
  base := .zero
  offset z := by
    simp only [Pi.zero_apply, AGerm.const_zero, sub_self, mul_zero, zero_mul]
    exact .zero

theorem add (h : Quality M c d f) (h' : Quality M c' d' g) :
    Quality M (c + c') (d + d') (f + g) where
  base := h.base.add h'.base
  offset z := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, mul_add, AGerm.const_add,
      add_mul, add_sub_add_comm]
    exact (h.offset z).add (h'.offset z)

theorem sum {A : Type*} {s : Finset A} {a b : A → ι → ℝ} {F : A → D.Z → NGerm D l ℝ}
    (h : ∀ i ∈ s, Quality M (a i) (b i) (F i)) :
    Quality M (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem scale (h : Quality M c d f) (hr : r =O[l] (1 : ι → ℝ)) :
    Quality M (r * c) (r * d) (fun z => const r * f z) where
  base := h.base.scale hr
  offset z := by
    rw [← mul_sub, mul_left_comm, AGerm.const_mul, mul_assoc (const r), ← mul_sub]
    exact (h.offset z).scale_bdd hr

theorem const_smul (h : Quality M c d f) (k : ℝ) :
    Quality M (k • c) (k • d) (k • f) := by
  have h' := h.scale (isBigO_const_one ℝ k l)
  simp only [AGerm.const_const, ← Algebra.smul_def] at h'
  exact h'

theorem aggregate {J : ι → Type} [∀ i, Fintype (J i)]
    {g : D.Z → NGerm D (widen l J) ℝ} {c d}
    (h : Quality (M.wide J) c d g) {v : ι → ℝ}
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] (1 : ι → ℝ)) :
    Quality M (fun i => v i * ∑ j, c ⟨i, j⟩) (fun i => v i * ∑ j, d ⟨i, j⟩)
      (fun z => (g z).aggregate J v) where
  base := h.base.aggregate hv
  offset z := by
    have hu := (h.offset z).aggregate_bdd hv
    rw [AGerm.aggregate_sub, Model.wide, ← M.reidx_s_inv, ← AGerm.reidx_pow,
      ← reidx_marker, AGerm.aggregate_mul_right, AGerm.aggregate_sub,
      AGerm.aggregate_mul_left, AGerm.aggregate_const] at hu
    exact hu

end Quality

end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
