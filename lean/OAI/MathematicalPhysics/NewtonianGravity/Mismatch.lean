module

public import OAI.MathematicalPhysics.NewtonianGravity.BasisLeg
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Winding regularity and middle-section mismatch

Paper I §B.4. Winding is duration divided by the period dictated by the
energy balance at departure (equivalently at arrival). Reversal, scaling,
openness of regularity, derivative in duration and the twist condition.

The nondegeneracy is used when solving for a match between the two half-flights.

At fixed sticking data on the departure side, compare predictions from
both sides for the state at an intermediate winding. At an exact solution
the derivative of this mismatch in

* departure split speed,
* sticking data on the arrival side,
* arrival split speed

is bijective as soon as we have positive binding and the twist condition.
We work at the arrival section after an invertible free transport — then it
suffices to see that the contact is transverse as a function of departure
split speed. The relevant derivative is a rank ≤ 1 perturbation of a scalar
multiple of the identity.

Here speeds are relative **velocities**. Times are in common units, arrival
velocities not reversed, as in `LegDefs`.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open scoped RealInnerProductSpace FastNormed FastBox Topology
open Filter Y

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
  {n : WithTop ℕ∞}

local notation:50 "C " f:51 => ContDiffAt ℝ n f x

/-! ### Period -/

lemma cd_period {k e : P → ℝ} (hk : C k) (he : C e) (he' : e x < 0) :
    C (fun y => Kepler.period (k y) (e y)) := by
  simp only [Kepler.period_eq]
  have h : 0 < -2 * e x := by est [he']
  exact (contDiffAt_const.mul hk).div
    (((contDiffAt_const.mul he).sqrt h.ne').pow 3)
    (pow_ne_zero _ (Real.sqrt_pos.mpr h).ne')

lemma period_scale (k e : ℝ) {b : ℝ} (hb : 0 < b) :
    Kepler.period k (b^2 * e) = Kepler.period k e / b^3 := by
  rw [Kepler.period_eq, Kepler.period_eq, mul_left_comm (-2),
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le, mul_pow, div_mul_eq_div_div_swap]

lemma period_deriv (k : ℝ) {e : ℝ} (he : e < 0) :
    HasDerivAt (Kepler.period k) (-(3/2) * Kepler.period k e / e) e := by
  have h : 0 < -2 * e := by est [he]
  have hq : HasDerivAt (fun r => √(-2 * r)) (√(-2 * e) / (2*e)) e := by
    refine (((hasDerivAt_id' e).const_mul (-2)).sqrt h.ne').congr_deriv ?_
    est [he]
  change HasDerivAt (fun r => Kepler.period k r) _ _
  simp only [Kepler.period_eq]
  refine ((hasDerivAt_const e (2 * Real.pi * k)).fun_div (hq.fun_pow 3)
    (pow_ne_zero 3 (Real.sqrt_pos.mpr h).ne')).congr_deriv ?_
  dsimp
  have h₀ := (Real.sqrt_pos.mpr h).ne'
  field_simp [he.ne, h₀]
  ring

namespace Leg
variable {p d d' : ℕ} (l : Leg p)

/-! ### Time derivative -/

lemma hasDerivAt_endV {t : ℝ} (ht : 0 < t) (y : Y (Fin p) d) :
    HasDerivAt (fun r => l.endV r y) ((-t⁻¹) • l.endV t y) t := by
  simp only [endV_apply]
  refine ((hasDerivAt_inv ht.ne').smul_const _).congr_deriv ?_
  rw [smul_smul, neg_mul, ← sq, inv_pow]

lemma hasDerivAt_splitV (m : Mass (SplitIx p)) {t : ℝ} (ht : 0 < t) (y : Y (Fin p) d) :
    HasDerivAt (fun r => l.splitV m r y) ((-(l.recoil m / t)) • l.endV t y) t := by
  simp only [splitV_apply]
  refine (((l.hasDerivAt_endV ht y).add_const (l.diffVel m y)).const_smul
    (l.recoil m)).congr_deriv ?_
  rw [smul_smul, mul_neg, div_eq_mul_inv]

lemma hasDerivAt_flightK {m : Mass (SplitIx p)} (hm : m.Pos)
    {t : ℝ} (ht : 0 < t) (y : Y (Fin p) d) :
    HasDerivAt (fun r => l.flightK m r y)
      (-(m traveler * ⟪l.splitV m t y, l.endV t y⟫ / t)) t := by
  simp only [l.flightK_src hm]
  refine (((((l.hasDerivAt_splitV m ht y).norm_sq).const_mul
    (red m l.src)).div_const 2).const_add _).congr_deriv ?_
  rw [real_inner_smul_right, ← l.red_mul_recoil hm]
  est

lemma hasDerivAt_winding {m : Mass (SplitIx p)} (hm : m.Pos) {k e t : ℝ} (hk : 0 < k)
    {y : Y (Fin p) d} (ht : 0 < t) (he : e < l.flightK m t y) :
    HasDerivAt (fun r => l.winding m k e r y)
      (l.twist m e t y / (l.flightK m t y - e) / Kepler.period k (e - l.flightK m t y)) t := by
  have h := (period_deriv k (sub_neg.mpr he)).comp t ((l.hasDerivAt_flightK hm ht y).const_sub e)
  have hp := Kepler.period_pos hk (sub_neg.mpr he)
  unfold winding
  refine ((hasDerivAt_id' t).fun_div h hp.ne').congr_deriv ?_
  simp only [Function.comp_apply, twist]
  generalize Kepler.period k (e - l.flightK m t y) = P₀ at *
  rw [← neg_sub (l.flightK m t y) e]
  field_simp [(sub_pos.mpr he).ne']

/-! ### Regularity and changes of frame -/

variable {m : Mass (SplitIx p)} (hm : m.Pos) {k e t : ℝ}
include hm

section
variable (ht : 0 < t)
include ht

lemma twist_reverse (y : Y (Fin p) d) :
    l.reverse.twist m e t (rev (l.transfer m t y)) = l.twist m e t y := by
  rw [twist, l.flightK_reverse hm ht, l.splitV_reverse hm ht, l.endV_reverse hm ht,
    inner_neg_neg, real_inner_comm, twist]

lemma winding_reverse (y : Y (Fin p) d) :
    l.reverse.winding m k e t (rev (l.transfer m t y)) = l.winding m k e t y := by
  rw [winding, l.flightK_reverse hm ht, winding]

end

section
variable {R : V d →L[ℝ] V d'} (hR : ∀ x, ‖R x‖ = ‖x‖)
include hR

lemma twist_act (y : Y (Fin p) d) :
    l.twist m e t (act R y) = l.twist m e t y := by
  have h (x y : V d) : ⟪R x, R y⟫ = ⟪x,y⟫ :=
    LinearIsometry.inner_map_map (show V d →ₗᵢ[ℝ] V d' from ⟨R.toLinearMap, hR⟩) x y
  rw [twist, l.flightK_act hm hR, splitV_act, endV_act, twist, h]

lemma winding_act (y : Y (Fin p) d) :
    l.winding m k e t (act R y) = l.winding m k e t y := by
  rw [winding, l.flightK_act hm hR, winding]
end

section
variable {a b s : ℝ} (h : Gain.Rescale a b t s)
include h

lemma twist_scale (y : Y (Fin p) d) :
    l.twist m (b^2 * e) s (scale a b y) = b^2 * l.twist m e t y := by
  rw [twist, l.flightK_scale hm h, l.splitV_scale m h, l.endV_scale h,
    real_inner_smul_left, real_inner_smul_right, twist]
  est -enrich

lemma winding_scale (y : Y (Fin p) d) :
    l.winding m k (b^2 * e) s (scale a b y) = (a * b^2) * l.winding m k e t y := by
  rw [winding, l.flightK_scale hm h, ← mul_sub, period_scale _ _ h.right_pos, div_div_eq_mul_div,
    pow_succ' b 2, ← mul_assoc, h.eqn, mul_right_comm a t, mul_div_assoc, winding]
end

namespace Regular

variable {l} {y : Y (Fin p) d}

omit hm in
lemma period_pos (r : l.Regular m e t y) (hk : 0 < k) :
    0 < Kepler.period k (e - l.flightK m t y) :=
  Kepler.period_pos hk (sub_neg.mpr r.energy)

omit hm in
lemma winding_pos (r : l.Regular m e t y) (hk : 0 < k) :
    0 < l.winding m k e t y :=
  div_pos r.time_pos (r.period_pos hk)

omit hm in
lemma winding_mul_period (r : l.Regular m e t y) (hk : 0 < k) :
    l.winding m k e t y * Kepler.period k (e - l.flightK m t y) = t :=
  div_mul_cancel₀ _ (r.period_pos hk).ne'

lemma deriv_ne (r : l.Regular m e t y) (hk : 0 < k) :
    deriv (fun t => l.winding m k e t y) t ≠ 0 := by
  rw [(l.hasDerivAt_winding hm hk r.time_pos r.energy).deriv]
  exact div_ne_zero (div_ne_zero r.twist_ne (sub_pos.mpr r.energy).ne') (r.period_pos hk).ne'

lemma reverse (r : l.Regular m e t y) :
    l.reverse.Regular m e t (rev (l.transfer m t y)) where
  time_pos := r.time_pos
  energy := by rw [l.flightK_reverse hm r.time_pos]; exact r.energy
  twist_ne := by rw [l.twist_reverse hm r.time_pos]; exact r.twist_ne

lemma act (r : l.Regular m e t y) {R : V d →L[ℝ] V d'} (hR : ∀ x, ‖R x‖ = ‖x‖) :
    l.Regular m e t (Y.act R y) where
  time_pos := r.time_pos
  energy := by rw [l.flightK_act hm hR]; exact r.energy
  twist_ne := by rw [l.twist_act hm hR]; exact r.twist_ne

lemma scale (r : l.Regular m e t y) {a b s : ℝ} (h : Gain.Rescale a b t s) :
    l.Regular m (b^2 * e) s (Y.scale a b y) where
  time_pos := h.pos r.time_pos
  energy := by
    rw [l.flightK_scale hm h]
    exact mul_lt_mul_of_pos_left r.energy (pow_pos h.right_pos _)
  twist_ne := by
    rw [l.twist_scale hm h]
    exact mul_ne_zero (pow_ne_zero _ h.right_pos.ne') r.twist_ne

lemma reverse_step (r : l.Regular m e t y) {g : Gain} (hg : g.Pos) :
    l.reverse.Regular m (e / g.2^2) (t/g.time) (rev (l.step m g t y)) := by
  rw [step_apply, rev_scale, div_eq_inv_mul e, ← inv_pow]
  exact (r.reverse hm).scale hm (hg.rescale_inv t)

end Regular

lemma winding_reverse_step {g : Gain} (hg : g.Pos) (ht : 0 < t) (y : Y (Fin p) d) :
    l.reverse.winding m k (e/g.2^2) (t/g.time) (rev (l.step m g t y)) =
    l.winding m k e t y / g.ratio := by
  rw [step_apply, rev_scale, div_eq_inv_mul e, ← inv_pow,
    l.reverse.winding_scale hm (hg.rescale_inv t), l.winding_reverse hm ht, Gain.ratio,
    inv_pow, ← mul_inv, div_eq_inv_mul]
end Leg

/-! ### Smooth dependence and openness -/

lemma tendsto_of_cd {A : Type*} {F : Filter A} {f : A → P} (hf : Tendsto f F (𝓝 x))
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (g : P → Q)
    (hg : ContDiffAt ℝ 1 g x) :
    Tendsto (fun a => g (f a)) F (𝓝 (g x)) :=
  hg.continuousAt.tendsto.comp hf

namespace Leg
variable {p d : ℕ} (l : Leg p)

section
variable {m : P → Mass (SplitIx p)} {k e t : P → ℝ} {y : P → Y (Fin p) d}

lemma cd_twist (hm : C m) (he : C e) (ht : C t) (hy : C y)
    (hp : (m x).Pos) (hs : 0 < t x) :
    C (fun z => l.twist (m z) (e z) (t z) (y z)) := by
  unfold twist
  exact ((l.cd_flightK hm ht hy hp hs).sub he).sub
    ((contDiffAt_const.mul (cd_eval hm traveler)).mul
      ((l.cd_splitV hm ht hy hp hs).inner ℝ (l.cd_endV ht hy hs)))

lemma cd_winding (hm : C m) (hk : C k) (he : C e) (ht : C t) (hy : C y)
    (hp : (m x).Pos) (hk' : 0 < k x) (hs : 0 < t x)
    (he' : e x < l.flightK (m x) (t x) (y x)) :
    C (fun z => l.winding (m z) (k z) (e z) (t z) (y z)) := by
  unfold winding
  exact ht.div (cd_period hk (he.sub (l.cd_flightK hm ht hy hp hs)) (sub_neg.mpr he'))
    (Kepler.period_pos hk' (sub_neg.mpr he')).ne'
end

variable {A : Type*} {F : Filter A} {m : A → Mass (SplitIx p)} {e t : A → ℝ}
  {y : A → Y (Fin p) d} {m₀ : Mass (SplitIx p)} {e₀ t₀ : ℝ} {y₀ : Y (Fin p) d}

lemma tendsto_flightK (hm : Tendsto m F (𝓝 m₀)) (ht : Tendsto t F (𝓝 t₀))
    (hy : Tendsto y F (𝓝 y₀)) (hp : m₀.Pos) (hs : 0 < t₀) :
    Tendsto (fun z => l.flightK (m z) (t z) (y z)) F (𝓝 (l.flightK m₀ t₀ y₀)) :=
  tendsto_of_cd (hm.prodMk_nhds (ht.prodMk_nhds hy))
    (fun a => l.flightK a.1 a.2.1 a.2.2)
    (l.cd_flightK contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hp hs)

lemma tendsto_twist (hm : Tendsto m F (𝓝 m₀)) (he : Tendsto e F (𝓝 e₀))
    (ht : Tendsto t F (𝓝 t₀)) (hy : Tendsto y F (𝓝 y₀)) (hp : m₀.Pos) (hs : 0 < t₀) :
    Tendsto (fun z => l.twist (m z) (e z) (t z) (y z)) F (𝓝 (l.twist m₀ e₀ t₀ y₀)) :=
  tendsto_of_cd ((hm.prodMk_nhds he).prodMk_nhds (ht.prodMk_nhds hy))
    (fun a => l.twist a.1.1 a.1.2 a.2.1 a.2.2)
    (l.cd_twist contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd.fst contDiffAt_snd.snd hp hs)

lemma Regular.eventually {l : Leg p} (r : l.Regular m₀ e₀ t₀ y₀) (hp : m₀.Pos)
    (hm : Tendsto m F (𝓝 m₀)) (he : Tendsto e F (𝓝 e₀))
    (ht : Tendsto t F (𝓝 t₀)) (hy : Tendsto y F (𝓝 y₀)) :
    ∀ᶠ z in F, l.Regular (m z) (e z) (t z) (y z) := by
  filter_upwards [ht.eventually (lt_mem_nhds r.time_pos),
    he.eventually_lt (l.tendsto_flightK hm ht hy hp r.time_pos) r.energy,
    (l.tendsto_twist hm he ht hy hp r.time_pos).eventually_ne r.twist_ne]
    with z h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end Leg
end OAI.MathematicalPhysics.NewtonianGravity.One

/-! ## Middle-section mismatch -/

namespace OAI.MathematicalPhysics.NewtonianGravity
open scoped FastNormed FastBox RealInnerProductSpace

variable {κ : Type} [Fintype κ] {d p : ℕ}

/-! ### Free transport at given count -/

namespace Y

section
variable (m : Mass (Option κ)) (k e w : ℝ)

lemma kinetic_atCount (y : Y κ d) :
    kinetic m (atCount m k e w y) = kinetic m y := by
  rw [atCount, kinetic_free]

lemma atCount_add (v : ℝ) (y : Y κ d) :
    atCount m k e w (atCount m k e v y) = atCount m k e (w+v) y := by
  rw [atCount, kinetic_atCount, atCount, free_free, atCount, add_mul]

lemma atCount_zero (y : Y κ d) : atCount m k e 0 y = y := by
  rw [atCount, zero_mul, free_zero]

lemma atCount_rev (y : Y κ d) :
    atCount m k e w (rev y) = rev (atCount m k e (-w) y) := by
  rw [atCount, kinetic_rev, free_rev, atCount, neg_mul]

lemma atCount_act {d' : ℕ} {R : V d →L[ℝ] V d'} (hR : ∀ x, ‖R x‖ = ‖x‖)
    (y : Y κ d) :
    atCount m k e w (act R y) = act R (atCount m k e w y) := by
  rw [atCount, kinetic_act _ hR, free_act, atCount]

lemma atCount_scale (a : ℝ) {b : ℝ} (hb : 0 < b) (y : Y κ d) :
    atCount m k (b^2 * e) (a * b^2 * w) (scale a b y) =
      scale a b (atCount m k e w y) := by
  rw [atCount, kinetic_scale, ← mul_sub, One.period_scale _ _ hb, atCount]
  apply free_scale
  field_simp

end

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P} {n : WithTop ℕ∞}

local notation:50 "C " f:51 => ContDiffAt ℝ n f x

lemma cd_atCount {m : P → Mass (Option κ)} {k e w : P → ℝ} {y : P → Y κ d}
    (hm : C m) (hk : C k) (he : C e) (hw : C w) (hy : C y)
    (hp : (m x).Pos) (he' : e x < kinetic (m x) (y x)) :
    C (fun a => atCount (m a) (k a) (e a) (w a) (y a)) := by
  unfold atCount
  exact cd_free hm (hw.mul (One.cd_period hk (he.sub (cd_kinetic hm hy hp)) (sub_neg.mpr he')))
    hy hp

lemma differentiableAt_atCount {m : Mass (Option κ)} {k e w : ℝ} {y : Y κ d}
    (hm : m.Pos) (he : e < kinetic m y) :
    DifferentiableAt ℝ (atCount m k e w) y := by
  have h : ContDiffAt ℝ 1 (atCount m k e w) y :=
    cd_atCount contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
      contDiffAt_id hm he
  exact h.differentiableAt one_ne_zero

end Y

namespace One.Leg
open Y

/-! ### A transversality criterion -/

private lemma transverse
    {X H Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ H] [FiniteDimensional ℝ Z]
    (A : X → Z) (B : H → Z) (a : X) (b : H)
    (P : Z → X) (D : Z → H)
    (hdim : Module.finrank ℝ (X × H) = Module.finrank ℝ Z)
    (he : A a = B b)
    (hA : DifferentiableAt ℝ A a)
    (hB : DifferentiableAt ℝ B b)
    (hP : DifferentiableAt ℝ P (B b))
    (hD : DifferentiableAt ℝ D (B b))
    (hp : P ∘ B = fun _ => 0)
    (hd : D ∘ B = id)
    (hi : Function.Injective (fderiv ℝ (P ∘ A) a)) :
    Function.Bijective (fderiv ℝ (fun u : X × H => A u.1 - B u.2) (a,b)) := by
  change Function.Bijective (fderiv ℝ (fun u => (A ∘ Prod.fst) u - (B ∘ Prod.snd) u) (a,b))
  rw [fderiv_fun_sub (hA.comp (f := Prod.fst) (a,b) differentiableAt_fst)
    (hB.comp (f := Prod.snd) (a,b) differentiableAt_snd),
    fderiv_comp (f := Prod.fst) (a,b) hA differentiableAt_fst, fderiv_fst,
    fderiv_comp (f := Prod.snd) (a,b) hB differentiableAt_snd, fderiv_snd]
  refine (fun (L : (X × H) →L[ℝ] Z) (hinj : Function.Injective L) =>
    show Function.Bijective L from ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hdim).mp
        hinj⟩) _ ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,y⟩ h
  have hv : fderiv ℝ A a x = fderiv ℝ B b y := sub_eq_zero.mp h
  have hx : x = 0 := by
    apply hi
    rw [map_zero, fderiv_comp a (he.symm ▸ hP) hA, ContinuousLinearMap.comp_apply, he, hv,
      ← ContinuousLinearMap.comp_apply, ← fderiv_comp b hP hB, hp, fderiv_const_apply, zero_apply]
  have hy : y = 0 := calc
    y = fderiv ℝ (D ∘ B) b y := by rw [hd, fderiv_id]; rfl
    _ = 0 := by
      rw [fderiv_comp b hD hB, ContinuousLinearMap.comp_apply, ← hv, hx, map_zero, map_zero]
  rw [hx, hy]
  rfl

/-! ### Transversality from twist -/

-- Variation of arrival contact. Here v = r⁻¹ • u - b.
private lemma hit_rank {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (K : X → ℝ) (H : X → X) (c μ r k e w : ℝ) (g b u : X)
    (hK : ∀ x, K x = c + μ * ‖x‖ ^ 2 / 2)
    (hH : ∀ x, H x = g + (w * Kepler.period k (e - K x)) • (r⁻¹ • x - b))
    (hd : DifferentiableAt ℝ H u)
    (he : e < K u) (ht : 0 < w * Kepler.period k (e - K u)) (hr : 0 < r)
    (hs : K u - e - 3/2 * (μ*r) * ⟪u,r⁻¹ • u - b⟫ ≠ 0) :
    Function.Injective (fderiv ℝ H u) := by
  let t := w * Kepler.period k (e - K u)
  rw [injective_iff_map_eq_zero]
  intro z hz

  let p := fun s : ℝ => u + s • z
  have h₀ : p 0 = u := by dsimp [p]; rw [zero_smul, add_zero]
  have hp : HasDerivAt p z 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const z).const_add u).congr_deriv (one_smul _ _)
  have hk : HasDerivAt (fun s => K (p s)) (μ * ⟪u,z⟫) 0 := by
    simp only [hK]
    refine (((hp.norm_sq.const_mul μ).div_const 2).const_add c).congr_deriv ?_
    rw [h₀]
    est -enrich

  let q := -(3/2) * t / (K u - e) * (μ * ⟪u,z⟫)
  have hq : HasDerivAt (fun s => w * Kepler.period k (e - K (p s))) q 0 := by
    have h := (period_deriv k (sub_neg.mpr he)).comp_of_eq 0 (hk.const_sub e) (by rw [h₀])
    refine (h.const_mul w).congr_deriv ?_
    dsimp [q,t]
    rw [← neg_sub (K u) e]
    est -enrich

  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h₀.symm
  rw [hz, Function.comp_def, funext hH] at h
  have hd₀ := ((hq.smul ((hp.const_smul r⁻¹).sub_const b)).const_add g).unique h
  rw [Pi.smul_apply, h₀, smul_smul, ← div_eq_mul_inv] at hd₀
  change (t / r) • z + q • (r⁻¹ • u - b) = 0 at hd₀

  have ha : (t/r) * ⟪u,z⟫ + q * ⟪u,r⁻¹ • u - b⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hd₀,
      inner_zero_right]
  have ht' : 0 < t/r := div_pos ht hr
  have hz' : ⟪u,z⟫ = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hs
    apply (mul_eq_zero.mp _).resolve_left ht'.ne'
    unfold q at ha
    have hx := sub_pos.mpr he
    generalize K u - e = α at hx ha ⊢
    est -enrich [hr, hx, ha]
  have hq' : q = 0 := by dsimp [q]; rw [hz', mul_zero, mul_zero]
  rw [hq', zero_smul, add_zero] at hd₀
  exact (smul_eq_zero.mp hd₀).resolve_left ht'.ne'

/-! ### Regular references -/

local notation "St" => Y (Fin p) d
local notation "Sp" => Y (StationIx p) d

/-- Regular reference leg, in common units. Speeds always traveler minus station,
no reversal of arrival velocity. -/
structure Reference (l : Leg p) (m : Mass (SplitIx p)) (k e w t : ℝ)
    (y : St) (v : V d) (z : St) (u : V d) : Prop where
  mp : m.Pos
  kp : 0 < k
  regular : l.Regular m e t y
  winding : l.winding m k e t y = w
  src : l.splitV m t y = v
  transfer : l.transfer m t y = z
  dst : l.endV t y = u

namespace Reference

variable {l : Leg p} {m : Mass (SplitIx p)} {k e w t : ℝ} {y z : Y (Fin p) d} {v u : V d}
  (r : l.Reference m k e w t y v z u)
include r

lemma time_pos : 0 < t := r.regular.time_pos

lemma reverse : l.reverse.Reference m k e w t (rev z) (-u) (rev y) (-v) := by
  rw [← r.src, ← r.transfer, ← r.dst]
  exact ⟨r.mp, r.kp, r.regular.reverse r.mp,
    (l.winding_reverse r.mp r.time_pos y).trans r.winding,
    l.splitV_reverse r.mp r.time_pos y, l.transfer_reverse r.mp r.time_pos y,
    l.endV_reverse r.mp r.time_pos y⟩

lemma kinetic_src : kinetic m (split m l.src y 0 v) = l.flightK m t y := by
  rw [flightK, depart_apply, r.src]

lemma kinetic_dst : kinetic m (split m l.dst z 0 u) = l.flightK m t y := by
  rw [← r.transfer, ← r.dst, ← l.arrive_eq_split r.mp r.time_pos, kinetic_arrive]

lemma energy_src : e < kinetic m (split m l.src y 0 v) := by
  rw [r.kinetic_src]
  exact r.regular.energy

lemma energy_dst : e < kinetic m (split m l.dst z 0 u) := by
  rw [r.kinetic_dst]
  exact r.regular.energy

lemma flight_time : w * Kepler.period k (e - kinetic m (split m l.src y 0 v)) = t := by
  rw [r.kinetic_src, ← r.winding, r.regular.winding_mul_period r.kp]

lemma hit :
    atCount m k e w (split m l.src y 0 v) = split m l.dst z 0 u := by
  rw [atCount, r.flight_time, ← r.src, ← r.transfer, ← r.dst, l.flight r.mp r.time_pos]

lemma match_eq (a : ℝ) :
    atCount m k e a (split m l.src y 0 v) = atCount m k e (a-w) (split m l.dst z 0 u) := by
  rw [← r.hit, atCount_add, sub_add_cancel]

lemma mismatch_zero (a : ℝ) : l.mismatch m k e w a y v z u = 0 :=
  sub_eq_zero.mpr (r.match_eq a)

private lemma contact_rank
    (hd : DifferentiableAt ℝ
      (fun x => offsetPos l.dst (atCount m k e w (split m l.src y 0 x))) v) :
    Function.Injective
      (fderiv ℝ (fun x => offsetPos l.dst (atCount m k e w (split m l.src y 0 x))) v) := by
  refine hit_rank (fun x => kinetic m (split m l.src y 0 x)) _
    (kinetic (joined m l.src) y) (red m l.src) (l.recoil m) k e w
    (gap l.src y - gap l.dst y) (l.diffVel m y) v
    (fun x => kinetic_split r.mp ..) ?_ hd r.energy_src ?_ (l.recoil_pos r.mp) ?_
  · intro x
    rw [atCount, l.impact r.mp]
  · rw [r.flight_time]
    exact r.time_pos
  · have h : (l.recoil m)⁻¹ • v - l.diffVel m y = l.endV t y := by
      rw [← r.src, splitV_apply, inv_smul_smul₀ (l.recoil_pos r.mp).ne', add_sub_cancel_right]
    rw [l.red_mul_recoil r.mp, h, r.kinetic_src, ← r.src]
    exact r.regular.twist_ne

private lemma rank_eq :
    Module.finrank ℝ (V d × St × V d) = Module.finrank ℝ Sp := by
  let E : (St × V d × V d) ≃ₗ[ℝ] Sp :=
    { (splitL m l.dst).toLinearMap with
      invFun := unsplit m l.dst
      left_inv := unsplit_splitL r.mp _
      right_inv := splitL_unsplit r.mp _ }
  rw [← E.finrank_eq, Module.finrank_prod, Module.finrank_prod (M := St) (M' := V d),
    Module.finrank_prod (M := St) (M' := V d × V d), Module.finrank_prod (M := V d)]
  exact add_left_comm ..

private lemma diff_A (a : ℝ) :
    DifferentiableAt ℝ (fun x => atCount m k e a (split m l.src y 0 x)) v :=
  (cd_atCount (k := fun _ => k) (w := fun _ => a)
    contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
    (cd_split l.src contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id r.mp)
    r.mp r.energy_src).differentiableAt one_ne_zero

private lemma diff_B (a : ℝ) :
    DifferentiableAt ℝ (fun x : St × V d => atCount m k e a (split m l.dst x.1 0 x.2)) (z,u) :=
  (cd_atCount (x := (z,u)) (k := fun _ => k) (w := fun _ => a)
    contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
    (cd_split l.dst contDiffAt_const contDiffAt_fst contDiffAt_const contDiffAt_snd r.mp)
    r.mp r.energy_dst).differentiableAt one_ne_zero

lemma mismatch_differentiableAt (a : ℝ) :
    DifferentiableAt ℝ (fun q : V d × St × V d =>
      l.mismatch m k e w a y q.1 q.2.1 q.2.2) (v,z,u) := by
  unfold mismatch
  exact ((r.diff_A a).comp (f := Prod.fst) (v,z,u) differentiableAt_fst).sub
    ((r.diff_B _).comp (f := Prod.snd) (v,z,u) differentiableAt_snd)

lemma mismatch_bijective (a : ℝ) :
    Function.Bijective (fderiv ℝ (fun q : V d × St × V d =>
      l.mismatch m k e w a y q.1 q.2.1 q.2.2) (v,z,u)) := by
  let A := fun x => atCount m k e a (split m l.src y 0 x)
  let B := fun x : St × V d => atCount m k e (a-w) (split m l.dst x.1 0 x.2)
  let C := atCount (d := d) m k e (w-a)
  let P := offsetPos l.dst ∘ C
  have hc : DifferentiableAt ℝ C (B (z,u)) := by
    apply differentiableAt_atCount r.mp
    unfold B
    rw [kinetic_atCount]
    exact r.energy_dst
  have hp : DifferentiableAt ℝ P (B (z,u)) :=
    (offsetPos l.dst).differentiableAt.comp _ hc
  have hCB (x : St × V d) : C (B x) = split m l.dst x.1 0 x.2 := by
    unfold C B
    rw [atCount_add, sub_add_sub_cancel, sub_self, atCount_zero]
  let D : Sp →L[ℝ] St × V d := (join m l.dst).prod (offsetVel m l.dst)
  unfold mismatch
  refine transverse A B v (z,u) P (D ∘ C) r.rank_eq (r.match_eq a)
    (r.diff_A a) (r.diff_B _) hp (D.differentiableAt.comp _ hc) ?_ ?_ ?_
  · funext x
    simp only [P, Function.comp_apply, hCB, offsetPos_split r.mp]
  · funext x
    simp only [Function.comp_apply, hCB, D, ContinuousLinearMap.prod_apply,
      join_split r.mp, offsetVel_split r.mp]
    rfl
  · have hpa : P ∘ A = fun x => offsetPos l.dst (atCount m k e w (split m l.src y 0 x)) := by
      funext x
      simp only [P, A, C, Function.comp_apply, atCount_add, sub_add_cancel]
    rw [hpa]
    apply r.contact_rank
    rw [← hpa]
    have he : A v = B (z,u) := r.match_eq a
    exact (show DifferentiableAt ℝ P (A v) from he.symm ▸ hp).comp v (r.diff_A a)

end Reference

lemma mismatch_reverse (l : Leg p) {m : Mass (SplitIx p)} (hm : m.Pos)
    (k e w a : ℝ) (y : St) (v : V d) (z : St) (u : V d) :
    l.reverse.mismatch m k e w (w-a) (rev z) (-u) (rev y) (-v) =
      -rev (l.mismatch m k e w a y v z u) := by
  rw [mismatch, reverse_src, reverse_dst, ← rev_split hm, ← rev_split hm,
    atCount_rev, atCount_rev, neg_sub, neg_sub, sub_sub_cancel, mismatch, map_sub, neg_sub]

end One.Leg
end OAI.MathematicalPhysics.NewtonianGravity
