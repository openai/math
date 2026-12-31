module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold.Validation
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold.Spec
import OAI.MathematicalPhysics.NewtonianGravity.CAt

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
open ContinuousLinearMap renaming map_add → clm_add, map_sub → clm_sub, map_zero → clm_zero,
  map_neg → clm_neg, map_smul → clm_smul

section

variable {m b : Plane → ℝ} {p : Plane} {u e : L}

/-- Two-parameter family around the fold. The last assumption says that
we are splitting the fold. -/
structure AtFold (m b : Plane → ℝ) (p : Plane) (u e : L) : Prop where
  point : FoldPoint (m p) (b p) u e
  pos (t) : 0 < m t
  cm : ContDiffAt ℝ ω m p
  cb : ContDiffAt ℝ ω b p
  cross (v) : fderiv ℝ b p v * ⟪e, T 1 u⟫ -
      fderiv ℝ m p v / (m p)^2 * ⟪e, T 2 u⟫ = v.1 * ⟪e, T 1 u⟫

def X : Q →L[ℝ] ℝ := EuclideanSpace.proj 0
def Y : Q →L[ℝ] ℝ := EuclideanSpace.proj 1

def weight (s : ℝ) : ℝ := (scale s)^2 * s

lemma weight_pos {s : ℝ} (hs : s > 0) : 0 < weight s := by
  unfold weight scale
  est [hs]

def pulse : L := pt 1 + pt (-1)

structure Half (m b q d : ℝ) (v : L) : Prop where
  pos : ev 0 v = q
  force : mask punct (H m⁻¹ b v) = d • pulse
  even : reflect v = v

/-- Data obtained after the implicit solve; `orbit` gives a
(still even) `Half` solution at nearby parameters and normalized
positions, realizing the prescription on `q` and `r`. -/
structure Bridge (m b : Plane → ℝ) (p : Plane) (u e : L) where
  a : ℝ
  k : ℝ
  orbit : Plane → Q → L
  d : Plane → Q → ℝ
  a_ne : a ≠ 0
  k_ne : k ≠ 0
  orbit_cd : ContDiffAt ℝ ω (Function.uncurry orbit) (p, 0)
  d_cd : ContDiffAt ℝ ω (Function.uncurry d) (p, 0)
  orbit0 : orbit p 0 = u
  d0 : d p 0 = 0
  solves : ∀ᶠ z : Plane × Q in 𝓝 (p, 0),
    Half (m z.1) (b z.1) (ev 0 u + a * X z.2) (d z.1 z.2) (orbit z.1 z.2) ∧
    ev 1 (orbit z.1 z.2) - m z.1 * d z.1 z.2 / 2 =
      ev 1 u + ev 1 e * (a * X z.2) + k * Y z.2
  e_soft : fderiv ℝ (orbit p) 0 ex = a • e
  norm_soft : a^3 * weight (m p) * ⟪e, B e e⟫ = 2
  stiff (x) : 2 * weight (m p) * k * fderiv ℝ (d p) 0 x = -Y x

lemma mask_pulse : mask punct pulse = pulse :=
  supported_punct.mpr (by
    simp [pulse, ev_pt]) |>.mask_eq

lemma reflect_pulse : reflect pulse = pulse := by
  ext i
  simp only [pulse, ev_reflect, clm_add, ev_pt, neg_eq_iff_eq_neg, neg_neg]
  exact add_comm ..

private lemma bridge_G {m b q d : ℝ} {v : L} :
    G punct m⁻¹ b (q • pt 0) (d • pulse) v = 0 ↔
      ev 0 v = q ∧ mask punct (H m⁻¹ b v) = d • pulse := by
  rw [G_zero, mask_center, mask_center, clm_smul, ev_pt_self, smul_eq_mul, mul_one,
    clm_smul, mask_pulse]
  have inj (s t : ℝ) (h : s • pt 0 = t • pt 0) : s = t := by
    simpa only [clm_smul, ev_pt_self, smul_eq_mul, mul_one] using congrArg (ev 0) h
  exact and_congr_left' ⟨inj _ _, fun h => by rw [h]⟩

/-! ## First solve: prescribe site and force -/

namespace AtFold

variable (h : AtFold m b p u e)
include h

private lemma first_solve :
    ∃ f : Plane × (ℝ × ℝ) → L, f (p, 0) = u ∧ ContDiffAt ℝ ω f (p, 0) ∧
      ∀ᶠ z in 𝓝 (p, 0), Half (m z.1) (b z.1) (ev 0 u + z.2.1) z.2.2 (f z) := by
  let eqn (z : (Plane × (ℝ × ℝ)) × L) :=
    G punct (m z.1.1)⁻¹ (b z.1.1)
      ((ev 0 u + z.1.2.1) • pt 0) (z.1.2.2 • pulse) z.2
  have c : ContDiffAt ℝ ω eqn ((p, 0), u) := by
    unfold eqn G
    cd [h.cm, h.cb]
    exact (h.pos p).ne'
  have zero : eqn ((p, 0), u) = 0 := by
    apply bridge_G.mpr
    exact ⟨(add_zero _).symm, by simp [h.point.zero]⟩
  have inv : (fderiv ℝ (fun v => eqn ((p, 0), v)) u).IsInvertible := by
    have bound := (G_zero.mp zero).1
    unfold eqn
    dsimp only at bound ⊢
    rw [fderiv_G _ bound]
    exact invertible (h.point.split.bijective (by est) (by est))
  obtain ⟨f, f0, cf, hf, un⟩ := exists_implicit c (by simp) zero inv
  refine ⟨f, f0, cf, ?_⟩
  have t : Tendsto (fun z => reflect (f z)) (𝓝 (p, 0)) (𝓝 u) := by
    have := reflect.continuous.continuousAt.tendsto.comp cf.continuousAt
    rw [f0, h.point.reflect_u] at this
    exact this
  filter_upwards [hf, (tendsto_id.prodMk_nhds t).eventually un] with z hz hu
  obtain ⟨hq, hf⟩ := bridge_G.mp hz
  refine ⟨hq, hf, (hu.mp (bridge_G.mpr ⟨?_, ?_⟩)).symm⟩
  · rw [ev_reflect, neg_zero]
    exact hq
  · dsimp only [id_eq] at hf ⊢
    rw [← reflect_H, ← reflect_punct, hf, clm_smul, reflect_pulse]

/-- The two decisive derivatives at the fold:

* In first phase (site and force prescribed), varying the site
  gives exactly the kernel vector.
* The response of the value at 1 to the force has nonpositive sign:
  use `Split`, where ±1 sites are in the negative sector.

This calculation is in `u` units (`xᵢ / scale m`). -/
private lemma response {f : ℝ × ℝ → L} (f0 : f 0 = u) (cf : ContDiffAt ℝ ω f 0)
    (hf : ∀ᶠ z in 𝓝 0, Half (m p) (b p) (ev 0 u + z.1) z.2 (f z)) :
    fderiv ℝ f 0 (1, 0) = e ∧ ev 1 (fderiv ℝ f 0 (0, 1)) ≤ 0 := by
  have pos : (fun z => ev 0 (f z)) =ᶠ[𝓝 0] (fun z => ev 0 u + z.1) :=
    hf.mono fun _ hz => hz.pos
  have force : (fun z => mask punct (H (m p)⁻¹ (b p) (f z))) =ᶠ[𝓝 0] (fun z => z.2 • pulse) :=
    hf.mono fun _ hz => hz.force
  have even : (fun z => reflect (f z)) =ᶠ[𝓝 0] f := hf.mono fun _ hz => hz.even
  have dp (v) : ev 0 (fderiv ℝ f 0 v) = v.1 := by
    have := AutoDiff.diffEq ℝ pos v
    fd [cf] at this
    exact this
  have df (v) :
      mask punct (A (m p)⁻¹ (b p) u (fderiv ℝ f 0 v)) = v.2 • pulse := by
    have := AutoDiff.diffEq ℝ force v
    fd [cf] at this
    rw [f0, zero_smul, zero_smul, add_zero, zero_add] at this
    exact this
  constructor
  · have hs : Supported punct (fderiv ℝ f 0 (1, 0) - e) :=
      supported_punct.mpr (by rw [clm_sub, dp, h.point.e0, sub_self])
    have := h.point.split.lower_mask hs
    rw [clm_sub, h.point.kernel, sub_zero, df, zero_smul, norm_zero] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp (by est [this]))
  · have de := AutoDiff.diffEq ℝ even (0, 1)
    fd [cf] at de
    have ds : ev (-1) (fderiv ℝ f 0 (0, 1)) = ev 1 (fderiv ℝ f 0 (0, 1)) := by
      rw [← ev_reflect, de]
    have hs := supported_punct.mpr (dp (0, 1))
    have := h.point.split hs
    have hp : 1 ∈ nearest := Or.inl rfl
    have hn : -1 ∈ nearest := Or.inr rfl
    rw [← (hs.signed_support _).inner, df, one_smul, pulse, inner_add_right,
      inner_pt, inner_pt, ev_signed, ev_signed, ite_eq_left hp, ite_eq_left hn, ds] at this
    est [this]

/-! ## Normalization choices and second solve -/

private lemma soft_factor :
    ∃ a : ℝ, a ≠ 0 ∧ a^3 * weight (m p) * ⟪e, B e e⟫ = 2 := by
  have cw := weight_pos (h.pos p)
  have cu := h.point.cube
  let y := -2 / (weight (m p) * ⟪e, B e e⟫)
  have hy : 0 < y := by unfold y; est [cw, cu]
  have he : y * weight (m p) * ⟪e, B e e⟫ = -2 := by unfold y; est [cw, cu]
  let x := y ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have hx : x ^ 3 = y := Real.rpow_inv_natCast_pow hy.le (by decide)
  exact ⟨-x, by est [hx, hy], by est [hx, he]⟩

private lemma stiff_factor {c : ℝ} (hc : c < 0) :
    ∃ k, k ≠ 0 ∧ 2 * weight (m p) * k^2 = -c := by
  have w := weight_pos (h.pos p)
  exact ⟨√(-c / (2 * weight (m p))), by est [w, hc], by est [w, hc]⟩

omit h in
private lemma pair_map (g : ℝ × ℝ →L[ℝ] L) (q d : ℝ) :
    g (q, d) = q • g (1, 0) + d • g (0, 1) := by
  rw [← clm_smul, ← clm_smul, ← clm_add]
  exact congrArg g (by simp)

theorem bridge : Nonempty (Bridge m b p u e) := by
  obtain ⟨f, f0, cf, hf⟩ := h.first_solve
  have t : Tendsto (fun y => (p, y)) (𝓝 (0 : ℝ × ℝ)) _ :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have cg : ContDiffAt ℝ ω (fun y => f (p, y)) 0 := by cd [cf]
  obtain ⟨dq, dd⟩ := h.response f0 cg (t.eventually hf)
  -- Thus ∂(r/s)/∂d < 0. Fix both normalization factors.
  let c := ev 1 (fderiv ℝ (fun y => f (p, y)) 0 (0, 1)) - m p / 2
  have hc : c < 0 := by unfold c; est [dd, h.pos p]
  obtain ⟨a, ane, anorm⟩ := h.soft_factor
  obtain ⟨k, kne, knorm⟩ := h.stiff_factor hc
  have null : a * X 0 = 0 := by rw [clm_zero, mul_zero]
  -- Determine d from prescribing r.
  let eqn (z : (Plane × Q) × ℝ) :=
    ev 1 (f (z.1.1, a * X z.1.2, z.2)) - m z.1.1 * z.2 / 2 -
      (ev 1 u + ev 1 e * (a * X z.1.2) + k * Y z.1.2)
  have ce : ContDiffAt ℝ ω eqn ((p, 0), 0) := by
    unfold eqn
    cd [cf, h.cm]
    rw [null]; rfl
  have zero : eqn ((p, 0), 0) = 0 := by
    unfold eqn
    simp only [null, Prod.mk_zero_zero, f0]
    rw [clm_zero]
    est
  have inv : (fderiv ℝ (fun d => eqn ((p, 0), d)) 0).IsInvertible := by
    unfold eqn
    apply isInvertible_real
    fd [cg]
    · rw [mul_one]
      exact hc.ne
    · rw [null]; rfl
  obtain ⟨D, d0, cD, sol, -⟩ := exists_implicit ce (by simp) zero inv
  have cDs : ContDiffAt ℝ ω (fun x => D (p, x)) 0 := by cd [cD]
  -- Check the stiff normalization.
  have stiff (x : Q) :
      2 * weight (m p) * k * fderiv ℝ (fun y => D (p, y)) 0 x = -Y x := by
    have identity : (fun y => eqn ((p, y), D (p, y))) =ᶠ[𝓝 0] (fun _ => 0) :=
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually sol : _)
    have diff := AutoDiff.diffEq ℝ identity x
    unfold eqn at diff
    fd [cg, cDs] at diff
    · rw [pair_map, dq, clm_add, clm_smul, clm_smul, smul_eq_mul, smul_eq_mul] at diff
      have e : c * fderiv ℝ (fun y => D (p, y)) 0 x = k * Y x := by unfold c; est [diff]
      est [e, knorm, kne]
    · rw [null, d0]; rfl
  -- Combine.
  let input (z : Plane × Q) := (z.1, a * X z.2, D z)
  have it : ContDiffAt ℝ ω input (p, 0) := by unfold input; cd [cD]
  have i0 : input (p, 0) = (p, 0) := by dsimp [input]; rw [null, d0]; rfl
  refine ⟨⟨a, k, fun t x => f (input (t, x)), fun t x => D (t, x),
    ane, kne, ?_, cD, by rw [i0, f0], d0, ?_, ?_, anorm, stiff⟩⟩
  · cd [cf, it]
    exact i0
  · have ti : Tendsto input (𝓝 (p, 0)) (𝓝 (p, 0)) := i0 ▸ it.continuousAt
    filter_upwards [sol, ti.eventually hf] with z hz hv using ⟨hv, sub_eq_zero.mp hz⟩
  · unfold input
    fd [cg, cDs]
    · have stiff0 : fderiv ℝ (fun y => D (p, y)) 0 ex = 0 := by
        est [stiff ex, show Y ex = 0 from rfl, kne, weight_pos (h.pos p)]
      rw [stiff0, show X ex = 1 from rfl, mul_one, pair_map, dq, zero_smul, add_zero]
    · rw [null, d0]; rfl

end AtFold

/-! ## Momentum and its jets

Checking the jets using the pairing formula.
-/

def vector (x y : ℝ) : Q := x • ex + y • ey

lemma X_ex : X ex = 1 := rfl
lemma X_ey : X ey = 0 := rfl
lemma Y_ex : Y ex = 0 := rfl
lemma Y_ey : Y ey = 1 := rfl

lemma X_vector (x y : ℝ) : X (vector x y) = x := by
  simp [vector, X_ex, X_ey]
lemma Y_vector (x y : ℝ) : Y (vector x y) = y := by
  simp [vector, Y_ex, Y_ey]

lemma plane_ext {x y : Q} (hx : X x = X y) (hy : Y x = Y y) : x = y :=
  eq_two hx hy

namespace Bridge

variable (W : Bridge m b p u e) (h : AtFold m b p u e)

def momentum (t : Plane) (x : Q) : Q :=
  vector
    (weight (m t) * W.a * innerSL ℝ e (H (m t)⁻¹ (b t) (W.orbit t x)) / 2)
    (weight (m t) * W.k * W.d t x)

def gap (t : Plane) (x : Q) : Q := (2 : ℝ) • W.momentum t x

include h

lemma momentum_cd : ContDiffAt ℝ ω (Function.uncurry W.momentum) (p, 0) := by
  unfold momentum vector weight scale
  cd [W.orbit_cd, W.d_cd, h.cm, h.cb]
  exact (h.pos p).ne'

lemma through : W.momentum p 0 = 0 := by
  simp [momentum, vector, W.orbit0, W.d0, h.point.zero]

omit h in
private lemma dgap (v : Q) :
    (fun x => fderiv ℝ (W.gap p) x v) =ᶠ[𝓝 0]
      (fun x =>
        vector
          (weight (m p) * W.a *
            innerSL ℝ e (A (m p)⁻¹ (b p) (W.orbit p x) (fderiv ℝ (W.orbit p) x v)))
          (2 * weight (m p) * W.k * fderiv ℝ (W.d p) x v)) := by
  have co : ContDiffAt ℝ ω (W.orbit p) 0 := by cd [W.orbit_cd]
  have cr : ContDiffAt ℝ ω (W.d p) 0 := by cd [W.d_cd]
  filter_upwards [co.eventually (by simp), cr.eventually (by simp)] with x co cr
  unfold gap momentum vector
  fd lhs [co, cr]
  rw [zero_smul, zero_smul, add_zero, zero_add, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by est), ← mul_assoc 2, ← mul_assoc 2]

lemma linear (v : Q) : fderiv ℝ (W.gap p) 0 v = -Y v • ey := by
  apply (W.dgap v).self_of_nhds.trans
  beta_reduce
  rw [W.stiff, W.orbit0, innerSL_apply_apply, ← A_inner, h.point.kernel, inner_zero_left,
    mul_zero, vector, zero_smul, zero_add]

lemma quadratic : X (fderiv ℝ (fderiv ℝ (W.gap p)) 0 ex ex) = 2 := by
  have cg : ContDiffAt ℝ ω (W.gap p) 0 := by unfold gap; cd [W.momentum_cd h]
  have co : ContDiffAt ℝ ω (W.orbit p) 0 := by cd [W.orbit_cd]
  have formula :
      (fun x => X (fderiv ℝ (W.gap p) x ex)) =ᶠ[𝓝 0]
        (fun x => weight (m p) * W.a *
          innerSL ℝ e (A (m p)⁻¹ (b p) (W.orbit p x) (fderiv ℝ (W.orbit p) x ex))) :=
    (W.dgap ex).mono fun _ eq => (congrArg X eq).trans (X_vector ..)
  have diff := AutoDiff.diffEq ℝ formula ex
  fd [cg, co] at diff
  rw [diff, zero_smul, zero_smul, add_zero, zero_add, W.e_soft, W.orbit0, innerSL_apply_apply,
    inner_add_right, ← A_inner, h.point.kernel, inner_zero_left, add_zero, clm_smul, clm_smul,
    smul_apply, real_inner_smul_right, real_inner_smul_right]
  est [W.norm_soft]

lemma transverse (v) : X (fderiv ℝ (fun t => W.gap t 0) p v) = 0 ↔ v.1 = 0 := by
  have cw : ContDiffAt ℝ ω (fun t => weight (m t)) p := by
    unfold weight scale
    cd [h.cm]
  unfold gap momentum vector
  fd [cw, W.orbit_cd, W.d_cd, h.cm, h.cb]
  · simp only [clm_smul, clm_add, X_ex, X_ey, smul_eq_mul, mul_one, mul_zero, add_zero,
      W.orbit0, h.point.zero, clm_zero, zero_add]
    simp only [innerSL_apply_apply]
    rw [← A_inner, h.point.kernel, inner_zero_left]
    constructor <;> intro eq <;>
      est [W.a_ne, weight_pos (h.pos p), h.cross v, h.point.pair1.1, eq]
  · exact (h.pos p).ne'

end Bridge

end

open Symp Transmit

/-! ## Affine chart -/

def fromDarboux (m q r p δ : ℝ) : P4 :=
  (vector q (r + δ/2), vector (p + m*q/2) (δ/2 - r))

def normalized (m x y a k c : ℝ) (z : P4) : P4 :=
  fromDarboux m
    (x + a * X z.1) (y + c * (a * X z.1) + k * Y z.1)
    (X z.2 / a - c * (Y z.2 / k)) (Y z.2 / k)

lemma derivative_normalized (m x y a k c : ℝ) (z v : P4) :
    fderiv ℝ (normalized m x y a k c) z v = normalized m 0 0 a k c v := by
  unfold normalized fromDarboux vector
  fd
  rw [zero_add, zero_add]

private lemma canon_xy (x y : P4) :
    canon Q x y = X x.1 * X y.2 + Y x.1 * Y y.2 - (X y.1 * X x.2 + Y y.1 * Y x.2) := by
  rw [canon_apply, dot_two, dot_two]; rfl

lemma canon_darboux (m q r p δ q' r' p' δ' : ℝ) :
    canon Q (fromDarboux m q r p δ) (fromDarboux m q' r' p' δ') =
      q * p' + r * δ' - (q' * p + r' * δ) := by
  simp only [canon_xy, fromDarboux, X_vector, Y_vector]
  est

lemma preserves_normalized (m x y a k c : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) (z : P4) :
    Preserves (canon Q) (canon Q) (fderiv ℝ (normalized m x y a k c) z) := by
  intro u v
  rw [derivative_normalized, derivative_normalized, normalized, normalized, canon_darboux,
    canon_xy]
  est [ha, hk]

lemma smooth_normalized (m x y a k c : ℝ) :
    ContDiff ℝ ω (normalized m x y a k c) := by
  unfold normalized fromDarboux vector
  cd

lemma bij_of_affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {L : E →L[ℝ] E}
    (df : Differentiable ℝ f) (dL : ∀ x, fderiv ℝ f x = L) (bij : Function.Bijective L) :
    Function.Bijective f := by
  have e : f = (fun x => L x + f 0) :=
    eq_of_fderiv_eq df (by cd)
      (fun x => by rw [dL, fderiv_add_const, L.fderiv]) 0 (by rw [clm_zero, zero_add])
  rw [e]
  exact ((Equiv.addRight (f 0)).bijective.comp bij : _)

lemma bij_normalized (m x y a k c : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    Function.Bijective (normalized m x y a k c) := by
  refine bij_of_affine ((smooth_normalized _ _ _ _ _ _).differentiable (by simp))
    ?_ (((preserves_normalized m x y a k c ha hk 0).isInvertible (isSymp_canon _)).bijective)
  exact fun _ => ContinuousLinearMap.ext fun _ => by
    rw [derivative_normalized, derivative_normalized]

lemma pc_pair (x y p q : ℝ) :
    pcIso 2 (Soft.pair x y, Soft.pair p q) = (vector x y, vector p q) :=
  Prod.ext (plane_ext (X_vector ..).symm (Y_vector ..).symm)
    (plane_ext (X_vector ..).symm (Y_vector ..).symm)

lemma rev_darboux (m q r p δ : ℝ) :
    pcIso 2 (Soft.rev m ((pcIso 2).symm (fromDarboux m q r p δ))) =
      fromDarboux m q r (-p) (-δ) := by
  rw [fromDarboux, ← pc_pair, ContinuousLinearEquiv.symm_apply_apply, Soft.rev_apply,
    pc_pair, fromDarboux]
  simp only [Soft.pair0, Soft.pair1]
  rw [show -(δ/2 - r) = r + -δ/2 by est,
    show m*q - (p + m*q/2) = -p + m*q/2 by est, show -(r+δ/2) = -δ/2 - r by est]

lemma rev_normalized (m x y a k c : ℝ) (z : P4) :
    pcIso 2 (Soft.rev m ((pcIso 2).symm (normalized m x y a k c z))) =
      normalized m x y a k c (z.1, -z.2) := by
  rw [normalized, normalized, rev_darboux]
  simp only [clm_neg, neg_div, mul_neg, sub_neg_eq_add, neg_sub]
  rw [sub_eq_add_neg, add_comm _ (-(X z.2 / a))]

/-! ## Half-orbit in Darboux coordinates -/

namespace Half

variable {m b q d : ℝ} {v : L} (h : Half m b q d v)
include h

lemma residual_one : ev 1 (H m⁻¹ b v) = d := by
  have o : 1 ∈ punct := by change (1:ℤ) ≠ 0; decide
  rw [← ev_mask_mem o, h.force, clm_smul, pulse, clm_add, ev_pt_self, ev_pt,
    ite_eq_right (by decide), add_zero, smul_eq_mul, mul_one]

lemma paired {e : L} (he : reflect e = e) (he0 : ev 0 e = 1) :
    ⟪e, H m⁻¹ b v⟫ = ev 0 (H m⁻¹ b v) + d * (ev 1 e + ev 1 e) := by
  conv => lhs; rw [← mask_add punct (H ..), h.force, mask_center]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, pulse, inner_add_right,
    inner_pt, inner_pt, inner_pt, he0, ← ev_reflect, he, mul_one, add_comm]

lemma darboux (hm : m ≠ 0) :
    pcIso 2 (state m b v 0) =
      fromDarboux m
        (scale m * ev 0 v) (scale m * (ev 1 v - m*d/2))
        (m * scale m * ev 0 (H m⁻¹ b v) / 2) (m * scale m * d) := by
  let x (i : ℤ) := scale m * ev i v
  have xe (i) : x (-i) = x i := by unfold x; rw [← ev_reflect, h.even]
  have step (i : ℤ) :
      Soft.step m b (x (i-2)) (x (i-1)) (x i) (x (i+1)) =
        x (i+2) - m * scale m * ev i (H m⁻¹ b v) := by
    rw [ev_H]
    exact step_eq hm ..
  have g0 := step 0
  rw [zero_sub, zero_sub, zero_add, zero_add, xe, xe, Soft.step] at g0
  have g1 := step 1
  rw [show (1:ℤ)-2 = -1 by decide, xe, sub_self, show (1:ℤ)+1 = 2 by decide,
    show (1:ℤ)+2 = 3 by decide, h.residual_one, Soft.step] at g1
  rw [state, Soft.obs_symm_apply, pc_pair, fromDarboux]
  let p := m * scale m * ev 0 (H m⁻¹ b v) / 2
  let δ := m * scale m * d
  let r := scale m * (ev 1 v - m*d/2)
  change (vector (x 0) (x 1),
    vector (x 2 + (m*x 0 + Soft.F m b (x 0) (x 1)))
      (x 3 + (m*x 1 + Soft.F m b (x 1) (x 2)) + Soft.F m b (x 1) (x 0))) =
      (vector (x 0) (r+δ/2), vector (p + m*x 0/2) (δ/2 - r))
  congr 2
  · est +zeta
  · est +zeta [g0]
  · est +zeta [g1]

lemma orbit (hm : m ≠ 0) (n : ℕ) :
    (Soft.T m b)^[n] (state m b v 0) = state m b v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, state_step hm, Nat.cast_succ]
    have hi : (n:ℤ)+2 ∈ punct := by change _ ≠ (0:ℤ); omega
    rw [← ev_mask_mem hi, h.force, clm_smul, pulse, clm_add, ev_pt, ev_pt,
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero, smul_zero]

end Half

namespace Bridge

variable {m b : Plane → ℝ} {p : Plane} {u e : L}
variable (W : Bridge m b p u e) (h : AtFold m b p u e)

def chart (t : Plane) : P4 → P4 :=
  normalized (m t) (scale (m t) * ev 0 u) (scale (m t) * ev 1 u)
    (scale (m t) * W.a) (scale (m t) * W.k) (ev 1 e)

include h in
lemma scaled (t : Plane) :
    scale (m t) * W.a ≠ 0 ∧ scale (m t) * W.k ≠ 0 :=
  have hs : scale (m t) ≠ 0 := by unfold scale; est [h.pos t]
  ⟨mul_ne_zero hs W.a_ne, mul_ne_zero hs W.k_ne⟩

def station (h : AtFold m b p u e) : Station Plane Q :=
  ⟨fun t => Equiv.ofBijective (W.chart t)
    (bij_normalized _ _ _ _ _ _ (W.scaled h t).1 (W.scaled h t).2), W.momentum⟩

lemma family : Family p (W.station h).g := by
  constructor
  · refine Eventually.of_forall fun t => ?_
    obtain ⟨ha, hk⟩ := W.scaled h t
    refine ⟨one_ne_zero, smooth_normalized _ _ _ _ _ _, ?_⟩
    rw [one_smul]
    exact preserves_normalized _ _ _ _ _ _ ha hk
  · intro z
    change ContDiffAt ℝ ω (fun x : Plane × P4 => W.chart x.1 x.2) (p, z)
    unfold chart scale
    unfold normalized fromDarboux vector
    cd [h.cm]
    · exact (W.scaled h p).2
    · exact (W.scaled h p).1

lemma rev (t : Plane) (z : P4) :
    pcIso 2 (Soft.rev (m t) ((pcIso 2).symm ((W.station h).g t z))) =
      (W.station h).g t (z.1, -z.2) :=
  rev_normalized ..

lemma nonzero : (W.station h).point p 0 ≠ 0 := by
  intro hz
  have val := congrArg (fun z => X z.1) hz
  change X (W.chart p (0, W.momentum p 0)).1 = X 0 at val
  simp only [chart, normalized, fromDarboux, X_vector, clm_zero] at val
  unfold scale at val
  change False
  est [val, h.point.u0, h.pos p]

lemma orbit_state :
    ∀ᶠ z : Plane × Q in 𝓝 (p, 0), ∀ n : ℕ,
      (Soft.T (m z.1) (b z.1))^[n] ((pcIso 2).symm ((W.station h).point z.1 z.2)) =
        state (m z.1) (b z.1) (W.orbit z.1 z.2) n := by
  refine W.solves.mono ?_
  rintro ⟨t, x⟩ ⟨half, hr⟩ n
  dsimp only at half hr ⊢
  rw [← half.orbit (h.pos t).ne' n]
  apply congrArg
  apply (pcIso 2).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, half.darboux (h.pos t).ne']
  change W.chart t (x, W.momentum t x) = _
  simp only [chart, normalized, momentum, X_vector, Y_vector, innerSL_apply_apply]
  rw [half.pos, hr, half.paired h.point.reflect_e h.point.e0]
  unfold weight
  obtain ⟨sa, sk⟩ := W.scaled h t
  have k : scale (m t)^2 * m t * W.k * W.d t x / (scale (m t) * W.k) =
      m t * scale (m t) * W.d t x := (div_eq_iff sk).mpr (by est)
  rw [k]
  congr 1
  · est
  · est
  · apply sub_eq_iff_eq_add.mpr; apply (div_eq_iff sa).mpr; est

lemma stable (S : Saddle Plane Q) (hp : S.p0 = p) (ho : S.o S.p0 = 0)
    (hf : ∀ t z, S.f t (pcIso 2 z) = pcIso 2 (Soft.T (m t) (b t) z)) :
    StableAt S (W.station h) 0 := by
  constructor
  · rw [hp]; exact W.family h
  · rw [hp]; exact W.momentum_cd h
  · rw [ho, hp]
    have t : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 (p, (0:Q))) _ := tendsto_snd
    have ti : Tendsto (fun n : ℕ => (n:ℤ)) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]
      exact CharZero.cast_injective.tendsto_cofinite
    have lim := state_tail
      (h.cm.continuousAt.tendsto.comp t.fst_nhds)
      (h.cb.continuousAt.tendsto.comp t.fst_nhds)
      (W.orbit_cd.continuousAt.tendsto.comp t) (ti.comp tendsto_fst)
    have lim' := (pcIso 2).continuous.continuousAt.tendsto.comp lim
    rw [map_zero] at lim'
    refine lim'.congr' ((t.eventually (W.orbit_state h)).mono ?_)
    rintro ⟨n, s, x⟩ hz
    change pcIso 2 (state (m s) (b s) (W.orbit s x) n) = (S.f s)^[n] ((W.station h).point s x)
    dsimp only at hz
    have comm : Function.Semiconj (pcIso 2) (Soft.T (m s) (b s)) (S.f s) :=
      fun _ => (hf _ _).symm
    rw [← hz, comm.iterate_right, ContinuousLinearEquiv.apply_symm_apply]

end Bridge

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold
