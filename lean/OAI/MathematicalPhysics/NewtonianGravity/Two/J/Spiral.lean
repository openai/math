module

public import OAI.MathematicalPhysics.NewtonianGravity.Junctions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import OAI.MathematicalPhysics.NewtonianGravity.Convergence

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J

open Set Filter Topology
open scoped Real

/-! ## Two ends -/

section
variable {B : Type*} [NormedRing B] [NormOneClass B]

lemma geometric_bound {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    {n : ℕ} {x : ℕ → B} (x0 : x 0 = 1)
    (step : ∀ i < n, ‖x (i + 1) - x i‖ ≤ (1 - q) / 4 * q ^ i * ‖x i‖) :
    ∀ j ≤ n, ∀ i ≤ j, dist (x j) (x i) ≤ (q ^ i - q ^ j) / 2 := by
  intro j hj
  induction j with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi, dist_self, sub_self, zero_div]
  | succ j ih =>
    specialize ih (Nat.le_of_succ_le hj)
    intro i hi
    rcases hi.eq_or_lt with rfl | g
    · rw [dist_self, sub_self, zero_div]
    have hj2 : ‖x j‖ ≤ 2 :=
      calc
        ‖x j‖ = dist (x j) 0 := (dist_zero_right _).symm
        _ ≤ (q ^ 0 - q ^ j) / 2 + dist (x 0) 0 :=
          (dist_triangle _ _ _).trans (add_le_add_left (ih 0 (Nat.zero_le _)) _)
        _ ≤ _ := by
          rw [x0, dist_zero_right, norm_one, pow_zero]
          linarith only [pow_nonneg hq j]
    have cnn := mul_nonneg (div_nonneg (sub_nonneg.mpr hq1.le) (by norm_num : (0 : ℝ) ≤ 4))
      (pow_nonneg hq j)
    refine (dist_triangle _ (x j) _).trans ?_
    rw [dist_eq_norm]
    refine (add_le_add ((step j hj).trans (mul_le_mul_of_nonneg_left hj2 cnn))
      (ih i (Nat.le_of_lt_succ g))).trans_eq ?_
    rw [pow_succ]
    ring

lemma diagonal_limit [CompleteSpace B] {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    {x : ℕ → ℕ → B} (x0 : ∀ n, x n 0 = 1)
    (step : ∀ᶠ n in atTop, ∀ i < n, ‖x n (i + 1) - x n i‖ ≤ (1 - q) / 4 * q ^ i * ‖x n i‖)
    (lim : ∀ i, ∃ a, Tendsto (fun n => x n i) atTop (𝓝 a)) :
    ∃ a, Tendsto (fun n => x n n) atTop (𝓝 a) ∧ dist a 1 < 1 := by
  have approx (i : ℕ) : ∀ᶠ n in atTop, dist (x n n) (x n i) ≤ q ^ i / 2 := by
    refine (step.and (eventually_ge_atTop i)).mono fun n h => ?_
    exact (geometric_bound hq hq1 (x0 n) h.1 n le_rfl i h.2).trans
      ((div_le_div_iff_of_pos_right two_pos).mpr (sub_le_self _ (pow_nonneg hq n)))
  have cs : CauchySeq fun n => x n n := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε ε0 => ?_⟩
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (half_pos ε0) hq1
    obtain ⟨a, ha⟩ := lim i
    refine ⟨Metric.ball a (ε / 2), ?_, ?_⟩
    · refine mem_map.mpr ?_
      filter_upwards [approx i, Metric.tendsto_nhds.mp ha _ (half_pos (half_pos ε0))]
        with n h h'
      have hh := h.trans ((div_le_div_iff_of_pos_right two_pos).mpr hi.le)
      exact (dist_triangle _ _ _).trans_lt
        ((add_lt_add_of_le_of_lt hh h').trans_eq (add_halves _))
    · exact fun y hy z hz => (dist_triangle_right y z a).trans_lt
        ((add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz)).trans_eq (add_halves _))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨a, ha, lt_of_le_of_lt ?_ (half_lt_self one_pos)⟩
  exact le_of_tendsto (ha.dist tendsto_const_nhds) (by simpa only [x0, pow_zero] using approx 0)

end

open scoped FastNormed FastBox FastBoxCLM
local notation "End" => ℂ →L[ℝ] ℂ

def rot (ζ : Circle) : End := ContinuousLinearMap.mul ℝ ℂ ζ

lemma norm_rot (ζ : Circle) : ‖rot ζ‖ = 1 :=
  ((ContinuousLinearMap.mulₗᵢ ℝ ℂ).norm_map (ζ : ℂ)).trans (Circle.norm_coe _)

lemma rot_one : rot 1 = 1 := ContinuousLinearMap.ext fun z => one_mul z

lemma rot_mul (ζ η : Circle) : rot (ζ * η) = rot ζ * rot η :=
  ContinuousLinearMap.ext fun z => mul_assoc (ζ : ℂ) (η : ℂ) z

lemma rot_cancel (ζ : Circle) (z) : rot ζ (rot ζ⁻¹ z) = z := by
  rw [← mul_apply_eq_comp, ← rot_mul, mul_inv_cancel, rot_one]
  rfl

lemma rot_err (m : End) {a ζ b : Circle} (h : a * ζ * b = 1) :
    ‖rot a * m * rot b - 1‖ ≤ ‖m - rot ζ‖ := by
  have e : rot a * rot ζ * rot b = 1 := by rw [← rot_mul, ← rot_mul, h, rot_one]
  rw [← e, ← sub_mul, ← mul_sub]
  calc
    _ ≤ ‖rot a‖ * ‖m - rot ζ‖ * ‖rot b‖ :=
      (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
    _ = _ := by rw [norm_rot, norm_rot, mul_one, one_mul]

lemma end_near {a : End} (ha : dist a 1 < 1) : Function.Bijective a := by
  have inj : Function.Injective a := by
    refine (injective_iff_map_eq_zero a).mpr fun x hx => ?_
    by_contra h
    have hv := (a - 1).le_opNorm x
    rw [sub_apply, one_apply_eq_self,
      hx, zero_sub, norm_neg] at hv
    rw [dist_eq_norm] at ha
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) ha).not_ge hv
  exact ⟨inj, LinearMap.surjective_of_injective (f := a.toLinearMap) inj⟩

/-- Products over dwells of even length `2*n`, with geometric control of
deviation from a rotation `ζ`. -/
public structure Twirls (ζ : Circle) (M : ℕ → ℕ → End) (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  bound : ∀ᶠ n in atTop, ∀ i < 2 * n,
    ‖M n i - ContinuousLinearMap.mul ℝ ℂ ζ‖ ≤ (1 - q) / 4 * q ^ min i (2 * n - (i + 1))
  /-- Convergence on the prefix, of any fixed length. -/
  left : ∀ i, ∃ a, Tendsto (fun n => M n i) atTop (𝓝 a)
  /-- … and suffix. -/
  right : ∀ i, ∃ a, Tendsto (fun n => M n (2 * n - (i + 1))) atTop (𝓝 a)

namespace Twirls

-- Products at the two ends with rotation factored out.
def L (ζ : Circle) (M : ℕ → ℕ → End) (n : ℕ) : ℕ → End
  | 0 => 1
  | i + 1 => (rot (ζ ^ (i + 1))⁻¹ * M n i * rot (ζ ^ i)) * L ζ M n i

def R (ζ : Circle) (M : ℕ → ℕ → End) (n : ℕ) : ℕ → End
  | 0 => 1
  | i + 1 => R ζ M n i * (rot (ζ ^ i) * M n (2 * n - (i + 1)) * rot (ζ ^ (i + 1))⁻¹)

variable {ζ : Circle} {M : ℕ → ℕ → End} {q : ℝ}

lemma left_limit (h : Twirls ζ M q) :
    ∃ a, Tendsto (fun n => L ζ M n n) atTop (𝓝 a) ∧ dist a 1 < 1 := by
  apply diagonal_limit h.pos.le h.lt (fun _ => L.eq_1 ..)
  · refine h.bound.mono fun n hn i hi => ?_
    rw [L, ← sub_one_mul]
    have b := hn i (by omega)
    rw [min_eq_left (by omega : i ≤ 2 * n - (i + 1))] at b
    have hb : (ζ ^ (i + 1))⁻¹ * ζ * ζ ^ i = 1 := by rw [mul_assoc, ← pow_succ', inv_mul_cancel]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
      ((rot_err _ hb).trans b) (norm_nonneg _))
  · intro i
    induction i with
    | zero => exact ⟨1, tendsto_const_nhds⟩
    | succ i ih =>
      obtain ⟨_, hx⟩ := ih
      obtain ⟨_, hy⟩ := h.left i
      exact ⟨_, ((tendsto_const_nhds.mul hy).mul tendsto_const_nhds).mul hx⟩

lemma right_limit (h : Twirls ζ M q) :
    ∃ b, Tendsto (fun n => R ζ M n n) atTop (𝓝 b) ∧ dist b 1 < 1 := by
  apply diagonal_limit h.pos.le h.lt (fun _ => R.eq_1 ..)
  · refine h.bound.mono fun n hn i hi => ?_
    rw [R, ← mul_sub_one]
    have b := hn (2 * n - (i + 1)) (by omega)
    have k : min (2 * n - (i + 1)) (2 * n - (2 * n - (i + 1) + 1)) = i := by omega
    rw [k] at b
    have hb : ζ ^ i * ζ * (ζ ^ (i + 1))⁻¹ = 1 := by rw [← pow_succ, mul_inv_cancel]
    exact ((norm_mul_le ..).trans_eq (mul_comm ..)).trans (mul_le_mul_of_nonneg_right
      ((rot_err _ hb).trans b) (norm_nonneg _))
  · intro i
    induction i with
    | zero => exact ⟨1, tendsto_const_nhds⟩
    | succ i ih =>
      obtain ⟨_, hx⟩ := ih
      obtain ⟨_, hy⟩ := h.right i
      exact ⟨_, hx.mul ((tendsto_const_nhds.mul hy).mul tendsto_const_nhds)⟩

lemma factor (ζ : Circle) {n : ℕ} {v : ℕ → ℂ}
    (step : ∀ i < 2 * n, v (i + 1) = M n i (v i)) :
    v (2 * n) = R ζ M n n (rot ((ζ ^ 2) ^ n) (L ζ M n n (v 0))) := by
  have p i (hi : i ≤ n) : v i = rot (ζ ^ i) (L ζ M n i (v 0)) := by
    induction i with
    | zero => rw [L, pow_zero, rot_one, one_apply_eq_self, one_apply_eq_self]
    | succ i ih =>
      rw [L, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, rot_cancel]
      rw [step i (by omega), ih (Nat.le_of_succ_le hi)]
  have s i (hi : i ≤ n) : v (2 * n) = R ζ M n i (rot (ζ ^ i) (v (2 * n - i))) := by
    induction i with
    | zero => rw [R, pow_zero, rot_one, one_apply_eq_self, one_apply_eq_self, Nat.sub_zero]
    | succ i ih =>
      rw [R, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (rot _) (rot _),
        ← rot_mul, inv_mul_cancel, rot_one, one_apply_eq_self,
        mul_apply_eq_comp, ← step _ (by omega : 2 * n - (i + 1) < 2 * n),
        show 2 * n - (i + 1) + 1 = 2 * n - i from by omega]
      exact ih (Nat.le_of_succ_le hi)
  rw [s n le_rfl, show 2 * n - n = n from by omega, p n le_rfl, ← mul_apply_eq_comp (rot _),
    ← rot_mul, pow_two, mul_pow]

end Twirls

/-- Irrational rotations can hit any limiting direction. -/
public lemma exists_rotation_seq {θ : ℝ} (h : Irrational (θ / (2 * π))) (z : Circle) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun n => Circle.exp θ ^ φ n) atTop (𝓝 z) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have c : MapClusterPt (t : AddCircle (2 * π)) atTop (fun n : ℕ => n • (θ : AddCircle (2 * π))) :=
    (mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples (G := AddCircle (2 * π))).mpr
      (AddCircle.denseRange_zsmul_coe_iff.mpr h t)
  obtain ⟨φ, hφ, hφ'⟩ := c.exists_seq_tendsto
  refine ⟨φ, hφ', ?_⟩
  simpa only [Function.comp_def, AddCircle.toCircle_nsmul, AddCircle.toCircle_apply_mk,
    div_self Real.two_pi_pos.ne', one_mul] using (AddCircle.continuous_toCircle.tendsto _).comp hφ

private lemma mul_to {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ z : Circle, c • ((z : ℂ) * u) = v := by
  refine ⟨‖v / u‖, norm_pos_iff.mpr (div_ne_zero hv hu), Circle.exp (v / u).arg, ?_⟩
  rw [Circle.coe_exp, Complex.real_smul, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I,
    div_mul_cancel₀ _ hu]

/-- Tail density of directions for perturbed products. -/
public theorem Twirls.aim {θ q : ℝ} {M : ℕ → ℕ → End}
    (h : Twirls (Circle.exp θ) M q) (irr : Irrational (2 * θ / (2 * π)))
    {v : ℕ → ℕ → ℂ} {x : ℂ}
    (step : ∀ᶠ n in atTop, ∀ i < 2 * n, v n (i + 1) = M n i (v n i))
    (lim : Tendsto (fun n => v n 0) atTop (𝓝 x)) (hx : x ≠ 0) {y : ℂ} (hy : y ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun n => c • v (φ n) (2 * φ n)) atTop (𝓝 y) := by
  obtain ⟨a, ha, ha'⟩ := h.left_limit
  obtain ⟨b, hb, hb'⟩ := h.right_limit
  have han : a x ≠ 0 := (map_ne_zero_iff a (end_near ha').1).mpr hx
  obtain ⟨w, rfl⟩ := (end_near hb').2 y
  have hwn : w ≠ 0 := fun hw => hy (by rw [hw, map_zero])
  obtain ⟨c, hc, z, rfl⟩ := mul_to han hwn
  obtain ⟨φ, hφ, hz⟩ := exists_rotation_seq irr z
  refine ⟨c, hc, φ, hφ, ?_⟩
  rw [two_mul, Circle.exp_add, ← pow_two] at hz
  rw [map_smul]
  refine Tendsto.const_smul ?_ c
  have : ContinuousEval End ℂ ℂ := ⟨continuous_fst.clm_apply continuous_snd⟩
  have he := (continuous_subtype_val.tendsto z).comp hz
  have hv := (hb.comp hφ).eval (he.mul ((ha.eval lim).comp hφ))
  exact hv.congr' ((hφ.eventually step).mono fun _ hs => (factor _ hs).symm)

open Euler Real ContinuousLinearMap
open scoped ContDiff

variable {E : PFrame} {t : ℝ}

abbrev Z := Seed ES ℝ

section

local notation "c" => echart E Side.future
local notation "up" => advance E Side.future t c

def mode (E : PFrame) := Hom.center .future E.b E.k₂
def phase (E : PFrame) (t : ℝ) := Hom.freq E.k₂ * t
/-- Complex transverse amplitude (decaying spiral mode). -/
def amp (z : Z) := z.1.2.1

lemma amp_seed (a b : ℝ) (w : W) : amp (seed c a b w) = mode E w.1 := by
  rw [seed, echart_apply]
  rfl

lemma amp_eq (E : PFrame) (z : Z) :
    amp z = mode E (shape (echart E .future) z).1 := by
  rw [← amp_seed z.2.1 z.1.1, seed_shape]

/-- The meridian is invariant at zero spin. -/
lemma stays (he : Spiral E) {z : Z}
    (h : E.StepAt .future t z.2.1 z.1.1 (shape c z))
    (hs : z.1.1 = 0) (hz : amp z = 0) :
    amp (up z) = 0 := by
  have h0 : (shape c z).1 = 0 :=
    (mode E).injective (by rwa [← amp_eq, map_zero])
  have m := h.mirror he.real
  rw [show W.mirror (shape c z) = _ from Prod.ext (neg_eq_self.mpr h0) rfl,
    neg_eq_self.mpr hs] at m
  have h1 : (E.step .future t z.2.1 z.1.1 (shape c z)).1 = 0 :=
    neg_eq_self.mp (congrArg Prod.fst m.symm)
  rw [advance, amp_seed, h1, map_zero]

/-- Normalized amplitude propagation near zero. -/
lemma matrix_field (r : RadialSpec) (he : Spiral E) :
    ∃ A : Z → End, CAt ∞ A 0 ∧
      A 0 = mul ℝ ℂ (Circle.exp (phase E t)) ∧
      ∀ᶠ z in 𝓝 0, z.1.1 = 0 →
        A z (amp z) = exp (t / 2) • amp (up z) := by
  obtain ⟨ha, hr, hu⟩ := linearize E he.good .future t c r
  -- Split off amp as first coordinate; restrict to spin zero.
  let g (p : ℂ × ℝ × Pair) : Z := ((0, p.1, p.2.1), p.2.2)
  let f (p : ℂ × ℝ × Pair) := exp (t / 2) • amp (up (g p))
  have hg : CAt ∞ g (0, 0) :=
    (CAt.const.prodMk (cAt_fst.prodMk cAt_snd.fst)).prodMk cAt_snd.snd
  have hf : CAt ∞ f (0, 0) := CAt.const.smul (hg.jThen (AnalyticAt.cAt ha)).fst.snd.fst
  have i : Tendsto (fun z : ℝ × Pair => ((0 : ℂ), z)) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h0 : ∀ᶠ z in 𝓝 0, f (0, z) = 0 := by
    filter_upwards [i.eventually (hg.continuousAt.eventually hr)] with z h
    unfold f
    rw [stays he h rfl rfl, smul_zero]
  -- Smooth amplitude matrix via Hadamard lemma.
  obtain ⟨M, hM, dM, e⟩ := first_factor hf h0
  have mk : CAt ∞ (fun z : Z => (amp z, z.1.2.2, z.2)) 0 :=
    cAt_fst.snd.fst.prodMk (cAt_fst.snd.snd.prodMk cAt_snd)
  refine ⟨_, mk.jThen hM, ContinuousLinearMap.ext fun x => ?_, ?_⟩
  · -- Its value at zero is given by the pure transverse derivative.
    refine (dM (x, 0)).symm.trans ?_
    have v := Dx.id (0 : ℂ × ℝ × Pair) (x, 0)
    have gv : Dx (0, 0) (x, 0) g (g (x, 0)) :=
      ((Dx.const ..).prodMk (v.fst.prodMk v.snd.fst)).prodMk v.snd.snd
    let w := fderiv ℝ (E.step .future t 0 0) 0 (shape c (g (x, 0)))
    have uv := (hu _).comp (f := g) (x := (0, 0)) gv
    refine (uv.fst.snd.fst.const_smul (exp (t / 2))).eq.trans ?_
    change exp (t / 2) • amp (seed c _ _ w) = Circle.exp (phase E t) * x
    rw [amp_seed, mode, (r.linear he.good .future t _).1.center he.k₂_lt, smul_smul,
      ← exp_add, neg_div, add_neg_cancel, exp_zero, one_smul, Circle.coe_exp]
    change _ * mode E _ = _
    rw [← amp_eq]
    rfl
  · filter_upwards [mk.continuousAt.eventually e] with z hz h0
    refine hz.symm.trans ?_
    unfold f
    rw [show g (amp z, z.1.2.2, z.2) = z from Prod.ext (Prod.ext h0.symm rfl) rfl]

end

variable (d : EDwell E t)

/-- Row in a dwell of length `n`. -/
def row (z : Z) (n i : ℕ) := d.sol (i, ((n - i : ℕ) : ℕ∞)) z

/-- Normalized amplitude at this row. -/
def wave (z : Z) (n i : ℕ) := exp (t / 2) ^ i • amp (row d z n i)

variable {z : Z}

lemma row_bound (hz : ‖z‖ < d.r) (n i) :
    ‖row d z n i‖ ≤ ‖z‖ :=
  (d.decay hz _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ d.q_pos.le d.q_lt.le))

lemma wave_zero (z n) : wave d z n 0 = mode E (d.left n z).1 := by
  rw [wave, amp_eq E, row, pow_zero, one_smul, Nat.sub_zero]
  rfl

lemma wave_last (z n) :
    wave d z n n = exp (t / 2) ^ n • mode E (d.right n z).1 := by
  rw [wave, amp_eq E, row, Nat.sub_self]
  rfl

structure Nice (A : Z → End) (z : Z) : Prop where
  small : ‖z‖ < d.r
  cont {y} : ‖y‖ ≤ ‖z‖ → ContinuousAt A y
  bound (n i : ℕ) : ‖A (row d z n i) - mul ℝ ℂ (Circle.exp (phase E t))‖ ≤
    (1 - d.q) / 4 * d.q ^ min i (n - (i + 1))
  step (h : z.1.1 = 0) (n : ℕ) {i} (hi : i < n) :
    wave d z n (i + 1) = A (row d z n i) (wave d z n i)

lemma smaller {X : Type} [FastBox X] {P : X → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ x : X in 𝓝 0, ∀ y, ‖y‖ ≤ ‖x‖ → P y := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp h
  exact (near_lt ((norm_zero (E := X)).trans_lt hr)).mono fun _ hx y hy =>
    h (Metric.mem_ball.mpr ((dist_zero_right _).trans_lt (hy.trans_lt hx)))

lemma nice (r : RadialSpec) (he : Spiral E) :
    ∃ A, ∀ᶠ z in 𝓝 0, Nice d A z := by
  obtain ⟨A, hA, hA0, h⟩ := matrix_field (t := t) r he
  obtain ⟨C, hC, b⟩ := (hA.differentiableAt (by decide)).isBigO_sub.exists_pos
  have hc : ∀ᶠ z : Z in 𝓝 0, C * ‖z‖ < (1 - d.q) / 4 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by
      change C * ‖(0 : Z)‖ < _
      rw [norm_zero, mul_zero]
      exact div_pos (sub_pos.mpr d.q_lt) (by norm_num)))
  refine ⟨A, ?_⟩
  filter_upwards [near_lt d.zero_lt, smaller hA.ev, smaller h, smaller b.bound, hc]
    with z hz c a b hc
  refine ⟨hz, fun h => (c _ h).continuousAt, ?_, ?_⟩
  · intro n i
    have g := b _ (row_bound d hz n i)
    rw [sub_zero, hA0] at g
    refine (g.trans (mul_le_mul_of_nonneg_left (d.decay hz i _) hC.le)).trans ?_
    rw [mul_comm _ ‖z‖, ← mul_assoc]
    exact mul_le_mul hc.le
      (pow_le_pow_of_le_one d.q_pos.le d.q_lt.le (min_le_min le_rfl
        (Nat.sub_le_sub_left (Nat.le_succ _) _)))
      (pow_nonneg d.q_pos.le _) ((mul_nonneg hC.le (norm_nonneg _)).trans hc.le)
  · intro h0 n i hi
    have spin : (row d z n i).1.1 = 0 := by
      rw [row, d.spin hz, h0, mul_zero]
    have step : advance E .future t (echart E .future) (row d z n i) = row d z n (i + 1) := by
      rw [row, row, show n - i = n - (i + 1) + 1 by omega,
        Nat.cast_add, Nat.cast_one, d.step hz, Nat.cast_add, Nat.cast_one]
    rw [wave, wave, ContinuousLinearMap.map_smul,
      a _ (row_bound d hz n i) spin, step, pow_succ, smul_smul]

lemma even_t : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_mono (fun n => by
    change n ≤ 2 * n
    rw [two_mul]
    exact Nat.le_add_right ..) tendsto_id

variable {A : Z → End} {a : ℕ → Z}

lemma twirls (hz : Nice d A z) (ha : Tendsto a atTop (𝓝 z))
    (hn : ∀ᶠ n in atTop, Nice d A (a n)) :
    Twirls (Circle.exp (phase E t))
      (fun n i => A (row d (a (2 * n)) (2 * n) i)) d.q := by
  have conv (i : ℕ → ℕ) {p q : ℕ∞} (hi : Tendsto (fun n => (i n : ℕ∞)) atTop (𝓝 p))
      (hj : Tendsto (fun n => ((n - i n : ℕ) : ℕ∞)) atTop (𝓝 q)) :
      ∃ B, Tendsto (fun n => A (row d (a (2 * n)) (2 * n) (i (2 * n)))) atTop (𝓝 B) := by
    have h : Tendsto (fun n => row d (a n) n (i n)) atTop (𝓝 (d.sol (p, q) z)) :=
      (d.conv hz.small (hi.prodMk_nhds hj)).tendsto_apply ha
    have c := hz.cont (le_of_tendsto_of_tendsto h.norm ha.norm
      (hn.mono fun n h => row_bound d h.small n _))
    exact ⟨_, (c.tendsto.comp h).comp even_t⟩
  have sub (i) := ENat.tendsto_natCast_nhds_top.comp (tendsto_sub_atTop_nat i)
  refine ⟨d.q_pos, d.q_lt,
    (even_t.eventually hn).mono fun n h i _ => h.bound _ _,
    fun i => conv (fun _ => i) tendsto_const_nhds (sub i),
    fun i => conv (fun n => n - (i + 1)) (q := ((i + 1 : ℕ) : ℕ∞)) (sub _) ?_⟩
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop (i + 1)).mono fun n hn =>
    congrArg _ (Nat.sub_sub_self hn).symm)

public theorem flex (r : RadialSpec) (he : Spiral E) (d : EDwell E t) : Flex d := by
  obtain ⟨A, hA⟩ := nice d r he
  unfold Flex
  filter_upwards [hA.eventually_nhds] with z hz
  intro hi hx a ha hs w hw
  have n := ha.eventually hz
  have n0 := hz.self_of_nhds
  let v (n : ℕ) := wave d (a (2 * n)) (2 * n)
  have step : ∀ᶠ n in atTop, ∀ i < 2 * n, v n (i + 1) = A (row d (a (2 * n)) (2 * n) i) (v n i) :=
    (even_t.eventually (n.and hs)).mono fun _ h _ hi => h.1.step h.2 _ hi
  have lim : Tendsto (fun n => v n 0) atTop (𝓝 (mode E (d.stable z.1).1)) :=
    Tendsto.congr' (.of_forall fun _ => (wave_zero d _ _).symm)
      (((mode E).continuous.tendsto _).comp
        (((d.conv_left n0.small).tendsto_apply ha).fst_nhds.comp even_t))
  have ne {u} (hu : u ≠ 0) : mode E u ≠ 0 :=
    fun h => hu ((mode E).injective (h.trans (mode E).map_zero.symm))
  obtain ⟨c, hc, φ, hφ, h⟩ := (twirls d n0 ha n).aim hi step lim (ne hx) (ne hw)
  have t' := ((mode E).symm.continuous.tendsto _).comp h
  rw [(mode E).symm_apply_apply] at t'
  refine ⟨fun n => 2 * φ n, fun n => c * exp (t / 2) ^ (2 * φ n), even_t.comp hφ,
    fun _ => mul_pos hc (pow_pos (exp_pos _) _), t'.congr' ?_⟩
  refine .of_forall fun n => ?_
  dsimp only [Function.comp_apply, v]
  rw [wave_last, smul_smul, ContinuousLinearEquiv.map_smul, (mode E).symm_apply_apply]

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
