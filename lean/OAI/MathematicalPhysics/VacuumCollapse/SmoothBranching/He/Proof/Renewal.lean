module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof.Restart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# The renewal argument in signed variables

We assume the one-step energy comparison (see `Trip`), and,
for renewal, the one-step intertwining `Push`.
Here we show how to:

* pass from asymptotic rates to strict bounds on all finite segments
  of some fixed length (`Play.frost`);
* run the fixed-length argument (He4.1–4.2): `SafeAll` with the
  transport inequality `Rolls`, applied with Gårding and masks in
  `Trip.card` → `SafeAll.caps` → string and power estimates;
* obtain the backward chart law and the symbol bounds for
  intertwining near bridges (He5.3; `Rails`, `rails`);
* get the early string bounds in the annular dispersion argument,
  and reduce to its late part in the appropriate frequency regime
  (He5.1; `Frost.early`, `LateSet.growth`);
* organize these inputs and apply the renewal summation
  (He7; `renew`).

Proofs of the one-step estimates and specializations to actual wave
equations are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix FilterAll Ultra.Grow

open Set Filter Micro Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "Z" => PS 3
local notation "Mat " I:arg => Matrix I I ℂ
local notation "Vec " I:arg => (I → ℂ)

section
open Ultra.Extensions
variable {I : Type} [Fintype I]

/-! ## Quadratic comparisons -/

def quad (A : Mat I) (v : Vec I) : ℝ := (star v ⬝ᵥ (A *ᵥ v)).re

section
variable {v : Vec I}

lemma quad_zero_right (A : Mat I) : quad A 0 = 0 := by simp [quad]

lemma quad_zero (v : Vec I) : quad 0 v = 0 := by simp [quad]

lemma quad_smul (c : ℝ) (A : Mat I) (v : Vec I) : quad (c • A) v = c * quad A v := by
  rw [quad, Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re]
  rfl

lemma quad_sub (A B : Mat I) (v : Vec I) : quad (A-B) v = quad A v - quad B v := by
  rw [quad, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  rfl

lemma quad_add (A B : Mat I) (v : Vec I) : quad (A+B) v = quad A v + quad B v := by
  rw [quad, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  rfl

lemma quad_cong (A X : Mat I) (v : Vec I) : quad (Xᴴ * A * X) v = quad A (X *ᵥ v) := by
  rw [quad, quad, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma quad_right (c : ℝ) (A : Mat I) (v : Vec I) : quad A (c • v) = c^2 * quad A v := by
  rw [quad, Matrix.mulVec_smul, star_smul, star_trivial, dotProduct_smul, smul_dotProduct,
    smul_smul, Complex.smul_re, sq]
  rfl

lemma continuous_quad : Continuous (fun x : Mat I × Vec I => quad x.1 x.2) :=
  Complex.continuous_re.comp
    (continuous_snd.star.dotProduct (continuous_fst.matrix_mulVec continuous_snd))

def dimCost (I : Type) [Fintype I] : ℝ := Fintype.card I + 1

lemma dimCost_one : 1 ≤ dimCost I := le_add_of_nonneg_left (Nat.cast_nonneg _)
lemma dimCost_pos : 0 < dimCost I := zero_lt_one.trans_le dimCost_one

lemma dot_bound (v w : Vec I) : ‖v ⬝ᵥ w‖ ≤ dimCost I * (‖v‖ * ‖w‖) := by
  refine (norm_sum_le ..).trans ?_
  have h (i) (_ : i ∈ Finset.univ) : ‖v i * w i‖ ≤ ‖v‖ * ‖w‖ := by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm v _) (norm_le_pi_norm w _)
      (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

lemma mulVec_bound (A : Mat I) (v : Vec I) :
    ‖A *ᵥ v‖ ≤ dimCost I * (‖A‖ * ‖v‖) := by
  have hd := dimCost_pos (I := I)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  refine (dot_bound (A i) v).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hd.le)
  exact norm_le_pi_norm A i

lemma quad_bound (A : Mat I) (v : Vec I) :
    |quad A v| ≤ dimCost I ^ 2 * ‖A‖ * ‖v‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((dot_bound (star v) (A *ᵥ v)).trans ?_)
  rw [norm_star]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mulVec_bound A v) (norm_nonneg _)) dimCost_pos.le).trans_eq ?_
  ring

lemma unit_vector (hv : v ≠ 0) : ∃ u, ‖u‖ = 1 ∧ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  have hn := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ‖v‖, hn, (smul_inv_smul₀ hn.ne' _).symm⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']

variable [DecidableEq I]

lemma quad_one (v : Vec I) : quad 1 v = ∑ i, ‖v i‖^2 := by
  simp only [quad, Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply,
    ← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma quad_nonneg (v : Vec I) : 0 ≤ quad 1 v := by
  rw [quad_one]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma sq_le_quad (v : Vec I) : ‖v‖ ^ 2 ≤ quad 1 v := by
  rw [← Real.le_sqrt (norm_nonneg _) (quad_nonneg _),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (quad_nonneg _), quad_one]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)

lemma quad_pos (hv : v ≠ 0) : 0 < quad 1 v :=
  (pow_pos (norm_pos_iff.mpr hv) _).trans_le (sq_le_quad v)

lemma quad_one_le (v : Vec I) : quad 1 v ≤ dimCost I * ‖v‖ ^ 2 := by
  rw [quad, Matrix.one_mulVec]
  simpa only [norm_star, sq] using (Complex.re_le_norm _).trans (dot_bound (star v) v)

end

variable [DecidableEq I]

/-- Euclidean operator norm upper bound. -/
structure Clip (A : Mat I) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  bound (v : Vec I) : quad 1 (A *ᵥ v) ≤ c^2 * quad 1 v

def price (A : Mat I) : ℝ := dimCost I ^ 2 * ‖A‖

omit [DecidableEq I] in
lemma continuous_price : Continuous (price (I := I)) :=
  continuous_const.mul continuous_norm

namespace Clip

variable {A B : Mat I} {c d : ℝ}

lemma mono (h : Clip A c) (hle : c ≤ d) : Clip A d :=
  ⟨h.nonneg.trans hle, fun v => (h.bound v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.nonneg hle _) (quad_nonneg _))⟩

lemma mul (ha : Clip A c) (hb : Clip B d) : Clip (A * B) (c * d) := by
  refine ⟨mul_nonneg ha.nonneg hb.nonneg, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, mul_pow, mul_assoc]
  exact (ha.bound _).trans (mul_le_mul_of_nonneg_left (hb.bound _) (sq_nonneg _))

lemma scalar (h : Clip A c) (hd : 0 ≤ d) : Clip (d • A) (d*c) := by
  refine ⟨mul_nonneg hd h.nonneg, fun v => ?_⟩
  rw [Matrix.smul_mulVec, quad_right, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound _) (sq_nonneg _)

lemma norm_le (h : Clip A c) : ‖A‖ ≤ c := by
  refine (Matrix.norm_le_iff h.nonneg).mpr fun i j => ?_
  let v : Vec I := Pi.single j 1
  have eq : quad 1 v = 1 := by
    rw [quad_one, Finset.sum_eq_single j] <;> simp +contextual [v]
  have le := h.bound v
  rw [eq, mul_one] at le
  have hm : (A *ᵥ v) i = A i j := by simp [v]
  rw [← hm]
  exact (norm_le_pi_norm _ _).trans (le_of_sq_le_sq ((sq_le_quad _).trans le) h.nonneg)

lemma at_price (A : Mat I) : Clip A (price A) := by
  unfold price
  refine ⟨by positivity, fun v => ?_⟩
  refine (quad_one_le _).trans ?_
  have hd : dimCost I ≤ dimCost I ^ 2 := le_self_pow₀ dimCost_one (by decide)
  refine (mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) (mulVec_bound A v) 2)
    (sq_nonneg _) (sq_nonneg _)).trans ?_
  rw [← mul_pow, ← mul_assoc, ← sq, ← mul_assoc, mul_pow _ ‖v‖]
  exact mul_le_mul_of_nonneg_left (sq_le_quad _) (sq_nonneg _)

end Clip

/-! ## Reference flow and its iterates -/

structure Play (T : Set ℝ) (P : ℝ) (p : ℝ → Z → ℝ) (l : ℝ → Z → Mat I) : Prop where
  period : 1 ≤ P
  sub : Icc 0 P ⊆ T
  ham : Hamilton T 40000 p
  path : HPath T 40000 0 l

variable {T : Set ℝ} {P : ℝ} {p : ℝ → Z → ℝ} {l : ℝ → Z → Mat I}
variable {r : ℝ} {z : Z} {E : Set Sky}

namespace Play

variable (h : Play T P p l)
include h

section
omit [DecidableEq I]
lemma pos : 0 < P := zero_lt_one.trans_le h.period
lemma start : 0 ∈ T := h.sub ⟨le_rfl, h.pos.le⟩
lemma stop : P ∈ T := h.sub ⟨h.pos.le, le_rfl⟩

lemma nz (hz : z.2 ≠ 0) : (hop P p z).2 ≠ 0 :=
  h.ham.ray_ne h.start hz h.stop

lemma nz_iter (hz : z.2 ≠ 0) (n : ℕ) : ((hop P p)^[n] z).2 ≠ 0 := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.nz ih

lemma rewind (hz : z.2 ≠ 0) : hopBack P p (hop P p z) = z :=
  h.ham.ray_back h.start hz h.stop

lemma undo (hz : z.2 ≠ 0) : hop P p (hopBack P p z) = z :=
  h.ham.ray_back h.stop hz h.start

lemma prev_nz (hz : z.2 ≠ 0) : (hopBack P p z).2 ≠ 0 :=
  h.ham.ray_ne h.stop hz h.start

lemma rewind_iter (hz : z.2 ≠ 0) (n : ℕ) : (hopBack P p)^[n] ((hop P p)^[n] z) = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      h.rewind (h.nz_iter hz n), ih]

lemma ray_sky {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    Descends (fun z => sky (ray p s z t)) :=
  descends_hclass ((h.ham.path_pull ht (sky_hclass _)).slice hs)

lemma desc : Descends (fun z => sky (hop P p z)) :=
  h.ray_sky h.start h.stop

lemma prev : Descends (fun z => sky (hopBack P p z)) :=
  h.ray_sky h.stop h.start

lemma near_iter (hz : z.2 ≠ 0) {w : Hy Z} (hw : Near (𝓝 (sky z)) (sky w)) (n : ℕ) :
    Near (𝓝 (sky ((hop P p)^[n] z))) (sky ((hop P p)^[n] w)) := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact h.desc.near (h.nz_iter hz n) ih

lemma near_back (hz : z.2 ≠ 0) {w : Hy Z} (hw : Near (𝓝 (sky z)) (sky w)) (n : ℕ) :
    Near (𝓝 (sky ((hopBack P p)^[n] z))) (sky ((hopBack P p)^[n] w)) := by
  induction n generalizing z w with
  | zero => exact hw
  | succ n ih => exact ih (h.prev_nz hz) (h.prev.near hz hw)

end

lemma pay_class : HClass 40000 0 (pay P p l) :=
  (h.ham.path_amp h.path h.stop).slice h.start

lemma haul_class (n : ℕ) : HClass 40000 0 (fun z => haul P p l z n) := by
  induction n with
  | zero => simp only [haul_zero]; exact .const _
  | succ n ih =>
    simp only [haul_cons]
    exact ((((h.ham.path_pull h.stop ih).slice h.start).mmul h.pay_class).order (zero_add _))

private lemma brief (K : ℕ) (q : ℝ) (hq : 0 < q) :
    ∃ C, 1 ≤ C ∧ ∀ n ≤ K, ∀ z : Z, z.2 ≠ 0 → Clip (haul P p l z n) (C*q^n) := by
  have d := descends_hclass h.pay_class
  obtain ⟨M, hM⟩ := compact_live.bddAbove_image
    (continuous_price.comp_continuousOn d.continuousOn)
  let A := max 1 (M/q)
  have ha : 1 ≤ A := le_max_left ..
  have e (z : Z) (hz : z.2 ≠ 0) : Clip (pay P p l z) (A*q) :=
    (Clip.at_price _).mono
      ((hM ⟨_, live hz, congrArg price (d.val hz)⟩).trans
        ((div_le_iff₀ hq).mp (le_max_right ..)))
  refine ⟨A^K, one_le_pow₀ ha, fun n hn z hz => ?_⟩
  suffices Clip (haul P p l z n) ((A*q)^n) by
    exact this.mono (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hn) (by positivity))
  clear hn
  induction n with
  | zero => rw [haul_zero, pow_zero]; exact ⟨zero_le_one, fun _ => by simp⟩
  | succ n ih =>
    rw [haul_succ, pow_succ']
    exact (e _ (h.nz_iter hz n)).mul ih

/-- From variable blocks to arbitrary segments.
The estimate on each interior block uses a common target exponent
r; the initial and final K steps can be paid crudely. -/
lemma blocks (r : ℝ) (K : ℕ) :
    ∃ C, ∀ (z : Z), z.2 ≠ 0 → ∀ n : ℕ,
      (∀ j, K ≤ j → j + K ≤ n → ∃ a : ℕ, 0 < a ∧ a ≤ K ∧
        Clip (haul P p l ((hop P p)^[j] z) a) (factor P r ^ a)) →
      Clip (haul P p l z n) (C * factor P r ^ n) := by
  set q := factor P r
  have hq := factor_pos P r
  obtain ⟨C, hc, brief⟩ := h.brief K q hq
  refine ⟨C*C, fun z hz n step => ?_⟩
  rcases le_total n K with hn | hn
  · exact (brief n hn z hz).mono (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans hc) hc) (pow_nonneg hq.le _))
  have aux (m j : ℕ) (he : j+m = n) (hj : K ≤ j) :
      Clip (haul P p l ((hop P p)^[j] z) m) (C*q^m) := by
    induction m using Nat.strong_induction_on generalizing j with | h m ih =>
      rcases le_total m K with hm | hm
      · exact brief m hm _ (h.nz_iter hz j)
      obtain ⟨a, ha, ha', b⟩ := step _ hj (by omega)
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (ha'.trans hm)
      rw [haul_add, ← Function.iterate_add_apply, pow_add, mul_comm (q^a), ← mul_assoc]
      exact (ih t (by omega) (a+j) (by omega) (by omega)).mul b
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [haul_add, pow_add, mul_comm (q^K), mul_mul_mul_comm]
  exact (aux t K rfl le_rfl).mul (brief K le_rfl z hz)

omit [DecidableEq I] in
lemma beat {s : ℝ} (hr : s < r) (C : ℝ) :
    ∃ n : ℕ, 0 < n ∧ C * factor P s ^ n < factor P r ^ n := by
  have e := (one_lt_div (factor_pos ..)).mpr (factor_mono h.pos hr)
  obtain ⟨n, hn, hc⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (tendsto_pow_atTop_atTop_of_one_lt e (eventually_gt_atTop C))).exists
  change C < (_ / _)^n at hc
  rw [div_pow] at hc
  exact ⟨n, hn, (lt_div_iff₀ (pow_pos (factor_pos ..) _)).mp hc⟩

omit [DecidableEq I] in
private lemma drop (g : ℕ → Mat I)
    (h' : ∃ s < r, ∃ C, ∀ n, ‖g n‖ ≤ C * Real.exp (s * n * P)) :
    ∃ n, 0 < n ∧ price (g n) < factor P r ^ n := by
  obtain ⟨s, hs, C, hc⟩ := h'
  obtain ⟨n, hn, e⟩ := h.beat hs (dimCost I ^ 2 * C)
  rw [mul_assoc, ← exp_eq, ← mul_assoc s] at e
  exact ⟨n, hn, (mul_le_mul_of_nonneg_left (hc n) (sq_nonneg _)).trans_lt e⟩

private lemma fixed_haul (hz : z.2 ≠ 0) (hf : sky (hop P p z) = sky z) (n : ℕ) :
    haul P p l z n = pay P p l z ^ n := by
  induction n with
  | zero => rw [haul_zero, pow_zero]
  | succ n ih =>
    rw [haul_cons, pow_succ, ← ih]
    exact congrArg (· * _) ((descends_hclass (h.haul_class n)).eq hz hf)

lemma captured (hc : Captured P p l E r) : Decays P p l E r := by
  refine ⟨hc.compact, fun {z} hz => ?_⟩
  obtain ⟨y, hy, e⟩ := hc.lands hz
  obtain ⟨r', hr', hb⟩ := hy.bound
  obtain ⟨s, hs, hs'⟩ := exists_between hr'
  obtain ⟨a, ha, hd⟩ := h.drop (haul P p l y)
    ⟨_, hs, by simpa only [h.fixed_haul hy.nz hy.fixed]⟩
  have hg := continuous_price.continuousAt.tendsto.comp
    ((descends_hclass (h.haul_class a)).tendsto hy.nz e)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hg.eventually (gt_mem_nhds hd))
  obtain ⟨C, hC⟩ := h.blocks s (max a J)
  refine ⟨s, hs', C, fun n => ?_⟩
  rw [mul_assoc, exp_eq]
  exact (hC z hz.nz n (fun j hj _ =>
    ⟨a, ha, le_max_left .., (Clip.at_price _).mono (hJ j ((le_max_right ..).trans hj)).le⟩)).norm_le

end Play

lemma fat (E : Set Sky) {δ : ℝ} (hd : 0 < δ) :
    E ⊆ interior (Metric.cthickening δ E) :=
  (Metric.self_subset_thickening hd E).trans (Metric.thickening_subset_interior_cthickening ..)

lemma thin {x : Sky} {y : Hy Sky}
    (h : IsClosed E) {δ : Hy ℝ} (hd : Near (𝓝 0) δ)
    (hy : Near (𝓝 x) y) (hm : Ev (y ∈ Metric.cthickening δ E)) :
    x ∈ E := by
  rw [← h.closure_eq, ← Metric.cthickening_zero, Metric.mem_cthickening_iff]
  exact le_of_tendsto_of_tendsto (Metric.continuous_infEDist.continuousAt.tendsto.comp hy)
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd)
    (hm.mono Metric.mem_cthickening_iff.mp)

lemma tiny : ∃ δ : Hy ℝ, Near (𝓝 0) δ ∧ Ev (0 < δ) := by
  obtain ⟨δ,hd⟩ := exists_near (𝓝[>] (0 : ℝ))
  exact ⟨δ, tendsto_nhdsWithin_iff.mp hd⟩

/-- Segment with restricted seam after each step. -/
def Meets (P : ℝ) (p : ℝ → Z → ℝ) (V : ℕ → Set Sky) (z : Z) (n : ℕ) : Prop :=
  ∀ i < n, sky ((hop P p)^[i+1] z) ∈ V i

namespace Meets

variable {V V' : ℕ → Set Sky} {n : ℕ}

lemma mono (h : Meets P p V z n) (hs : ∀ i < n, V i ⊆ V' i) :
    Meets P p V' z n :=
  fun i hi => hs _ hi (h i hi)

lemma end_at (h : Meets P p (fun _ => E) z n) {j : ℕ} (hj : 0 < j) (hle : j ≤ n) :
    sky ((hop P p)^[j] z) ∈ E := by
  cases j with
  | zero => omega
  | succ _ => exact h _ hle

end Meets

private def span (P : ℝ) (p : ℝ → Z → ℝ) (E : Set Sky) (K : ℕ) (z : Z) : Prop :=
  ∀ i < K, sky ((hop P p)^[i] z) ∈ E ∧ sky ((hopBack P p)^[i] z) ∈ E

namespace Play

variable (h : Play T P p l)
include h

omit [DecidableEq I] in
private lemma center {n j K : ℕ} (hz : z.2 ≠ 0)
    (hm : Meets P p (fun _ => E) z n) (hj : K ≤ j) (hn : j+K ≤ n) :
    span P p E K ((hop P p)^[j] z) := by
  intro i hi
  constructor
  · rw [← Function.iterate_add_apply]
    exact hm.end_at (by omega) (by omega)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (hi.le.trans hj)
    rw [Function.iterate_add_apply, h.rewind_iter (h.nz_iter hz t)]
    exact hm.end_at (by omega) (by omega)

private lemma collar (hc : Decays P p l E r) :
    ∃ V : Set Sky, IsCompact V ∧ E ⊆ interior V ∧
      ∃ s < r, ∃ K, ∀ z : Z, z.2 ≠ 0 → span P p V K z →
        ∃ a, 0 < a ∧ a ≤ K ∧ Clip (haul P p l z a) (factor P s ^ a) := by
  obtain ⟨K,hK⟩ := exists_near (atTop : Filter ℕ)
  obtain ⟨δ, hd, hd'⟩ := tiny
  let V : Hy (Set Sky) := Metric.cthickening δ E
  suffices Ev (∀ z : Z, z.2 ≠ 0 → span P p V K z →
      ∃ a, 0 < a ∧ a ≤ K ∧ Clip (haul P p l z a) (factor P (r-δ) ^ a)) by
    obtain ⟨_, hi, e⟩ := (hd'.and this).exists
    exact ⟨V, hc.compact.cthickening, fat E hi, r-δ, sub_lt_self _ hi, K, e⟩
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hg => ?_
  obtain ⟨y, hy, he⟩ := exists_near_sky hz
  have trap : Trapped P p E y :=
    ⟨hy,
     fun n => thin hc.compact.isClosed hd (h.near_iter hy he n)
       ((hg.and (hK.ev (eventually_gt_atTop n))).mono fun e => (e.1 n e.2).1),
     fun n => thin hc.compact.isClosed hd (h.near_back hy he n)
       ((hg.and (hK.ev (eventually_gt_atTop n))).mono fun e => (e.1 n e.2).2)⟩
  obtain ⟨a, ha, he'⟩ := h.drop _ (hc.decay trap)
  have le : Ev (price (haul P p l z a) < factor P (r-δ)^a) := by
    have hy' := continuous_price.continuousAt.tendsto.comp
      ((descends_hclass (h.haul_class a)).tendsto hy he)
    have hb : Near (𝓝 (factor P r ^ a)) (factor P (r-δ) ^ a) := by
      simpa only [factor, sub_zero] using!
        ((((tendsto_const_nhds (x := r)).sub hd).mul_const P).rexp.pow a)
    exact hy'.eventually_lt hb he'
  filter_upwards [hK.ev (eventually_ge_atTop a), le] with i hi hg
  exact ⟨a, ha, hi, (Clip.at_price _).mono hg.le⟩

end Play

/-- A strict block bound on rays meeting after each step.
The masking set need not itself be compact for this predicate. -/
def Frost (P : ℝ) (p : ℝ → Z → ℝ) (l : ℝ → Z → Mat I) (E : Set Sky) (r : ℝ) : Prop :=
  ∃ s < r, ∃ n, 0 < n ∧ ∀ z : Z, z.2 ≠ 0 →
    Meets P p (fun _ => E) z n → Clip (haul P p l z n) (factor P s ^ n)

namespace Frost

lemma strict (h : Frost P p l E r) : ∃ s < r, Frost P p l E s :=
  let ⟨_, hr, h⟩ := h
  let ⟨_, hs, hs'⟩ := exists_between hr
  ⟨_, hs', _, hs, h⟩

lemma mono (h : Frost P p l E r) {r' : ℝ} (hr : r ≤ r') : Frost P p l E r' :=
  let ⟨_, hs, h⟩ := h
  ⟨_, hs.trans_le hr, h⟩

lemma subset (h : Frost P p l E r) {V} (hv : V ⊆ E) : Frost P p l V r :=
  let ⟨_, hs, _, hn, h⟩ := h
  ⟨_, hs, _, hn, fun z hz hm => h z hz (hm.mono fun _ _ => hv)⟩

end Frost

lemma Play.frost (h : Play T P p l) (hc : Decays P p l E r) :
    ∃ V, IsCompact V ∧ E ⊆ interior V ∧ Frost P p l V r := by
  obtain ⟨V, hv, hv', s, hs, K, g⟩ := h.collar hc
  obtain ⟨t, ht, ht'⟩ := exists_between hs
  obtain ⟨C, hC⟩ := h.blocks s K
  obtain ⟨n, hn, e⟩ := h.beat ht C
  refine ⟨V, hv, hv', t, ht', n, hn, fun z hz hm => ?_⟩
  exact (hC z hz n (fun j hj hn =>
    g _ (h.nz_iter hz j) (h.center hz hm hj hn))).mono e.le

lemma Play.decays (h : Play T P p l) (he : IsCompact E) (hf : Frost P p l E r) :
    Decays P p l E r := by
  obtain ⟨s, hs, K, hk, g⟩ := hf
  obtain ⟨C, hC⟩ := h.blocks s K
  refine ⟨he, fun {z} hz => ⟨s, hs, C, fun n => ?_⟩⟩
  rw [mul_assoc, exp_eq]
  exact (hC z hz.nz n (fun j _ _ =>
    ⟨K, hk, le_rfl, g _ (h.nz_iter hz.nz j) (fun i _ => by
      rw [← Function.iterate_add_apply]; exact hz.forward _)⟩)).norm_le

/-! ## Finite safe strings

The sharp estimate will work by recursively moving a terminal energy
test back along a finite string. The test is a tag (scalar cutoff)
times a positive definite target. Safety says that cumulative transport,
on any eligible segment ending in the active region, has a strict
bound in the terminal target metric.

Here is why we have room at each backward step. Enlarge the region
slightly and tag it smoothly, with tag 1 on the old region of interest.
Use this tag pulled back, and the target also transported, inflated
slightly. By compactness we can ensure safety at the shorter length.
-/

structure Tag (f : Z → ℝ) : Prop where
  smooth : HClass 40000 0 f
  nonneg {y : Z} : y.2 ≠ 0 → 0 ≤ f y
  le {y : Z} : y.2 ≠ 0 → f y ≤ 1

lemma Tag.one : Tag (fun _ => 1) := ⟨.const _, fun _ => zero_le_one, fun _ => le_rfl⟩

lemma tag_pair {D : Set Sky} (he : IsClosed E) (hd : IsClosed D) (h : Disjoint E D) :
    ∃ f, Tag f ∧ (∀ z, sky z ∈ E → f z = 1) ∧ (∀ z, sky z ∈ D → f z = 0) := by
  obtain ⟨χ, hc, hb, h₁, h₀⟩ := PDE.exists_contDiff_cutoff_of_isClosed he hd h
  refine ⟨fun z => χ (sky z), ⟨hclass_comp_sky ?_, fun _ => (hb _).1, fun _ => (hb _).2⟩,
    fun _ hz => subset_of_mem_nhdsSet h₁ hz, fun _ hz => subset_of_mem_nhdsSet h₀ hz⟩
  exact fun _ _ => hc.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

structure Bright (A : Mat I) : Prop where
  herm : Aᴴ = A
  pos {v} : v ≠ 0 → 0 < quad A v

structure Target (A : Z → Mat I) : Prop where
  smooth : HClass 40000 0 A
  bright {y : Z} : y.2 ≠ 0 → Bright (A y)

section
variable {A : Mat I}

omit [DecidableEq I] in
lemma Bright.nonneg (h : Bright A) (v : Vec I) : 0 ≤ quad A v := by
  by_cases hv : v = 0
  · rw [hv, quad_zero_right]
  exact (h.pos hv).le

lemma Bright.cong (h : Bright A) {X Y : Mat I} (hi : Y * X = 1) :
    Bright (Xᴴ * A * X) := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h.herm,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
  · intro v hv
    rw [quad_cong]
    apply h.pos
    intro hn
    apply hv
    rw [← Matrix.one_mulVec v, ← hi, ← Matrix.mulVec_mulVec, hn, Matrix.mulVec_zero]

omit [DecidableEq I] in
lemma Bright.smul (h : Bright A) {s : ℝ} (hs : 0 < s) : Bright (s • A) :=
  ⟨by rw [Matrix.conjTranspose_smul, h.herm, star_trivial],
    fun hv => by rw [quad_smul]; exact mul_pos hs (h.pos hv)⟩

end

lemma Target.one : Target (I := I) (fun _ => 1) :=
  ⟨.const _, fun _ => ⟨Matrix.conjTranspose_one, quad_pos⟩⟩

section
variable (P p l)

/-- Slightly inflating (`t > 1`) and rolling in a mask cost `μ`. -/
def bill (μ t : ℝ) (A : Z → Mat I) (z : Z) : Mat I :=
  (t*μ^2) • rayCong p l P A 0 z

def tally (μ : ℝ) (n : ℕ) (A : Z → Mat I) (z : Z) (v : Vec I) : ℝ :=
  (μ^n)^2 * quad (A ((hop P p)^[n] z)) (haul P p l z n *ᵥ v)

def Safe (μ : ℝ) (V : ℕ → Set Sky) (c : ℝ) (n : ℕ) (A : Z → Mat I) (C : Set Sky) : Prop :=
  ∀ z : Z, z.2 ≠ 0 → Meets P p V z n → sky ((hop P p)^[n] z) ∈ C →
    ∀ v, v ≠ 0 → tally P p l μ n A z v < c^2 * quad 1 v

end

variable {A : Z → Mat I} {μ t : ℝ}

lemma Play.bright (h : Play T P p l) (ha : Target A)
    {s : ℝ} (hs : s ∈ T) (hz : z.2 ≠ 0) :
    Bright (rayCong p l P A s z) :=
  (ha.bright (h.ham.ray_ne hs hz h.stop)).cong (h.ham.amp_left h.path hs hz h.stop)

lemma Play.bill (h : Play T P p l) (ha : Target A) (hp : 0 < μ) (ht : 0 < t) :
    Target (bill P p l μ t A) :=
  ⟨((h.ham.path_cong h.path h.stop ha.smooth).slice h.start).const_smul _,
   fun hz => (h.bright ha h.start hz).smul (mul_pos ht (pow_pos hp _))⟩

omit [DecidableEq I] in
lemma Play.tag (h : Play T P p l) {f : Z → ℝ} (hf : Tag f) :
    Tag (f ∘ hop P p) :=
  ⟨(h.ham.path_pull h.stop hf.smooth).slice h.start,
    fun hz => hf.nonneg (h.nz hz), fun hz => hf.le (h.nz hz)⟩

variable {n : ℕ}

private lemma paid (v : Vec I) :
    tally P p l μ n (bill P p l μ t A) z v =
      t * tally P p l μ (n+1) A z v := by
  simp only [tally, bill, quad_smul, rayCong, quad_cong, Matrix.mulVec_mulVec,
    haul_succ, Function.iterate_succ_apply', pow_succ, mul_pow]
  unfold pay hop
  ac_rfl

private lemma cash_smul (v : Vec I) (d : ℝ) :
    tally P p l μ n A z (d • v) = d^2 * tally P p l μ n A z v := by
  rw [tally, Matrix.mulVec_smul, quad_right, tally, mul_left_comm]

private lemma Play.cash (h : Play T P p l) (ha : Target A)
    (hz : z.2 ≠ 0) {w : Hy Z} (hw : Near (𝓝 (sky z)) (sky w))
    {u : Vec I} {v : Hy (Vec I)} (hv : Near (𝓝 u) v) :
    Near (𝓝 (tally P p l μ n A z u)) (tally P p l μ n A w v) := by
  have h₁ := (descends_hclass ha.smooth).near (h.nz_iter hz n) (h.near_iter hz hw n)
  have h₂ := (descends_hclass (h.haul_class n)).tendsto hz hw
  have h₃ := (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp
    (h₂.prodMk_nhds hv)
  have h₄ := continuous_quad.continuousAt.tendsto.comp (Tendsto.prodMk_nhds h₁ h₃)
  exact h₄.const_mul ((μ^n)^2)

variable {V : ℕ → Set Sky} {C : Set Sky} {c : ℝ}

private lemma buffer (h : Play T P p l) (ha : Target A) (hc : IsClosed C)
    (hv : ∀ i < n+1, IsClosed (V i))
    (hs : Safe P p l μ V c (n+1) A C) :
    ∃ t > 1, ∃ B, IsClosed B ∧ C ∩ V n ⊆ interior B ∧
      ∀ w : Z, w.2 ≠ 0 → Meets P p V w n → sky ((hop P p)^[n+1] w) ∈ B →
        ∀ v, v ≠ 0 → t * tally P p l μ (n+1) A w v < c^2 * quad 1 v := by
  obtain ⟨δ, hd, hd'⟩ := tiny
  let B : Hy (Set Sky) := Metric.cthickening δ (C ∩ V n)
  suffices Ev (∀ w : Z, w.2 ≠ 0 → Meets P p V w n → sky ((hop P p)^[n+1] w) ∈ B →
      ∀ v, ‖v‖ = 1 → (1+δ) * tally P p l μ (n+1) A w v < c^2 * quad 1 v) by
    obtain ⟨_, hi, e⟩ := (hd'.and this).exists
    refine ⟨_, lt_add_of_pos_right 1 hi, B, Metric.isClosed_cthickening, fat _ hi,
      fun w hw hm hb v hn => ?_⟩
    obtain ⟨u, hu, d, hd, rfl⟩ := unit_vector hn
    rw [cash_smul, quad_right, mul_left_comm, mul_left_comm (c^2)]
    exact mul_lt_mul_of_pos_left (e _ hw hm hb u hu) (pow_pos hd _)
  refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ev_imp.mpr fun hm =>
    ev_imp.mpr fun hb => ev_forall.mpr fun v => ev_imp.mpr fun hn => ?_
  obtain ⟨y, hy, he⟩ := exists_near_sky hw
  have endmem := thin (hc.inter (hv _ (Nat.lt_succ_self _))) hd (h.near_iter hy he (n+1)) hb
  have my : Meets P p V y (n+1) := by
    intro i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi'|rfl
    · exact (hv _ hi).mem_of_tendsto (h.near_iter hy he (i+1))
        (hm.mono fun g => g i hi')
    · exact endmem.2
  obtain ⟨u, hu, hnu⟩ := (isCompact_sphere 0 1).exists_near
    (x := v) (hn.mono fun g => mem_sphere_zero_iff_norm.mpr g)
  have ht : Near (𝓝 (1 : ℝ)) (1+δ) := by simpa using! Tendsto.const_add 1 hd
  have h₁ := Tendsto.mul ht (h.cash (μ := μ) (n := n+1) ha hy he hnu)
  have h₂ := (continuous_quad.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := 1)).prodMk_nhds hnu)).const_mul (c^2)
  exact h₁.eventually_lt h₂ (by
    rw [one_mul]
    exact hs y hy my endmem.1 u
      (norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hu).symm ▸ zero_lt_one)))

lemma Safe.step (h : Play T P p l) (ha : Target A) (hc : IsClosed C)
    (hv : ∀ i < n+1, IsClosed (V i))
    (hs : Safe P p l μ V c (n+1) A C) :
    ∃ t > 1, ∃ D f, IsClosed D ∧ Tag f ∧
      (∀ y, sky y ∈ C ∩ V n → f y = 1) ∧
      (∀ y : Z, y.2 ≠ 0 → f (hop P p y) ≠ 0 → sky y ∈ D) ∧
      Safe P p l μ V c n (bill P p l μ t A) D := by
  obtain ⟨t, ht, _, hb, hi, e⟩ := buffer h ha hc hv hs
  obtain ⟨f, hf, he, he'⟩ := tag_pair (hc.inter (hv n (Nat.lt_succ_self _)))
    isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left hi)
  refine ⟨t, ht, _, f,
    h.desc.continuousOn.preimage_isClosed_of_isClosed compact_live.isClosed hb,
    hf, he, fun y hy hn => ⟨live hy, ?_⟩, fun y hy hm hd v hn => ?_⟩
  · rw [mem_preimage, h.desc.val hy]
    exact interior_subset (by_contra fun g => hn (he' _ g))
  · rw [paid]
    refine e _ hy hm ?_ _ hn
    rw [Function.iterate_succ_apply', ← h.desc.val (h.nz_iter hy n)]
    exact hd.2

def paint (g : Z → ℝ) (A : Z → Mat I) (z : Z) := g z • A z

omit [DecidableEq I] in
lemma Target.paint {g : Z → ℝ} (ha : Target A) (hg : Tag g) :
    HClass 40000 0 (paint g A) :=
  (hg.smooth.smul ha.smooth).order (zero_add _)

/-- The witness tag f in a backward step. -/
def Covers (D : Set Sky) (f g : Z → ℝ) : Prop :=
  ∀ y : Z, y.2 ≠ 0 → sky y ∈ D → g y ≠ 0 → f y = 1

abbrev Energy (I : Type) := (Z → Mat I) → Hy ℝ

section
variable (R : Hy ℝ → Hy ℝ → Prop) (P p l μ)

/-- Transport test across one step. -/
def Rolls (D : Set Sky) (E E' : Energy I) : Prop :=
  ∀ A, Target A → ∀ g, Tag g → ∀ f, Tag f → Covers D f g → ∀ t, 1 < t →
    R (E' (paint g A))
      (E (paint (f ∘ hop P p) (bill P p l μ t A)))

/-- Initial energy comparison rule. -/
def Enters (c : ℝ) (E : Energy I) (r : Hy ℝ) : Prop :=
  ∀ J, HClass 40000 0 J →
    (∀ y : Z, y.2 ≠ 0 → ∀ v, quad (J y) v ≤ c^2 * quad 1 v) → R (E J) r

end

private lemma rolls {R : Hy ℝ → Hy ℝ → Prop}
    (hR : ∀ {x y z : Hy ℝ}, R x y → R y z → R x z)
    (h : Play T P p l) (hp : 0 < μ)
    {E : ℕ → Energy I} {r : Hy ℝ} (hi : Enters R c (E 0) r)
    (hv : ∀ i < n, IsClosed (V i))
    (hr : ∀ i < n, Rolls P p l μ R (V i) (E i) (E (i+1)))
    {g : Z → ℝ} (hg : Tag g) (ha : Target A)
    (hc : IsClosed C) (hm : ∀ y : Z, y.2 ≠ 0 → g y ≠ 0 → sky y ∈ C)
    (hs : Safe P p l μ V c n A C) :
    R (E n (paint g A)) r := by
  induction n generalizing g A C with
  | zero =>
    refine hi _ (ha.paint hg) (fun y hy v => ?_)
    rw [paint, quad_smul]
    by_cases hg' : g y = 0
    · rw [hg', zero_mul]
      exact mul_nonneg (sq_nonneg _) (quad_nonneg _)
    by_cases hn : v = 0
    · rw [hn, quad_zero_right, mul_zero, quad_zero_right, mul_zero]
    have e := hs y hy (fun i hi => by omega) (hm y hy hg') v hn
    refine (mul_le_of_le_one_left ((ha.bright hy).nonneg v) (hg.le hy)).trans ?_
    simpa only [tally, pow_zero, one_pow, one_mul, haul_zero, Matrix.one_mulVec,
      Function.iterate_zero_apply] using e.le
  | succ n ih =>
    obtain ⟨t, ht, _, _, hd, hf, e, e', hs'⟩ := hs.step h ha hc hv
    refine hR (hr n (Nat.lt_succ_self _) _ ha _ hg _ hf
      (fun y hy hV hn => e y ⟨hm y hy hn, hV⟩) t ht) ?_
    exact ih (fun _ e => hv _ (by omega)) (fun _ e => hr _ (by omega))
      (h.tag hf) (h.bill ha hp (zero_lt_one.trans ht)) hd e' hs'

def SafeAll (P : ℝ) (p : ℝ → Z → ℝ) (l : ℝ → Z → Mat I)
    (μ : ℝ) (V : ℕ → Set Sky) (c : ℝ) (n : ℕ) : Prop :=
  Safe P p l μ V c n (fun _ => 1) univ

lemma SafeAll.apply
    (hs : SafeAll P p l μ V c n)
    {R : Hy ℝ → Hy ℝ → Prop}
    (hR : ∀ {x y z : Hy ℝ}, R x y → R y z → R x z)
    (h : Play T P p l) (hp : 0 < μ)
    {E : ℕ → Energy I} {r : Hy ℝ} (hi : Enters R c (E 0) r)
    (hv : ∀ i < n, IsClosed (V i))
    (hr : ∀ i < n, Rolls P p l μ R (V i) (E i) (E (i+1))) :
    R (E n (fun _ => 1)) r := by
  have he : paint (fun _ => 1) (fun _ => (1 : Mat I)) = fun _ => 1 :=
    funext fun _ => one_smul _ _
  rw [← he]
  exact rolls hR h hp hi hv hr .one .one isClosed_univ (fun _ _ _ => trivial) hs

lemma safe_clip (hp : 0 ≤ μ) {q : ℝ}
    (h : ∀ z : Z, z.2 ≠ 0 → Meets P p V z n → Clip (haul P p l z n) q)
    (hc : μ^n * q < c) :
    SafeAll P p l μ V c n := by
  intro y hy hm _ v hv
  have b := h y hy hm
  exact (mul_le_mul_of_nonneg_left (b.bound v) (sq_nonneg (μ^n))).trans_lt (by
    rw [← mul_assoc, ← mul_pow]
    exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hc (mul_nonneg (pow_nonneg hp _) b.nonneg) (by decide))
      (quad_pos hv))

lemma Frost.safe {ε : ℝ} (h : Frost P p l E (r-ε)) (hp : 0 < P) :
    ∃ n, 0 < n ∧ ∃ c, 0 < c ∧ c < factor P r ^ n ∧
      SafeAll P p l (factor P ε) (fun _ => E) c n := by
  obtain ⟨s, hs, n, hn, h⟩ := h
  have lt : factor P ε ^ n * factor P s ^ n < factor P r ^ n := by
    rw [← mul_pow, factor, factor, ← Real.exp_add, ← add_mul]
    exact pow_lt_pow_left₀ (factor_mono hp (lt_sub_iff_add_lt'.mp hs)) (factor_pos ..).le hn.ne'
  obtain ⟨c,hc,hc'⟩ := exists_between lt
  exact ⟨_, hn, _, (mul_pos (pow_pos (factor_pos ..) _) (pow_pos (factor_pos ..) _)).trans hc,
    hc', safe_clip (factor_pos ..).le h hc⟩

/-! ## Persistence via the same test principle on actual rays. -/

variable {q : Hy (ℝ → Z → ℝ)} {m : Hy (ℝ → Z → Mat I)}

def point (z : Hy Z) (v : Hy (Vec I)) : Energy I :=
  fun A => quad (A z) v

/-- Rays of the actual medium obey reference transport tests. -/
def Ride (P : ℝ) (p : ℝ → Z → ℝ) (l : ℝ → Z → Mat I)
    (q : Hy (ℝ → Z → ℝ)) (m : Hy (ℝ → Z → Mat I)) : Prop :=
  ∀ D, ∀ z : Hy Z, Ev (z.2 ≠ 0) → Ev (sky (hop P q z) ∈ D) → ∀ v : Hy (Vec I),
    Rolls P p l 1 (fun x y => Ev (x ≤ y)) D
      (point z v) (point (hop P q z) (pay P q m z *ᵥ v))

lemma Ride.persist (h : Play T P p l) (hf : Frost P p l E r)
    (he : IsCompact E) (hq : Ev (∃ T, Play T P q m)) (hr : Ride P p l q m) :
    Ev (Decays P q m E r) := by
  obtain ⟨s, hs, n, hn, b⟩ := hf
  obtain ⟨t, ht, ht'⟩ := exists_between hs
  have lt := pow_lt_pow_left₀ (factor_mono h.pos ht) (factor_pos ..).le hn.ne'
  let c := factor P t ^ n
  have hs' : SafeAll P p l 1 (fun _ => E) c n :=
    safe_clip zero_le_one b (by rw [one_pow, one_mul]; exact lt)
  suffices Ev (∀ z : Z, z.2 ≠ 0 → Meets P q (fun _ => E) z n →
      ∀ v, quad 1 (haul P q m z n *ᵥ v) ≤ c^2 * quad 1 v) by
    filter_upwards [hq, this] with i hi g
    obtain ⟨_, hi⟩ := hi
    exact hi.decays he ⟨t, ht', n, hn, fun z hz hm =>
      ⟨(pow_pos (factor_pos ..) _).le, g z hz hm⟩⟩
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hm =>
    ev_forall.mpr fun v => ?_
  let F (i : ℕ) := point ((hop P q)^[i] z) (haul P q m z i *ᵥ v)
  refine hs'.apply (R := fun x y => Ev (x ≤ y)) (E := F)
    (fun h₁ h₂ => (h₁.and h₂).mono fun e => e.1.trans e.2) h zero_lt_one ?_
    (fun _ _ => he.isClosed) ?_
  · intro J _ b
    unfold F point
    filter_upwards [hz] with i hi
    rw [haul_zero, Matrix.one_mulVec]
    exact b _ hi v
  · intro i hi
    simp only [F, Function.iterate_succ_apply', haul_succ, ← Matrix.mulVec_mulVec]
    apply hr
    · exact (hq.and hz).mono fun e => e.1.elim fun _ h => h.nz_iter e.2 i
    · exact hm.mono fun h => by simpa only [Function.iterate_succ_apply'] using h i hi

/-! ## Red division -/

variable {R : Set Sky} {S : Set Z} {v : Vanes}

structure Divide (P : ℝ) (p : ℝ → Z → ℝ)
    (V Red Out : Set Sky) : Prop where
  red : IsClosed Red
  out : IsClosed Out
  miss {y : Z} (hy : y.2 ≠ 0) (ho : sky y ∈ Out) : sky (hop P p y) ∉ Red
  cover : closure V ⊆ interior Red ∪ interior Out

lemma Play.divide (h : Play T P p l) (hc : Channel P p l E R S v r)
    {U : Set Sky} (hu : IsClosed U) (hu' : E \ interior R ⊆ interior U) :
    ∃ V, IsOpen V ∧ E ⊆ V ∧
      ∃ Red Out, Divide P p V Red Out ∧ Frost P p l Red r ∧ Out ⊆ U := by
  let X := E ∩ R
  let Y := E \ interior R
  obtain ⟨δ, hd, hd'⟩ := tiny
  have ep : Ev (∀ y : Z, y.2 ≠ 0 → sky y ∈ Metric.cthickening δ Y →
      sky (hop P p y) ∉ Metric.cthickening δ X) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ho =>
      ev_not.mpr fun he => ?_
    obtain ⟨z, hz, hzy⟩ := exists_near_sky hy
    have ho' := thin (hc.compact.diff isOpen_interior).isClosed hd hzy ho
    exact ho'.2 (hc.entry hz ho'.1 (thin hc.red.compact.isClosed hd (h.desc.near hz hzy) he))
  obtain ⟨i, hd, e⟩ := (hd'.and ep).exists
  obtain ⟨D, hD, hD', hf⟩ := h.frost (h.captured hc.red)
  let Red := Metric.cthickening δ X ∩ D
  let Out := Metric.cthickening δ Y ∩ U
  have cov : E ⊆ interior Red ∪ interior Out := by
    rw [interior_inter, interior_inter]
    intro x hx
    by_cases hi : x ∈ interior R
    · have hm : x ∈ X := ⟨hx, interior_subset hi⟩
      exact .inl ⟨fat X hd hm, hD' hm⟩
    · have hm : x ∈ Y := ⟨hx, hi⟩
      exact .inr ⟨fat Y hd hm, hu' hm⟩
  obtain ⟨_, hv, he, hv'⟩ := normal_exists_closure_subset hc.compact.isClosed
    (isOpen_interior.union isOpen_interior) cov
  exact ⟨_, hv, he, Red, Out,
    ⟨Metric.isClosed_cthickening.inter hD.isClosed, Metric.isClosed_cthickening.inter hu,
      fun hy ho hr => e _ hy ho.1 hr.1, hv'⟩, hf.subset inter_subset_right, inter_subset_right⟩

lemma Divide.colors {V Red Out} (h : Divide P p V Red Out) :
    ∃ f, Tag f ∧ ∀ z, sky z ∈ V → (f z ≠ 0 → sky z ∈ Red) ∧ (f z ≠ 1 → sky z ∈ Out) := by
  have hs : closure V \ interior Out ⊆ interior Red :=
    fun _ hz => (h.cover hz.1).resolve_right hz.2
  obtain ⟨f, hf, h₁, h₀⟩ := tag_pair (isClosed_closure.sdiff isOpen_interior)
    isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left hs)
  exact ⟨f, hf, fun z hz =>
    ⟨fun hn => interior_subset (by_contra fun he => hn (h₀ _ he)),
      fun hn => interior_subset (by_contra fun he => hn (h₁ _ ⟨subset_closure hz, he⟩))⟩⟩

lemma outside {l' : ℝ → Z → Mat I} {s}
    (hc : Channel P p l E R S v r) (hs : ∀ z ∈ S, Rate P p l' s z) :
    Captured P p l' (E \ interior R) s where
  compact := hc.compact.diff isOpen_interior
  lands hz :=
    let ⟨z, hz, e⟩ := hc.lands hz
    ⟨z, hs z hz, e⟩

def tilt (p : ℝ → Z → ℝ) (l : ℝ → Z → Mat I) (j : ℝ) (t : ℝ) :=
  sobShift j (p t) (l t)

lemma tilt_zero : tilt p l 0 = l := funext fun _ => sobShift_zero _ _

lemma Play.tilt (h : Play T P p l) (j : ℝ) : Play T P p (tilt p l j) :=
  { h with path := h.ham.path.sobShift h.path j }

lemma tilt_rate (h : Play T P p l) (hz : Rate P p l r z)
    (hf : (hop P p z).2 = z.2) (j : ℝ) :
    Rate P p (tilt p l j) r z := by
  have he : freqRad j (ray p 0 z P) = freqRad j z := congrArg (fun ξ => rad ξ ^ j) hf
  refine ⟨hz.nz, hz.fixed, ?_⟩
  unfold tilt
  rw [pay, h.ham.amp_shift h.path h.start hz.nz h.stop, he,
    div_self (freqRad_pos hz.nz j).ne', one_smul]
  exact hz.bound

/-! ## Scalar transport near bridges

For an observable supported sufficiently close to the bridges,
transported derivatives stay controlled. Only local regularity of rays
near those from the bridges is used, not global control. We include
the argument producing a fixed neighborhood.
-/

structure Route (T : Set ℝ) (P : ℝ) (p : ℝ → Z → ℝ) : Prop where
  period : 1 ≤ P
  sub : Icc 0 P ⊆ T
  ham : Hamilton T 40000 p

omit [DecidableEq I] in
lemma Play.route (h : Play T P p l) : Route T P p := ⟨h.period, h.sub, h.ham⟩

namespace Route

variable (h : Route T P p)
include h

lemma start : 0 ∈ T := h.sub ⟨le_rfl, zero_le_one.trans h.period⟩
lemma stop : P ∈ T := h.sub ⟨zero_le_one.trans h.period, le_rfl⟩
lemma ham20 : Hamilton T 20000 p := h.ham.of_le (by decide) (by decide)

lemma desc {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    Descends (fun z => sky (ray p s z t)) :=
  descends_hclass ((h.ham.path_pull ht (sky_hclass _)).slice hs)

end Route

def Tracks (P : ℝ) (q : Hy (ℝ → Z → ℝ)) :=
  Ev (∃ T, Route T P q)

structure Rails (P : ℝ) (p : ℝ → Z → ℝ) (S : Set Z)
    (q : Hy (ℝ → Z → ℝ)) : Prop where
  ref : ∃ T, Route T P p
  closed : IsClosed (sky '' S)
  tracks : Tracks P q
  approx {z : Z} : z.2 ≠ 0 → sky z ∈ sky '' S → ∀ t ∈ Icc 0 P,
    TendsCAt 100000 uf (fun i => Function.uncurry (@q i)) (Function.uncurry p)
      (t, ray p 0 z t)

namespace Rails

variable (h : Rails P p S q)
include h

private lemma forward {s : ℝ} (hs : s ∈ Icc 0 P) (hz : z.2 ≠ 0) (hz' : sky z ∈ sky '' S)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 P)) (hst : Near (𝓝 s) t)
    {y : Hy Z} (hy : Ev (y.2 ≠ 0)) (e : Near (𝓝 (sky z)) (sky y)) :
    Near (𝓝 (sky (ray p 0 z s))) (sky (ray q 0 y t)) := by
  obtain ⟨_, g⟩ := h.ref
  obtain ⟨w, hw, he⟩ := near_sky_lift hz e (hy.mono live)
  have htend := g.ham.tendsCAt_ray g.start hz (g.sub hs) fun _ hu =>
    (h.approx hz hz' _ ((ordConnected_Icc.uIcc_subset
      ⟨le_rfl, hs.1.trans hs.2⟩ hs) hu)).of_le (by norm_num)
  apply ((htend.near (tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds hw hst))).map
    (continuousAt_sky (g.ham.ray_ne g.start hz (g.sub hs)))).congr
  filter_upwards [h.tracks, ht, he, hy] with i g ht he hy
  obtain ⟨_, g⟩ := g
  exact (g.desc g.start (g.sub ht)).eq hy he

private lemma back {s : ℝ} (hs : s ∈ Icc 0 P) (hz : z.2 ≠ 0)
    (hw : sky (ray p s z 0) ∈ sky '' S) :
    TendsCAt (20000 : ℕ) uf (fun i (x : ℝ × Z) => ray (@q i) x.1 x.2 0)
      (fun x => ray p x.1 x.2 0) (s,z) := by
  obtain ⟨_, g⟩ := h.ref
  have ht := g.ham20.tendsCAt_ray (P := @q) (g.sub hs) hz g.start fun u hu => by
    have hu' := ordConnected_Icc.uIcc_subset hs ⟨le_rfl, hs.1.trans hs.2⟩ hu
    rw [← g.ham.ray_ray (g.sub hs) hz g.start (g.sub hu')]
    exact (h.approx (g.ham.ray_ne (g.sub hs) hz g.start) hw u hu').of_le (by norm_num)
  exact ((tendsCAt_fst (p := (s,z))).prodMk
    (tendsCAt_snd.prodMk (tendsCAt_fixed (c := 0)))).andThen ht

end Rails

private lemma margin (p : Hy (ℝ → Prop))
    (h : ∀ M : Hy ℝ, Near atTop M → Ev (p M)) :
    ∃ M, 0 < M ∧ Ev (p M) := by
  by_contra! hn
  obtain ⟨N, hN, e⟩ := overspill (fun n => ¬p (n+1))
    (fun n => ev_not.mpr (hn _ (by positivity)))
  exact ev_not.mp e (h _ ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).comp hN))

private def unit (y : Z) : Z := (y.1, dir y.2)

private lemma cd_unit (hz : z.2 ≠ 0) : ContDiffAt ℝ (20000 : ℕ) unit z :=
  contDiffAt_fst.prodMk ((contDiffAt_dir hz).comp _ contDiffAt_snd)

private def loft (p : ℝ → Z → ℝ) (x : ℝ × Z) := unit (ray p x.1 x.2 0)

private def LoftBd (P M : ℝ) (p : ℝ → Z → ℝ) (U : Set Sky) : Prop :=
  ∀ t ∈ Icc 0 P, ∀ y ∈ reps 0 1, sky (ray p t y 0) ∈ U →
    jnorm 20000 (loft p) (t,y) ≤ M

private lemma diagonal {X : Type} [TopologicalSpace X]
    {M : Hy ℝ} {y : Hy X} {x : X} {F : Hy (X → ℝ)} {a : ℝ}
    (hf : Tendsto (fun z => @F z.1 z.2) (uf ×ˢ 𝓝 x) (𝓝 a))
    (hy : Near (𝓝 x) y) (h : Near atTop M) :
    Ev (F y ≤ M) := by
  have hx : Near (𝓝 a) (F y) := hf.comp (tendsto_id.prodMk hy)
  exact ((hx.ev (ge_mem_nhds (lt_add_one a))).and
    (h.ev (eventually_ge_atTop (a+1)))).mono fun e => e.1.trans e.2

private lemma Rails.loft_bd (h : Rails P p S q) :
    ∃ U, IsClosed U ∧ sky '' S ⊆ interior U ∧ ∃ M, Ev (LoftBd P M q U) := by
  obtain ⟨M,hM,e⟩ := margin (fun M =>
    LoftBd P M q (Metric.cthickening M⁻¹ (sky '' S))) (by
      intro M hM
      refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_forall.mpr fun y =>
        ev_imp.mpr fun hy => ev_imp.mpr fun hb => ?_
      obtain ⟨s, hs, hst⟩ := isCompact_Icc.exists_near ht
      obtain ⟨z, hz, e⟩ := (compact_reps ..).exists_near hy
      have hn := nz_reps zero_lt_one hz
      have hn' := hy.mono (nz_reps zero_lt_one)
      have ew : Ev ((ray q t y 0).2 ≠ 0) := by
        filter_upwards [h.tracks, ht, hn'] with i g ht hn
        obtain ⟨_, g⟩ := g
        exact g.ham.ray_ne (g.sub ht) hn g.start
      obtain ⟨w, hw, e'⟩ := exists_near_sky ew
      have hsw := thin h.closed (hM.map tendsto_inv_atTop_zero) e' hb
      have eq : sky z = sky (ray p 0 w s) := by
        apply tendsto_nhds_unique (e.map (continuousAt_sky hn))
        refine (h.forward hs hw hsw ht hst ew e').congr ?_
        filter_upwards [h.tracks, ht, hn'] with i g ht hn
        obtain ⟨_, g⟩ := g
        rw [g.ham.ray_back (g.sub ht) hn g.start]
      obtain ⟨_, g⟩ := h.ref
      have eback := (g.desc (g.sub hs) g.start).eq hn eq.symm
      rw [g.ham.ray_back g.start hw (g.sub hs)] at eback
      have j : TendsCAt (20000 : ℕ) uf (fun i => loft (@q i)) (loft p) (s,z) :=
        (h.back hs hn (eback ▸ hsw)).post
          (cd_unit (g.ham.ray_ne (g.sub hs) hn g.start))
      exact diagonal (F := jnorm 20000 (loft q)) (j.tendsto_jnorm le_rfl)
         (Tendsto.prodMk_nhds hst e) hM)
  exact ⟨_, Metric.isClosed_cthickening, fat _ (inv_pos.mpr hM), _, e⟩

variable {b : Budget} {k : ℕ} {U : Set Sky} {f : Hy (Z → ℝ)}

def Rim (b : Budget) (P : ℝ) (k : ℕ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Hy (ℝ → Z → X)) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ Icc 0 P) → ∀ y : Hy Z, Ev (rad y.2 = 1) →
    JetAt b k 1 (Function.uncurry F) (t,y)

private lemma center_deck (hz : rad z.2 = 1) : ∃ i, deckPhase i z ∈ reps 0 1 := by
  refine ⟨fun i => -round (z.1 i), ?_, hz⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  intro i
  change |z.1 i + (-round (z.1 i) : ℤ)| ≤ _
  rw [Int.cast_neg, ← sub_eq_add_neg]
  exact abs_sub_round _

lemma rim_of_reps {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Hy (ℝ → Z → X)}
    (hf : Ev (∃ T, Icc 0 P ⊆ T ∧ IsOpen T ∧ HPath T k 0 F))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 P) → ∀ y : Hy Z, Ev (y ∈ reps 0 1) →
      JetAt b k 1 (Function.uncurry F) (t,y)) :
    Rim b P k F := by
  intro t ht y hy
  obtain ⟨i,hi⟩ := ev_exists.mp (hy.mono center_deck)
  let a : Hy (ℝ × Z) := (0, grid i, 0)
  have j := JetAt.comp_add_left (x := (t,y)) a
    ((h t ht _ hi).congr_point (.of_forall
      ((Prod.ext (zero_add _) (Prod.ext (add_comm ..) (zero_add _))).symm)))
  refine j.congr ?_
  filter_upwards [hf, ht, hy] with r hf ht hy
  obtain ⟨_, hs, ho, hf⟩ := hf
  have hn := rad_pos_iff.mp (hy.symm ▸ zero_lt_one)
  filter_upwards [continuousAt_fst.eventually (ho.mem_nhds (hs ht)),
    continuousAt_snd.snd.eventually_ne hn] with x hx hn
  rw [show a + x = (x.1, deckPhase i x.2) from
    Prod.ext (zero_add _) (Prod.ext (add_comm ..) (zero_add _))]
  exact (hf.deck hx hn i).symm

private lemma Route.cd_back (h : Route T P p) {s : ℝ} (hs : s ∈ T) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ (20000 : ℕ) (fun x : ℝ × Z => ray p x.1 x.2 0) (s,z) :=
  (h.ham20.cd_ray hs hz h.start).comp (f := fun x => (x.1,x.2,0)) (s,z)
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

private lemma loft_rim (g : Tracks P q) {M : ℝ} (hu : IsClosed U)
    (hb : Ev (LoftBd P M q U))
    (hf : Grade b 20000 0 f) (hs : Ev (∀ z : Z, z.2 ≠ 0 → f z ≠ 0 → sky z ∈ U)) :
    Rim b P 20000 (rayPull q 0 f) := by
  apply rim_of_reps
  · filter_upwards [g, hf.1] with i g hf
    obtain ⟨_, g⟩ := g
    exact ⟨_, g.sub, g.ham.isOpen, g.ham20.path_pull g.start hf⟩
  intro t ht y hy
  have hn := hy.mono (nz_reps zero_lt_one)
  by_cases he : Ev (sky (ray q t y 0) ∈ U)
  · have j : JetAt b 20000 1 (loft q) (t,y) := by
      apply JetAt.of_bound (b.of_bound (.const M))
      filter_upwards [g, hb, ht, hn, hy, he] with i g hb ht hn hy he
      obtain ⟨_, g⟩ := g
      exact ⟨(cd_unit (g.ham.ray_ne (g.sub ht) hn g.start)).comp
        (f := fun x => ray q x.1 x.2 0) (t,y) (g.cd_back (g.sub ht) hn),
        hb t ht y hy he⟩
    have eq : Ev (rad (loft q (t,y)).2 = 1) := by
      filter_upwards [g, ht, hn] with i g ht hn
      obtain ⟨_, g⟩ := g
      exact rad_dir (g.ham.ray_ne (g.sub ht) hn g.start)
    apply (j.comp_left (hf.2 _ eq) (.const _)).congr
    filter_upwards [g, ht, hn, hf.1] with i g ht hn hf
    obtain ⟨_, g⟩ := g
    filter_upwards [continuousAt_fst.eventually (g.ham.isOpen.mem_nhds (g.sub ht)),
      continuousAt_snd.snd.eventually_ne hn] with x ht hn
    have hn' := g.ham.ray_ne ht hn g.start
    exact ((descends_hclass hf).eq hn' (sky_dil _
      (inv_pos.mpr (rad_pos_iff.mpr hn')))).symm
  · apply JetAt.zero.congr
    filter_upwards [g, ht, hn, ev_not.mpr he, hs] with i g ht hn he hs
    obtain ⟨_, g⟩ := g
    have c := (continuousAt_sky (g.ham.ray_ne (g.sub ht) hn g.start)).tendsto.comp
      (g.cd_back (g.sub ht) hn).continuousAt.tendsto
    filter_upwards [continuousAt_fst.eventually (g.ham.isOpen.mem_nhds (g.sub ht)),
      continuousAt_snd.snd.eventually_ne hn,
      c.eventually (hu.isOpen_compl.mem_nhds he)] with x ht hn he
    exact by_contra fun ne => he (hs _ (g.ham.ray_ne ht hn g.start) ne)

def Carries (P : ℝ) (q : Hy (ℝ → Z → ℝ)) (U : Set Sky) : Prop :=
  ∀ {b : Budget} {f : Hy (Z → ℝ)}, Grade b 20000 0 f →
    Ev (∀ z : Z, z.2 ≠ 0 → f z ≠ 0 → sky z ∈ U) →
    Rim b P 20000 (rayPull q 0 f)

lemma Rails.carries (h : Rails P p S q) :
    ∃ U, IsOpen U ∧ sky '' S ⊆ U ∧ Carries P q U := by
  obtain ⟨_, hu, he, _, g⟩ := h.loft_bd
  exact ⟨_, isOpen_interior, he, fun hf hs => loft_rim h.tracks hu g hf
    (hs.mono fun h z hz hn => interior_subset (h z hz hn))⟩

variable {L : ℝ} {D : Hy ℝ} {a : Hy Vanes}

private lemma vane {d : ℝ} {y : Z}
    (g : Route T P p) (hv : v.Good) (hz : z.2 ≠ 0) (he : sky y = sky z)
    (h : VaneStep P p v L d z) : VaneStep P p v L d y := by
  have hn : (hop P p z).2 ≠ 0 := g.ham.ray_ne g.start hz g.stop
  have e : sky (hop P p y) = sky (hop P p z) := (g.desc g.start g.stop).eq hz he
  constructor
  · intro i
    rw [(descends_hclass (hv.f i)).eq hn e, h.f i]
    exact Finset.sum_congr rfl fun j _ => by
      rw [(descends_hclass (hv.left i j)).eq hz he, (descends_hclass (hv.f j)).eq hz he]
  · intro i
    rw [(descends_hclass (hv.g i)).eq hz he, h.g i]
    exact Finset.sum_congr rfl fun j _ => by
      rw [(descends_hclass (hv.right i j)).eq hz he, (descends_hclass (hv.g j)).eq hn e]
  · intro i j
    rw [(descends_hclass (hv.left i j)).eq hz he]
    exact h.left i j
  · intro i j
    rw [(descends_hclass (hv.right i j)).eq hz he]
    exact h.right i j
  · rw [(descends_hclass hv.wall).eq hz he, (descends_hclass hv.wall).eq hn e]
    exact h.wall

/-- A fixed collar for the carry, and actual chart laws backwards. -/
lemma rails (h : Play T P p l)
    (hc : Channel P p l E R S v r) (ha : Aligned P p S v L D q a)
    (g : Tracks P q) :
    (∃ U, IsOpen U ∧ sky '' S ⊆ U ∧ Carries P q U) ∧
      NearBridge P q S a L D := by
  have hr : Rails P p S q :=
    ⟨⟨_, h.route⟩, (hc.finite.image _).isClosed, g, fun hz hs _ ht => ha.ham hz hs ht⟩
  refine ⟨hr.carries, fun U ho hu => ?_⟩
  obtain ⟨M,hM,e⟩ := margin (fun M => ∀ y : Z, y.2 ≠ 0 →
    sky y ∈ interior (Metric.cthickening M⁻¹ (sky '' S)) →
    let w := hopBack P q y
    w.2 ≠ 0 ∧ hop P q w = y ∧ sky w ∈ U ∧ VaneStep P q a L D w) (by
      intro M hM
      refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun he => ?_
      obtain ⟨y₀, -, e⟩ := exists_near_sky hy
      obtain ⟨z,hz,ez⟩ := thin hr.closed (hM.map tendsto_inv_atTop_zero) e
        (he.mono fun h => interior_subset h)
      rw [← ez, ← (hc.rate hz).fixed] at e
      have hn := (hc.rate hz).nz
      have hn' := h.nz hn
      obtain ⟨w, hw, ew⟩ := near_sky_lift hn' e (hy.mono live)
      have hb : Near (𝓝 z) (hopBack P q w) := by
        have eq : ray p P (hop P p z) 0 = z := h.rewind hn
        rw [← eq]
        exact (hr.back ⟨h.pos.le,le_rfl⟩ hn' ⟨z, hz, by rw [eq]⟩).near
          (tendsto_const_nhds.prodMk_nhds hw)
      filter_upwards [g, hy, ew, hb.ev (continuousAt_snd.eventually_ne hn),
        (hb.map (continuousAt_sky hn)).ev (ho.mem_nhds (hu ⟨z,hz,rfl⟩)),
        ha.good, ha.step hn ⟨z,hz,rfl⟩ hb] with i g hy ew hn hu hv he
      obtain ⟨_, g⟩ := g
      have eq : sky (hopBack P q w) = sky (hopBack P q y) := (g.desc g.stop g.start).eq hy ew
      exact ⟨g.ham.ray_ne g.stop hy g.start, g.ham.ray_back g.stop hy g.start,
        eq ▸ hu, vane g hv hn eq.symm he⟩)
  exact ⟨_, isOpen_interior, fat _ (inv_pos.mpr hM), e⟩

end

/-! ## Fixed energy comparisons -/

variable {B I : Type} [Fintype B] [Fintype I]

abbrev Oper (B I : Type) := FOp 3 (B × I) (B × I)
abbrev Signed (B I : Type) := FSeq 3 (B × I)
abbrev Canon (B I : Type) := B → Z → Mat I

local notation "gain" => (94/100 : ℝ)

def inspectOp (J : Oper B I) (x : Signed B I) := (pair x (J x)).re

def Probe (b : Budget) (τ : B → Bool) (a : Hy (Canon B I)) (A : Hy (Oper B I)) : Prop :=
  Quant b 0 gain (oriented τ a) A

variable {b : Budget} {τ : B → Bool} {x : Hy (Signed B I)}

section
variable {a c : Hy (Canon B I)} {A C : Hy (Oper B I)}

lemma Probe.quant (h : Probe b τ a A) :
    Quant b 0 gain (sdiag fun i z => a i (turn (τ i) z)) A := h

lemma gard [QuantTestAPI] (h : Probe b τ a A)
    (he : ∀ i, ∀ z : Hy Z, 1 ≺[b] brk z.2 → ∀ v : Hy (Vec I),
      max 0 (quad (a i z) v) ≲[b] brk z.2 ^ (-(4/5) : ℝ) * ‖v‖^2)
    (hx : Ev (Fits 1 x))
    (hy : RBall b.Little (vsob (-(2/5))) x 1) :
    Leak b (inspectOp A x) 0 := by
  obtain ⟨C,hC,bnd⟩ := h.quant.garding (r := -(4/5)) fun z hz =>
    mdiag_upper fun i v => by simpa only [turn_brk] using! he i _ (high_turn hz _) v
  rw [zero_div, vsob_zero, show -(4/5 : ℝ)/2 = -(2/5) by norm_num] at bnd
  obtain ⟨R,hx',hr⟩ := hy
  exact ⟨C * R^2, by ugrow [hr, hC], by
    simp only [zero_add]
    exact filter_all _ => (¡bnd) _ ¡hx _ ¡hx'⟩

variable [QuantAPI]

lemma Probe.le (ha : Probe b τ a A) (hc : Probe b τ c C)
    (hx : Ev (Fits 1 x)) (hy : RBall b.Little (vsob (-(2/5))) x 1)
    (hlt : ∀ i, ∀ z : Hy Z, 1 ≺[b] brk z.2 →
      Ev (∀ v, quad (a i z) v ≤ quad (c i z) v)) :
    Leak b (inspectOp A x) (inspectOp C x) := by
  have h : Probe b τ (a-c) (A-C) := ha.quant.sub_diag hc.quant
  obtain ⟨e, he, hle⟩ := gard h (fun i z hz v => by
    have he : Ev (max 0 (quad ((a-c) i z) v) = 0) :=
      (hlt i z hz).mono fun h => max_eq_left (by
        rw [Pi.sub_apply, Pi.sub_apply, quad_sub]; exact sub_nonpos.mpr (h _))
    ugrow [he]) hx hy
  simp only [inspectOp, LinearMap.sub_apply, pair_sub_right, Complex.sub_re,
    zero_add, sub_le_iff_le_add'] at hle
  exact ⟨e, he, hle⟩

lemma Probe.scale (ha : Probe b τ a A) {c : Hy ℝ} (hc : c ≲[b] 1) :
    Probe b τ (c • a) (c • A) := by
  have h : ‖(c : ℂ)‖ ≲[b] 1 := by simp only [Complex.norm_real, Real.norm_eq_abs]; ugrow [hc]
  simpa only [Complex.coe_smul] using! ha.quant.smul_diag h

lemma Probe.bd (ha : Probe b τ a A) : OBd b 1 1 A 1 :=
  level_zero ha.quant.ord

variable [DecidableEq I]

lemma Probe.id : Probe (I := I) b τ (fun _ _ => 1) LinearMap.id :=
  (Quant.id_diag (by norm_num)).lite

lemma Probe.mask (ha : Probe b τ a A)
    {g : Hy (B → Z → ℂ)} {G : Hy (Oper B I)} (hg : Ink b τ 0 gain g G) :
    Probe b τ (fun i z => ‖g i z‖^2 • a i z) (adj G ∘ₗ A ∘ₗ G) := by
  simpa only [zero_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
    ← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.coe_smul]
    using! hg.adj.quant.comp_diag (ha.quant.comp_diag hg.quant)

lemma Probe.mask_le (ha : Probe b τ a A) (hc : Probe b τ c C)
    {g : Hy (B → Z → ℂ)} {G : Hy (Oper B I)} (hg : Ink b τ 0 gain g G)
    (hx : Ev (Fits 1 x)) (hy : RBall b.Little (vsob (-(2/5))) x 1)
    (hlt : ∀ i, ∀ z : Hy Z, 1 ≺[b] brk z.2 →
      Ev (∀ v, ‖g i z‖^2 * quad (a i z) v ≤ quad (c i z) v)) :
    Leak b (inspectOp A (G x)) (inspectOp C x) := by
  refine (Leak.le ?_).trans ((ha.mask hg).le hc hx hy (by simpa only [quad_smul]))
  filter_upwards [hx, (level_zero hg.ord).maps, ha.bd.maps] with i hx hg ha
  rw [inspectOp, inspectOp, LinearMap.comp_apply, LinearMap.comp_apply,
    hg.pair_adj hx (by rw [inv_one]; exact ha.ap (hg.ap hx))]

end

/-- Quantizing graded observables. Internal part of the Glyph proof. -/
class PenLaw : Prop where
  quant {B I : Type} [Fintype B] [Fintype I]
      {b : Budget} {k : ℕ} {m : ℝ} {F : Hy (Canon B I)} (τ : B → Bool)
      (h : ∀ i, Grade b k m (F i)) (hk : 1000 ≤ k := by decide) :
    Quant b m 2 (oriented τ F) (pen τ F) true

def readOp (τ : B → Bool) (F : Z → Mat I) : Oper B I :=
  pen τ (fun _ => F)

def store (τ : B → Bool) (x : Hy (Signed B I)) : Energy I :=
  fun F => inspectOp (readOp τ F) x

lemma read_probe [QuantAPI] [PenLaw] {F : Hy (Z → Mat I)}
    (τ : B → Bool) {k : ℕ} (hf : Grade b k 0 F) (hk : 1000 ≤ k := by decide) :
    Probe b τ (fun _ => F) (readOp τ F) :=
  ((PenLaw.quant τ (F := fun _ => F) (fun _ => hf) hk).lite.gain _)

lemma read_fixed [QuantAPI] [PenLaw] [GlyphAPI] {F : Z → Mat I}
    (b : Budget) (τ : B → Bool) (hf : HClass 40000 0 F) :
    Probe b τ (fun _ => F) (readOp τ F) :=
  read_probe τ (.fixed hf)

variable [DecidableEq I] {m : Mode}

section
variable [QuantAPI] [GlyphAPI] [PenLaw]

lemma enter (τ : B → Bool) (hx : Neutral m x) (c : ℝ) :
    Enters (Leak m.b) c (store τ x) ((c * wnorm 1 x)^2) := by
  intro J hJ h
  refine ((read_fixed m.b τ hJ).le (Probe.id.scale (Budget.Bound.const (c^2)))
    hx.fits hx.thin (fun i z hz => (nz_high hz).mono fun hn v => by
      rw [Pi.smul_apply, Pi.smul_apply, quad_smul]; exact h _ hn v)).trans (.le ?_)
  filter_upwards [hx.fits] with i hx
  rw [inspectOp, LinearMap.smul_apply, LinearMap.id_apply, pair_rsmul_right,
    hx.pair_self, ← Complex.ofReal_mul, Complex.ofReal_re, mul_pow]

lemma leave (τ : B → Bool) (hx : Neutral m x) :
    Leak m.b ((wnorm 1 x)^2) (store τ x (fun _ => 1)) := by
  refine (Leak.le ?_).trans (Probe.id.le (read_fixed m.b τ (.const _))
    hx.fits hx.thin (fun _ _ _ => .of_forall (fun _ => le_rfl)))
  filter_upwards [hx.fits] with i hx
  rw [inspectOp, LinearMap.id_apply, hx.pair_self, Complex.ofReal_re]

end

/-! ## One-step formulation -/

section
variable (P : ℝ) (p : ℝ → Z → ℝ) (l : ℝ → Z → Mat I)
    (A : Z → Mat I) (f : Z → ℝ) (t : ℝ)

def initial (z : Z) : Mat I :=
  f (hop P p z) • bill P p l 1 t A z

/-- Squeeze of the tests at the endpoints. -/
structure Squeeze (J K : Z → Mat I) : Prop where
  start {z : Z} : z.2 ≠ 0 → ∀ v, quad (J z) v ≤ quad (initial P p l A f t z) v
  pos {z : Z} : z.2 ≠ 0 → ∀ v, 0 ≤ quad (K z) v
  stop {z : Z} : z.2 ≠ 0 → f z = 1 → ∀ v, quad (A z) v ≤ quad (K z) v

/-- The propagation input needed on a single period, before inserting
masks. No uniformity in the test A etc. is required. -/
structure Trip (m : Mode) (τ : B → Bool) (U : Hy (Oper B I)) : Prop where
  bd : OBd m.b 1 1 U 1
  neutral {x : Hy (Signed B I)} : Neutral m x → Neutral m (U x)
  roll {A : Z → Mat I} : Target A → ∀ {f}, Tag f → ∀ {t}, 1 < t →
    ∃ J K : Hy (Z → Mat I),
      Ev (Squeeze P p l A f t J K) ∧
      Probe m.b τ (fun _ => J) (readOp τ J) ∧
      Probe m.b τ (fun _ => K) (readOp τ K) ∧
      ∀ x : Hy (Signed B I), Neutral m x →
        Leak m.b (inspectOp (readOp τ K) (U x)) (inspectOp (readOp τ J) x)

/-- After inserting masks. -/
structure Card (m : Mode) (τ : B → Bool) (μ : ℝ)
    (V : Set Sky) (S : Hy (Oper B I)) : Prop where
  bd : OBd m.b 1 1 S 1
  roll {x : Hy (Signed B I)} : Neutral m x →
    Neutral m (S x) ∧ Rolls P p l μ (Leak m.b) V (store τ x) (store τ (S x))

end

variable {T : Set ℝ} {P : ℝ} {p : ℝ → Z → ℝ} {l : ℝ → Z → Mat I}
    {A J K : Z → Mat I} {f g : Z → ℝ} {μ t : ℝ}

/-- Input mask. -/
def Entry (b : Budget) (τ : B → Bool) (μ : ℝ) (H : Hy (Oper B I)) : Prop :=
  ∃ a : Hy (B → Z → ℂ), Ink b τ 0 gain a H ∧
    ∀ i, ∀ z : Hy Z, 1 ≺[b] brk z.2 → Ev (‖a i z‖ ≤ μ)

def step (U H M : Oper B I) : Oper B I :=
  M ∘ₗ U ∘ₗ H

variable {U H M : Hy (Oper B I)} {V : Set Sky}

lemma Squeeze.end_le (h : Squeeze P p l A f t J K) (ha : Target A)
    (hg : Tag g) {z : Z} (hz : z.2 ≠ 0) (hfg : g z ≠ 0 → f z = 1) (v) :
    quad (paint g A z) v ≤ quad (K z) v := by
  rw [paint, quad_smul]
  by_cases e : g z = 0
  · rw [e, zero_mul]; exact h.pos hz _
  exact (mul_le_of_le_one_left ((ha.bright hz).nonneg _) (hg.le hz)).trans
    (h.stop hz (hfg e) v)

lemma Squeeze.mask_out (h : Squeeze P p l A f t J K) (ha : Target A)
    (hg : Tag g) (hfg : Covers V f g) {z : Z} (hz : z.2 ≠ 0)
    {c : ℂ} (hc : ‖c‖ ≤ 1 ∧ (c ≠ 0 → sky z ∈ V)) (v) :
    ‖c‖^2 * quad (paint g A z) v ≤ quad (K z) v := by
  by_cases e : c = 0
  · simp [e, h.pos hz]
  exact (mul_le_mul_of_nonneg_left
    (h.end_le ha hg hz (hfg z hz (hc.2 e)) _) (sq_nonneg _)).trans
      (mul_le_of_le_one_left (h.pos hz _) (pow_le_one₀ (norm_nonneg _) hc.1))

lemma Squeeze.mask_in (h : Squeeze P p l A f t J K) (hp : Play T P p l)
    (ha : Target A) (hf : Tag f) (ht : 0 < t)
    {z : Z} (hz : z.2 ≠ 0) {c : ℂ} (hc : ‖c‖ ≤ μ) (v) :
    ‖c‖^2 * quad (J z) v ≤
      quad (paint (f ∘ hop P p) (bill P p l μ t A) z) v := by
  have nn : 0 ≤ quad (initial P p l A f t z) v := by
    rw [initial, quad_smul]
    exact mul_nonneg (hf.nonneg (hp.nz hz)) (((hp.bill ha zero_lt_one ht).bright hz).nonneg _)
  refine (mul_le_mul_of_nonneg_left (h.start hz v) (sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc _) nn).trans_eq ?_)
  simp only [paint, initial, Function.comp_apply, bill, quad_smul, one_pow, mul_one]
  ac_rfl

section
variable [QuantAPI]

lemma Trip.card [GlyphAPI] [PenLaw] (hp : Play T P p l)
    (hu : Trip P p l m τ U) (hpos : 0 < μ)
    (hi : Entry m.b τ μ H) (ho : Glyph m.b τ V M) :
    Card P p l m τ μ V (step U H M) := by
  obtain ⟨_, hi, ei⟩ := hi
  obtain ⟨_, ho, eo⟩ := ho
  refine ⟨join (level_zero ho.ord) (join hu.bd (level_zero hi.ord)), fun {x} hx => ?_⟩
  have hy := hx.ordinal hi.ord
  have hw := hu.neutral hy
  refine ⟨hw.ordinal ho.ord, fun A ha g hg f hf hfg t ht => ?_⟩
  obtain ⟨_, _, sqz, j, k, roll⟩ := hu.roll ha hf ht
  have ht' := zero_lt_one.trans ht
  refine ((read_fixed _ _ (ha.paint hg)).mask_le k ho hw.fits hw.thin ?_).trans
    ((roll _ hy).trans (j.mask_le
      (read_fixed _ _ ((hp.bill ha hpos ht').paint (hp.tag hf))) hi hx.fits hx.thin ?_))
  · intro i z hz
    exact filter_all _ => (¡sqz).mask_out ha hg hfg ¡(nz_high hz) ¡(eo i z hz)
  · intro i z hz
    exact filter_all _ => (¡sqz).mask_in hp ha hf ht' ¡(nz_high hz) ¡(ei i z hz)

lemma Entry.ord (h : Entry b τ μ H) : OrdOp b 0 H :=
  let ⟨_, hi, _⟩ := h
  hi.ord

lemma Entry.mono (h : Entry b τ μ H) {b' : Budget} (hb : b ≤ b') : Entry b' τ μ H :=
  let ⟨_, hi, ei⟩ := h
  ⟨_, hi.mono hb, fun i z hz => ei i z (fun g => hz (g.mono hb))⟩

lemma Entry.pre (h : Entry b τ μ H) (hg : Glyph b τ V M) :
    Entry b τ μ (H ∘ₗ M) := by
  obtain ⟨_, hi, ei⟩ := h
  obtain ⟨_, ho, eo⟩ := hg
  have e := hi.comp ho
  rw [zero_add] at e
  refine ⟨_, e, fun i z hz => ?_⟩
  filter_upwards [ei i z hz, eo i z hz] with n hi ho
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ho.1).trans hi

lemma Entry.lift (h : Entry b τ μ H) (s : ℝ) : Entry b τ μ (liftSob s H) :=
  let ⟨_, hi, e⟩ := h
  ⟨_, hi.liftSob s, e⟩

lemma Front.post {k : Hy ℝ} (hf : Front m.b H k)
    (hu : Trip P p l m τ U) (ho : Glyph m.b τ V M) :
    Front m.b (step U H M) k :=
  (hf.push hu.bd).push (level_zero ho.ord)

end

/-! ## Fixed-length bound and cold powers -/

variable {k : Hy ℝ} {ε r : ℝ} {S : Hy (ℕ → Oper B I)} {n : ℕ}

local notation "lossWt" => vsob (-0.009)

section
variable [QuantAPI] [GlyphAPI] [PenLaw]
    {C : ℕ → Set Sky}

lemma SafeAll.caps {c : ℝ}
    (hs : SafeAll P p l μ C c n) (hp : Play T P p l) (hpos : 0 < μ)
    (hv : ∀ i < n, IsClosed (C i))
    (h : ∀ i < n, Card P p l m τ μ (C i) (S i))
    (hc : 0 ≤ c) :
    Caps m (chain S 0 n) c := by
  intro x hx
  let y (i : ℕ) : Hy (Signed B I) := chain S 0 i x
  have y₀ : @y 0 = @x := by simp [y, chain_self]
  have y₁ (i : ℕ) : @y (i+1) = (fun [UIdx] => S i (y i)) := by
    simp only [y, chain_succ _ (Nat.zero_le _), LinearMap.comp_apply]
  have hy (i) (hi : i ≤ n) : Neutral m (y i) := by
    induction i with
    | zero => rw [y₀]; exact hx
    | succ i ih =>
      rw [y₁]
      exact ((h i hi).roll (ih (Nat.le_of_succ_le hi))).1
  refine ⟨hy n le_rfl, Leak.of_square ((leave τ (hy n le_rfl)).trans ?_)
    (.of_forall (mul_nonneg hc (wnorm_nonneg ..)))⟩
  refine hs.apply (E := fun i => store τ (y i)) Leak.trans hp hpos ?_ hv ?_
  · rw [y₀]; exact enter τ hx c
  · intro i hi
    rw [y₁]
    exact ((h i hi).roll (hy i hi.le)).2

lemma miss (hp : Play T P p l) (hpos : 0 < μ)
    (hr : Headroom (.core b) k)
    (hv : ∀ i < n, IsClosed (C i))
    (hn : ¬∃ z : Z, z.2 ≠ 0 ∧ ∀ i < n, sky ((hop P p)^[i] z) ∈ C i)
    (h : ∀ i < n, Card P p l (.core b) τ μ (C i) (S i))
    (hb : ∀ i < n, OBd b lossWt lossWt (S i) 1)
    (hf : 0 < n → Front b (S 0) k) :
    Ev (Bd lossWt 1 (chain S 0 n) (k ^ (-1/10 : ℝ))) := by
  have hs : SafeAll P p l μ C 0 n :=
    fun z hz hm => (hn ⟨_, hp.nz hz, hm⟩).elim
  have hn' : 0 < n := by
    by_contra! hj
    exact hn ⟨(0, 1), one_ne_zero, fun _ hi => by omega⟩
  exact (hs.caps hp hpos hv h le_rfl).missing id hr
    (Front.chain_front hn' (fun i hi => (h i hi).bd) (hf hn'))
    (chain_cost (Nat.zero_le n) (fun i _ => hb i)).maps

lemma Frost.cards {n : Hy ℕ} (hs : Frost P p l V (r-ε)) (hp : Play T P p l)
    (hv : IsClosed V)
    (h : ∀ i : Hy ℕ, Ev (i < n) → Card P p l m τ (factor P ε) V (S i))
    (hf : ∀ i : Hy ℕ, Ev (i < n) → ∃ k : Hy ℝ, Headroom m k ∧ Front m.b (S i) k) :
    OBd m.b 1 1 (chain S 0 n) (factor P r ^ n) := by
  obtain ⟨a,ha,c,hc,hc',hs⟩ := hs.safe hp.pos
  refine chop (factor_pos ..) ha (fun i hi => (h i hi).bd) ?_
  intro i hi
  have hg := fun j (hj : j < a) => h (i+j) (hi.mono (by intros; omega))
  obtain ⟨_, hk, hf⟩ := hf i (hi.mono (by intros; omega))
  exact (hs.caps hp (factor_pos ..) (fun _ _ => hv)
    (S := fun j => S (i+j)) hg hc.le).strict hc.le hk
      (Front.chain_front ha (fun j hj => (hg j hj).bd) hf) hc'

lemma Frost.cold (hs : Frost P p l V (r-ε)) (hp : Play T P p l) (hv : IsClosed V)
    (hu : Trip P p l m τ U) (hi : Entry m.b τ (factor P ε) H)
    (ho : Glyph m.b τ V M) (hr : Headroom m k) (hf : Front m.b H k) :
    Growth m.b P r 1 1 (step U H M) := by
  refine .of_pow (fun n => ?_)
  simpa only [chain_const, Nat.sub_zero, exp_eq] using hs.cards hp hv
    (n := n) (S := fun _ => step U H M)
    (fun _ _ => hu.card hp (factor_pos ..) hi ho) (fun _ _ => ⟨_, hr, hf.post hu ho⟩)

end

/-! ## Early estimates -/

/-- Also costs at neighboring levels. -/
def Two (b : Budget) (S : Hy (Oper B I)) : Prop :=
  ∀ s : ℝ, s ∈ Icc (-2) 2 → OBd b (vsob s) (vsob s) S 1

section

omit [Fintype B] [Fintype I] [DecidableEq I] in
lemma Two.mono (h : Two b U) {b' : Budget} (hb : b ≤ b') : Two b' U :=
  fun s hs => (h s hs).mono hb

omit [Fintype B] [Fintype I] [DecidableEq I] in
lemma Two.low (h : Two b U) : OBd b lossWt lossWt U 1 :=
  h _ (by constructor <;> norm_num)

variable [QuantAPI]

lemma Two.step (h : Two b U) (hi : Entry b τ μ H) (ho : Glyph b τ V M) :
    Two b (step U H M) :=
  fun s hs => join (level ho.ord ..) (join (h s hs) (level hi.ord ..))

variable [GlyphAPI] {Y : Hy (Oper B I)}

lemma win_entry (hi : Entry b τ μ H) : Entry b τ μ (H ∘ₗ window k) :=
  hi.pre (glyph_band ..)

omit [GlyphAPI] in
lemma win_front (hi : Entry b τ μ H) (hk : Ev (0 < k)) :
    Front b (H ∘ₗ window k) k :=
  (Front.win hk).push (level_zero hi.ord)

variable [PenLaw]

lemma Frost.masked (hs : Frost P p l V (r-ε)) (hp : Play T P p l) (hv : IsClosed V)
    (hu : Trip P p l m τ U) (hi : Entry m.b τ (factor P ε) H) (ho : Glyph m.b τ V M)
    (hr : Headroom m k) {C : Hy (ℕ → Oper B I)} {n : Hy ℕ}
    (hc : ∀ i : Hy ℕ, Ev (i < n) → Glyph m.b τ univ (C i)) :
    OBd m.b 1 1 (masked k (step U H M) C n) (factor P r ^ n) :=
  hs.cards hp hv (S := fun i => step U (H ∘ₗ window k) (C i ∘ₗ M))
    (fun i he => hu.card hp (factor_pos ..) (win_entry hi)
      (((hc i he).comp ho).subset inter_subset_right))
    (fun i he => ⟨k, hr, (win_front hi hr.pos).post hu ((hc i he).comp ho)⟩)

lemma Frost.boxed (hs : Frost P p l V (r-ε)) (hp : Play T P p l) (hv : IsClosed V)
    (hu : Trip P p l m τ U) (hi : Entry m.b τ (factor P ε) H) (ho : Glyph m.b τ V M)
    (hr : Headroom m k) (n : Hy ℕ) :
    OBd m.b 1 1 ((boxOp k (step U H M))^n) (factor P r ^ n) := by
  simpa only [boxOp, He.masked, chain_const, Nat.sub_zero] using
    hs.masked hp hv hu hi ho hr (n := n) (C := fun _ => window k)
      (fun _ _ => glyph_band ..)

/-- Early for a (possibly larger) outside collar. -/
lemma Frost.early (hs : Frost P p l V (3-ε)) (hp : Play T P p l)
    {V'} (hv : IsClosed V) (hv' : V ⊆ V')
    (hu : Trip P p l (.core b) τ U) (ht : Two b U)
    (hi : Entry b τ (factor P ε) H) (ho : Glyph b τ V M)
    {L : ℝ} {n : Hy ℕ} (d : Duration b P L k n) :
    Early b P p V' k n τ (step U H M) := by
  have hr := core_room d.pos d.high
  refine ⟨ht.step hi ho, fun hm _ hc =>
    d.early_cost hm (hs.masked hp hv hu hi ho hr hc), ?_⟩
  intro j C D hd hc hn
  have miss' : Ev (Bd lossWt 1 (He.masked k (step U H M) C j) (k ^ (-1/10 : ℝ))) :=
    miss hp (factor_pos ..) hr (fun i he => (hd i he).inter hv)
      (fun ⟨z,hz,he⟩ => hn ⟨z,hz,fun i hi => ⟨(he i hi).1, hv' (he i hi).2⟩⟩)
      (S := fun i => step U (H ∘ₗ window k) (C i ∘ₗ M))
      (fun i he => hu.card hp (factor_pos ..) (win_entry hi) ((hc i he).comp ho))
      (fun i he => (ht.step (win_entry hi) ((hc i he).comp ho)).low)
      (fun he => (win_front hi d.pos).post hu ((hc 0 he).comp ho))
  exact miss'.mono fun h => h.wmono (by rw [← vsob_zero]; exact vsob_mono (by norm_num)) le_rfl

end

/-! ## Inserting masks into the intertwining estimate -/

lemma push_step [QuantAPI] [GlyphAPI] (ht : Two b U)
    {q : Hy (ℝ → Z → ℝ)} {D : Set Sky}
    (hp : Push b P q D τ U) (hi : Entry b τ μ H) (ho : Glyph b τ V M) :
    Push b P q D τ (step U H M) := by
  intro f hf hs
  obtain ⟨hg, h⟩ := hp f hf hs
  have F := (GlyphAPI.ink_stamp (I := I) τ (a := fun _ => f) (fun _ => hf)).gain gain
  have G := (GlyphAPI.ink_stamp (I := I) τ
    (a := fun _ => carry P q f) (fun _ => hg)).gain gain
  let F' : Hy (Oper B I) := stamp τ (fun _ => f)
  let G' : Hy (Oper B I) := stamp τ (fun _ => carry P q f)
  have eq [UIdx] :
      (step U H M ∘ₗ F' - G' ∘ₗ step U H M) =
        (M ∘ₗ U ∘ₗ (H ∘ₗ F' - F' ∘ₗ H)) +
        (M ∘ₗ (U ∘ₗ F' - G' ∘ₗ U) ∘ₗ H) +
        ((M ∘ₗ G' - G' ∘ₗ M) ∘ₗ U ∘ₗ H) := by
    simp only [step, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc]
    abel
  obtain ⟨_, hi, -⟩ := hi
  obtain ⟨_, ho, -⟩ := ho
  refine ⟨hg, ?_⟩
  rw [← vsob_zero] at h ⊢
  have a := level ho.ord 0 0
  have b' := level hi.ord (-gain) (-gain)
  have t := ((join a (join (ht 0 (by constructor <;> norm_num))
    (level (hi.comm F) (-gain) 0))).add (join a (join h b'))).add
      (join (level (ho.comm G) (-gain) 0) (join (ht (-gain) (by constructor <;> norm_num)) b'))
  exact t.congr (.of_forall eq.symm)

/-! ## Renewal inputs -/

/-- Mode with a lower tolerance on low-norm errors, to afford the
comparison to fully damped transport at all frequencies. -/
def Mode.full (b : Budget) (d : Hy ℝ) : Mode where
  b := b
  tol := max d 1 ^ (-(2/5) : ℝ)
  small := by
    have h : Ev (1 ≤ max d 1) := .of_forall (le_max_right ..)
    ugrow [h]
  quiet := False

/-- For a high-pass input mask: a one-derivative-loss estimate,
at all levels. -/
def Hot {J : Type} (b : Budget) (H : Hy (FOp 3 J J)) (K : Hy ℝ) : Prop :=
  ∀ s, OBd b (vsob (s+1)) (vsob s) H (K ^ (-97/100 : ℝ))

namespace Hot

variable {J : Type} {H : Hy (FOp 3 J J)}

lemma front (h : Hot b H k) : Front b H k := by
  simpa only [zero_add, vsob_zero] using! h 0

lemma lift (h : Hot b H k) (t : ℝ) : Hot b (liftSob t H) k :=
  fun s => raise (by rw [add_right_comm]; exact h (s+t))

end Hot

structure Passes (b : Budget) (τ : B → Bool) (μ : ℝ) (H : Hy (Oper B I)) : Prop where
  entry : Entry b τ μ H
  high : ∃ K : Hy ℝ, Headroom (.core b) K ∧ Hot b H K

section
variable (P p l)
variable (l' : ℝ → Z → Mat I) (D d : Hy ℝ) (q : Hy (ℝ → Z → ℝ))

/-- Renewal propagation input. In addition to the basic step, this
includes regularity shifts, local intertwining, and, in the detuned
case, the full-damping comparison. -/
structure Season (b : Budget) (τ : B → Bool) (U : Hy (Oper B I)) : Prop where
  two : Two b U
  core (b' : Budget) (hb : b ≤ b') : Trip P p l (.core b') τ U
  plus (s : ℝ) (hs : s ∈ Icc (-1) 1) :
    Trip P p (tilt p l s) (.core b) τ (liftSob s U)
  push (b' : Budget) (hb : b ≤ b') (V : Set Sky) (hv : Carries P q V) :
    Push b' P q V τ U
  full (b' : Budget) (hb : b ≤ b') (hd : Ev (D ≠ 0)) (hd' : Ev (1 ≤ d)) :
    Trip P p l' (.full b' d) τ U

/-- The bound on a root of detuning, and bridge rates for
fully damped transport, when the detuning bound doesn't vanish. -/
def Boost (L : ℝ) (S : Set Z) : Prop :=
  Ev (D = 0) ∨
    ((∃ T, Play T P p l') ∧
      Ev (1 ≤ d ∧ D * Real.log (max d 2) ≤ L * P / 10^5) ∧
      ∀ z ∈ S, Rate P p l' (-2 * L) z)

/-- Three pieces of geometry needed outside. First, weak rate
there also at shifted levels. Second, very strong rate under
full damping if detuned. Third, late depletion in annuli.
-/
structure Chill (ε : ℝ) (V : Set Sky) : Prop where
  basic : Frost P p l V (3-ε)
  plus : Frost P p (tilt p l 1) V (3-ε)
  minus : Frost P p (tilt p l (-1)) V (3-ε)

def ChillFull (L ε : ℝ) (V : Set Sky) : Prop :=
  Ev (D = 0) ∨
    ((∃ T, Play T P p l') ∧
      Ev (1 ≤ d ∧ D * Real.log (max d 2) ≤ L * P / 10^5) ∧
      Frost P p l' V (-L - ε))

variable (I) in
def Game (L : ℝ) (V : Set Sky) : Prop :=
  ∃ A, Carries P q A ∧ ∃ V', V ⊆ V' ∧
    ∀ {B : Type} [Fintype B] {τ : B → Bool} {b : Budget}
      {k : Hy ℝ} {n : Hy ℕ} {W : Hy (Oper B I)},
    Timing b P L D k n →
    Early b P p V' k n τ W →
    Push b P q A τ W →
    Ev (Bd 1 1 ((boxOp k W)^n) (k ^ (-1/200 : ℝ)))

structure LateSet (L ε : ℝ) (V : Set Sky) : Prop where
  large : 10^12 ≤ L
  chill : Chill P p l ε V
  full : ChillFull P p l' D d L ε V
  game : Game I P p D q L V

end

variable {l' : ℝ → Z → Mat I} {D d : Hy ℝ} {L : ℝ} {q : Hy (ℝ → Z → ℝ)}

def Halo (E : Set Sky) (p : Set Sky → Prop) : Prop :=
  ∃ U, IsClosed U ∧ E ⊆ interior U ∧ ∀ V ⊆ U, p V

section
variable {E R : Set Sky}

lemma Halo.imp {f g : Set Sky → Prop} (hf : Halo E f) (h : ∀ V, f V → g V) :
    Halo E g :=
  let ⟨_, hu, hu', hf⟩ := hf
  ⟨_, hu, hu', fun V hv => h V (hf V hv)⟩

lemma Halo.and {f g : Set Sky → Prop} (hf : Halo E f) (hg : Halo E g) :
    Halo E (fun V => f V ∧ g V) := by
  obtain ⟨_, hu, hu', hf⟩ := hf
  obtain ⟨_, hv, hv', hg⟩ := hg
  exact ⟨_, hu.inter hv, by rw [interior_inter]; exact subset_inter hu' hv',
    fun V h => ⟨hf V (h.trans inter_subset_left), hg V (h.trans inter_subset_right)⟩⟩

lemma Play.halo (hp : Play T P p l) (hc : Captured P p l E r) :
    Halo E (fun V => Frost P p l V r) :=
  let ⟨_, hu, hu', hc⟩ := hp.frost (hp.captured hc)
  ⟨_, hu.isClosed, hu', fun _ => hc.subset⟩

variable {Y : Set Z} {c : Vanes} {a : Hy Vanes}

lemma chill (hp : Play T P p l) (hc : Channel P p l E R Y c r) (hε : ε ≤ 0.1) :
    Halo (E \ interior R) (Chill P p l ε) := by
  have e {s : ℝ} := (hp.tilt s).halo (r := 3-ε) (outside hc fun z hz =>
    (tilt_rate hp (hc.rate hz) (hc.freq hz) s).mono (by linarith only [hε]))
  exact ((e (s := 0)).and ((e (s := 1)).and (e (s := -1)))).imp fun V h =>
    ⟨by simpa only [tilt_zero] using h.1, h.2.1, h.2.2⟩

lemma chillFull (hc : Channel P p l E R Y c r) (hε : ε ≤ 0.1)
    (hl : 10^12 ≤ L) (hb : Boost P p l' D d L Y) :
    Halo (E \ interior R) (ChillFull P p l' D d L ε) := by
  rcases hb with h|⟨⟨_, hp⟩, hd, h⟩
  · exact ⟨univ, isClosed_univ, by simp, fun _ _ => .inl h⟩
  · exact (hp.halo (outside hc h)).imp fun _ e =>
      .inr ⟨⟨_, hp⟩, hd, e.mono (by linarith only [hl,hε])⟩

lemma late_halo [LateAPI] (hp : Play T P p l) (hh : Hamilton T 100000 p)
    (hc : Channel P p l E R Y c r) (ha : Aligned P p Y c L D q a)
    (hb : Boost P p l' D d L Y) (g : Tracks P q) (hε : ε ≤ 0.1) :
    Halo (E \ interior R) (LateSet P p l l' D d q L ε) := by
  obtain ⟨⟨A,ho,he,ha'⟩,e⟩ := rails hp hc ha g
  obtain ⟨_, hv, hv', e⟩ := LateAPI.deplete hp.period hp.sub hh hc ha e A ho he
  have hg : Halo (E \ interior R) (Game I P p D q L) :=
    ⟨_, hv, hv', fun _ hs => ⟨A, ha', _, hs, e⟩⟩
  exact ((chill hp hc hε).and ((chillFull hc hε ha.large hb).and hg)).imp
    fun _ h => ⟨ha.large,h.1,h.2.1,h.2.2⟩

end

/-! ## Outside renewal -/

lemma full_room (hk : Ev (0 < k)) (hh : 1 ≺[b] k)
    (he : Ev (1 ≤ d)) (hd : Ev (d ≤ k ^ (1/2 : ℝ))) :
    Headroom (.full b d) k :=
  ⟨hk, hh, show k ^ (-1/5 : ℝ) ≲[b] max d 1 ^ (-(2/5) : ℝ) by
    have e : Ev (1 ≤ max d 1 ∧ max d 1 ≤ k ^ (1/2 : ℝ)) := by
      filter_upwards [he, hd] with i he hd using ⟨le_max_right .., max_le hd (he.trans hd)⟩
    ugrow [hk, hh, e]⟩

section
variable [QuantAPI] [GlyphAPI] [PenLaw]

lemma LateSet.weak (h : LateSet P p l l' D d q L ε V)
    (hp : Play T P p l) (hv : IsClosed V)
    (hu : Season P p l l' D d q b τ U) (hi : Passes b τ (factor P ε) H)
    (ho : Glyph b τ V M) :
    WeakGrowth b P (step U H M) := by
  obtain ⟨_, hr, hf⟩ := hi.high
  have e (s : ℝ) (hs : s ∈ Icc (-1) 1) (hc : Frost P p (tilt p l s) V (3-ε)) :
      Growth b P 3 (vsob s) (vsob s) (step U H M) := by
    apply raise_growth
    simp only [step, raise_comp]
    exact hc.cold (hp.tilt s) hv (hu.plus s hs)
      (hi.entry.lift s) (ho.liftSob s) hr (hf.lift s).front
  exact ⟨h.chill.basic.cold hp hv (hu.core _ le_rfl) hi.entry ho hr hf.front,
    e _ (by constructor <;> norm_num) h.chill.plus,
    e _ (by constructor <;> norm_num) h.chill.minus⟩

lemma LateSet.growth (h : LateSet P p l l' D d q L ε V)
    (hp : Play T P p l) (hv : IsClosed V)
    (hu : Season P p l l' D d q b τ U) (hi : Passes b τ (factor P ε) H)
    (ho : Glyph b τ V M) :
    Growth b P (-3) 1 lossWt (step U H M) := by
  refine wins_growth hp.period (h.weak hp hv hu hi ho) ?_ ?_
  · obtain ⟨_, hr, hf⟩ := hi.high
    exact (hf.front.post (hu.core _ le_rfl) ho).tiny hr.pos hr.high
  intro k hk hh
  obtain ⟨b', hb, n, dn⟩ := Duration.exists_more hp.period h.large hk hh
  have ut := hu.core b' hb
  have utwo := hu.two.mono hb
  have it := hi.entry.mono hb
  have ot := ho.mono hb
  refine ⟨n, dn.long 1, dn.grow', fun {j} hj => .of_ball (dn.early_cost hj
    (h.chill.basic.boxed hp hv ut it ot (core_room hk dn.high) j)), .of_ball ?_⟩
  rcases ev_or.mp (.of_forall (le_or_gt (n * D) (1/100))) with hw | hw
  · obtain ⟨_, ha, _, hs, e⟩ := h.game
    exact e (dn.timing hw) (h.chill.basic.early hp hv hs ut utwo it ot dn)
      (push_step utwo (hu.push _ hb _ ha) it ot)
  have hD : Ev (D ≠ 0) :=
    hw.mono fun g => right_ne_zero_of_mul ((by norm_num : (0:ℝ) < 1/100).trans g).ne'
  obtain ⟨⟨_,hp'⟩,hd,hf⟩ := Or.resolve_left h.full (ev_not.mp hD)
  have he := hd.mono And.left
  exact dn.final_cost (hf.boxed hp' hv (hu.full _ hb hD he) it ot
    (full_room hk dn.high he (dn.late hw hd)) n)

end

/-! ## Joining to red -/

variable {Red Out : Set Sky}

lemma split_glyph [QuantAPI] [GlyphAPI] (h : Divide P p V Red Out) (ho : Glyph b τ V M) :
    ∃ A B' : Hy (Oper B I), (@M = (fun [UIdx] => A + B')) ∧
      Glyph b τ Red A ∧ Glyph b τ Out B' := by
  obtain ⟨f,hf,e⟩ := h.colors
  let F : Oper B I := stamp τ (fun _ => f)
  refine ⟨F ∘ₗ M, (LinearMap.id - F) ∘ₗ M, ?_, ?_⟩
  · funext
    simp [LinearMap.sub_comp]
  have ink := (GlyphAPI.ink_stamp (I := I) τ (a := fun _ => f)
    (fun _ => Grade.fixed (b := b) hf.smooth)).gain gain
  obtain ⟨_,hm,hv⟩ := ho
  constructor
  · have q := ink.comp hm
    rw [zero_add] at q
    refine ⟨_, q, fun i z hz => ?_⟩
    filter_upwards [hv i z hz, nz_high hz] with n hv hn
    refine ⟨?_, fun ht => ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf.nonneg hn)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf.le hn)).trans hv.1
    · exact (e z (hv.2 (right_ne_zero_of_mul ht))).1
        (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul ht))
  · have q := ((Ink.id (g := gain)).sub ink).comp hm
    rw [zero_add] at q
    refine ⟨_, q, fun i z hz => ?_⟩
    filter_upwards [hv i z hz, nz_high hz] with n hv hn
    refine ⟨?_, fun ht => ?_⟩
    · rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (hf.le hn))]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hf.nonneg hn))).trans hv.1
    · apply (e z (hv.2 (right_ne_zero_of_mul ht))).2
      intro he
      rw [he, Complex.ofReal_one, sub_self, zero_mul] at ht
      exact ht rfl

section
variable [QuantAPI] [GlyphAPI] [PenLaw]

lemma cross {A : Hy (Oper B I)}
    (h : Divide P p V Red Out) (hp : Play T P p l) (hm : 0 < μ)
    (hu : Trip P p l (.core b) τ U) (ht : Two b U) (hi : Passes b τ μ H)
    (ha : Glyph b τ Red A) (ho : Glyph b τ Out M) :
    RBd b.Little lossWt 1 (step U H A ∘ₗ step U H M) 1 := by
  let F (i : ℕ) := if i = 0 then Out else Red
  let S : Hy (ℕ → Oper B I) := fun i => if i = 0 then step U H M else step U H A
  obtain ⟨K, hr, hf⟩ := hi.high
  have e : Ev (Bd lossWt 1 (chain S 0 2) (K ^ (-1/10 : ℝ))) := by
    refine miss hp hm hr (C := F) ?_ ?_ (τ := τ) ?_ ?_ ?_
    · rintro (_|_) _; exact h.out; exact h.red
    · rintro ⟨z,hz,he⟩
      exact h.miss hz (he 0 (by decide)) (he 1 (by decide))
    · rintro (_|_) _
      · exact hu.card hp hm hi.entry ho
      · exact hu.card hp hm hi.entry ha
    · rintro (_|_) _
      · exact (ht.step hi.entry ho).low
      · exact (ht.step hi.entry ha).low
    · exact fun _ => hf.front.post hu ho
  exact ⟨K ^ (-1/10 : ℝ), by simpa [chain_succ, S] using! e, by
    have g : 1 ≺[b] K := hr.high
    ugrow [hr.pos,g]⟩

/-- Renewal with loss in signed variables (He). -/
lemma renew [LateAPI]
    (hp : Play T P p l) (hh : Hamilton T 100000 p)
    {E R : Set Sky} {Y : Set Z} {c : Vanes} {a : Hy Vanes}
    (hc : Channel P p l E R Y c (r-ε)) (ha : Aligned P p Y c L D q a)
    (hb : Boost P p l' D d L Y) (g : Tracks P q)
    (hε : ε ≤ 0.1) (hr : -2 ≤ r) :
    ∃ V, IsOpen V ∧ E ⊆ V ∧
      ∀ {B : Type} [Fintype B] {τ : B → Bool} {b : Budget} {U H M : Hy (Oper B I)},
        Season P p l l' D d q b τ U →
        Passes b τ (factor P ε) H → Glyph b τ V M →
        Growth b P r 1 lossWt (step U H M) := by
  obtain ⟨_, hv, hv', hl⟩ := late_halo hp hh hc ha hb g hε
  obtain ⟨V, hV, hE, _, Out, hd, hc', hs⟩ := hp.divide hc hv hv'
  obtain ⟨s, hs', hf⟩ := hc'.strict
  refine ⟨V, hV, hE, ?_⟩
  intro B _ τ b U H M hu hi hm
  obtain ⟨A, C, rfl, ha, hc⟩ := split_glyph hd hm
  have core := hu.core b le_rfl
  obtain ⟨_, hk, hot⟩ := hi.high
  simp only [step, LinearMap.add_comp]
  refine combine hp.pos (lt_sub_iff_add_lt.mp hs') ((show (-3:ℝ) < -2 by norm_num).trans_le hr)
    ?_ ((hl Out hs).growth hp hd.out hu hi hc)
    (cross hd hp (factor_pos ..) core hu.two hi ha hc)
  exact Frost.cold (by rw [add_sub_cancel_right]; exact hf) hp hd.red core
    hi.entry ha hk hot.front

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof
