module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation

/-!
# Maxwell stress current

We evolve a rank-four field as an array of two-forms (indexed by kl), and sum
over kl in the energy. This file proves the multiplier identity and flat
coercivity; also exact invariance of the normal flux under addition of any free
radiation (kernel of Maxwell symbol). We never need to bound error terms involving
a bad derivative or an uncontrolled slot.

Specializing to the model upgrade:

* Fix a `Config` and study the difference `A` of actual and leading divided
  Weyl fields. Near the tip Maxwell residuals are lower order. Here we
  quantify the error at the target order, allowing a large unknown: for
  gap d we use envelope H = d^(-2.3875) + ‖A‖. Stress divergence is
  o(H²/d). This analysis uses no cone slots yet.
* The weighted current is d^1.78 times stress, plus a simple barrier
  current, with negative divergence paying for d^0.78 ‖A‖² and good
  signs for all the faces. We show this locally, conditional at the
  characteristic face on a normal stress estimate.
* `gain`: conditional on `Flux`, get the full claimed improvement. The
  singular apex is bypassed by two cutoffs, chosen sequentially. The only
  positive cost in integrating the divergence is at fixed radius; get a
  single good point on any test ball. Interpolate natively in halo jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.EM

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped SmoothAt TangentTactic TensorRing.Gen Ultra.Grow

open _root_.Set _root_.Filter Ultra _root_.Matrix
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

set_option maxHeartbeats 20000

structure Algebra (A : T4 4) : Prop where
  left (i j k l) : A i j k l = -A j i k l
  right (i j k l) : A i j k l = -A i j l k
  swap (i j k l) : A i j k l = A k l i j
  cycle (i j k l) : A i j k l + A i k l j + A i l j k = 0

section

variable {h : Mat 4 4} {A B : T4 4}

theorem algebra (ha : Weyl h A) : Algebra A :=
  ⟨ha.skew_left, ha.skew_right, ha.swap, ha.bianchi⟩

theorem Algebra.sub (ha : Algebra A) (hb : Algebra B) : Algebra (A - B) := by
  constructor <;> intro i j k l <;> simp only [Pi.sub_apply]
  · tensor_ring [ha.left, hb.left]
  · tensor_ring [ha.right, hb.right]
  · tensor_ring [ha.swap, hb.swap]
  · linear_combination ha.cycle i j k l - hb.cycle i j k l

theorem Algebra.smul (ha : Algebra A) (r : ℝ) : Algebra (r • A) := by
  constructor <;> intro i j k l <;> simp only [Pi.smul_apply, smul_eq_mul]
  · tensor_ring [ha.left]
  · tensor_ring [ha.right]
  · tensor_ring [ha.swap]
  · linear_combination r * ha.cycle i j k l

/-- Polar form. We skew the second field factor in one term, to avoid
needing a symmetry assumption on the differentiated jet in `multiplier`. -/
def multi (p q : Mat 4 4) (A B : T4 4) : V 4 := fun a =>
  -(∑ i, ∑ j, ∑ m, ∑ k, ∑ l, p a i * q j m * A i j k l * (B 0 m k l - B m 0 k l)) / 2 +
    (if a = 0 then 1 else 0) *
      (∑ i, ∑ j, ∑ r, ∑ s, ∑ k, ∑ l, p i r * q j s * A i j k l * B r s k l) / 4

/-- Stress contracted with negative time translation; h is the inverse metric. -/
def J (h : Mat 4 4) (A : T4 4) : V 4 := multi h h A A

abbrev Grad := Fin 4 → T4 4

def curl (z : Grad) : Grad := fun a i j k l =>
  z a i j k l + z i j a k l + z j a i k l

def coDiv (h : Mat 4 4) (z : Grad) : T3 4 := fun j k l =>
  ∑ a, ∑ i, h a i * z a i j k l

def work (h : Mat 4 4) (A : T4 4) (d : T3 4) (c : Grad) : ℝ :=
  -(∑ j, ∑ k, ∑ l, ∑ m, d j k l * h j m * A 0 m k l) +
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ r, ∑ s, c 0 i j k l * h i r * h j s * A r s k l) / 2

theorem multiplier (hs : h.IsSymm) (ha : Algebra A) (z : Grad) :
    ∑ a, (multi h h (z a) A a + multi h h A (z a) a) =
      work h A (coDiv h z) (curl z) := by
  unfold multi work coDiv curl
  tensor_ring [hs.apply, ha.left]

def front (ν : V 4) (B : T4 4) : Grad := fun a => ν a • B

set_option backward.isDefEq.respectTransparency.types false in
/-- Exact flux invariance. -/
theorem flux_sub (hs : h.IsSymm) (ha : Algebra A) (hb : Algebra B) (ν : V 4)
    (hd : coDiv h (front ν B) = 0) (hc : curl (front ν B) = 0) :
    ν ⬝ᵥ J h A = ν ⬝ᵥ J h (A - B) := by
  have hp := multiplier hs (ha.sub (hb.smul (1/2))) (front ν B)
  rw [hd, hc, show work _ _ 0 0 = 0 by simp [work]] at hp
  rw [← sub_eq_zero]
  convert hp using 1
  simp only [dotProduct, J, multi, front, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  tensor_ring

private theorem eta_delta (i j : Fin 4) :
    eta 4 i j = (if i = j then 1 else 0) -
      2 * (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) := by
  simp only [eta, diagonal_apply, Fin.val_eq_zero_iff]
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · norm_num [hj]
    · simp [hj, Ne.symm hj]
  · simp [hi]

/-- Negative gradient of a time gap. -/
def forward (c : ℝ) (v : V 4) : V 4 := fun i =>
  (if i = 0 then 1 else 0) - c * v i

private def energy (A : T4 4) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, A i j k l ^ 2

private theorem split_flat (ha : Algebra A) {v : V 4} (hv : ∑ i, v i * v i = 1) (c : ℝ) :
    forward c v ⬝ᵥ J (eta 4) A =
      ((1 - c * v 0)/4 - c/2) * energy A +
      c/2 * (∑ i, ∑ j, ∑ k, ∑ l,
        (A i j k l - (if i = 0 then 1 else 0) * A 0 j k l + v i * A 0 j k l)^2) := by
  simp only [dotProduct, forward, J, multi, eta_delta, energy]
  tensor_ring! [ha.left, hv]

private theorem le_sum {E : Type} [SeminormedAddCommGroup E] {f : Fin 4 → E} {g : Fin 4 → ℝ}
    (h : ∀ i, ‖f i‖^2 ≤ g i) : ‖f‖^2 ≤ ∑ i, g i := by
  have hg : ∀ i, 0 ≤ g i := fun i => le_trans (sq_nonneg _) (h i)
  have hn : 0 ≤ ∑ i, g i := Finset.sum_nonneg (fun i _ => hg i)
  rw [← Real.le_sqrt (norm_nonneg _) hn, pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) hn]
  exact (h i).trans (Finset.single_le_sum (fun j _ => hg j) (Finset.mem_univ i))

private theorem le_energy (A : T4 4) : ‖A‖^2 ≤ energy A := by
  refine le_sum fun i => le_sum fun j => le_sum fun k => le_sum fun l => ?_
  rw [Real.norm_eq_abs, sq_abs]

theorem flat_flux (ha : Algebra A) {v : V 4} {c : ℝ} (hc : c ∈ Icc 0 0.4)
    (h0 : v 0 = 0) (hv : ∑ i, v i * v i = 1) :
    0.05 * ‖A‖ ^ 2 ≤ forward c v ⬝ᵥ J (eta 4) A := by
  rw [split_flat ha hv, h0]
  obtain ⟨hc1, hc2⟩ := hc
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) ?_)
  · exact mul_le_mul (by linarith only [hc2]) (le_energy A) (by positivity)
      (by linarith only [hc2])
  · repeat (apply Finset.sum_nonneg; intro _ _)
    exact sq_nonneg _

theorem J_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} {x : E}
    {h : E → Mat 4 4} {A : E → T4 4} (hh : ContDiffAt ℝ n h x)
    (ha : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => J (h y) (A y)) x := by
  unfold J multi
  smooth_at

private theorem J_pd {h : V 4 → Mat 4 4} {A : V 4 → T4 4} {x : V 4}
    (hh : DifferentiableAt ℝ h x) (ha : DifferentiableAt ℝ A x) (a) :
    pd a (fun y => J (h y) (A y)) x =
      multi (pd a h x) (h x) (A x) (A x) + multi (h x) (pd a h x) (A x) (A x) +
      (multi (h x) (h x) (pd a A x) (A x) + multi (h x) (h x) (A x) (pd a A x)) := by
  unfold J multi
  tangent_deriv (disch := assumption)
  ext
  simp only [Pi.add_apply]
  tensor_ring

def jacD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : V 4 → F)
    (x : V 4) : Fin 4 → F := fun i => pd i A x

def divV (X : V 4 → V 4) (x : V 4) : ℝ := ∑ i, pd i X x i

def variation (h : Mat 4 4) (A : T4 4) (dh : Fin 4 → Mat 4 4) : ℝ :=
  ∑ a, (multi (dh a) h A A a + multi h (dh a) A A a)

theorem div_J {h : V 4 → Mat 4 4} {A : V 4 → T4 4} {x : V 4}
    (hh : DifferentiableAt ℝ h x) (ha : DifferentiableAt ℝ A x)
    (hs : (h x).IsSymm) (halg : Algebra (A x)) :
    divV (fun y => J (h y) (A y)) x =
      variation (h x) (A x) (jacD h x) +
      work (h x) (A x) (coDiv (h x) (jacD A x)) (curl (jacD A x)) := by
  rw [← multiplier hs halg]
  simp only [divV, variation, J_pd hh ha, Pi.add_apply, jacD]
  rw [Finset.sum_add_distrib]

end

/-! ## Quantitative estimates -/

section

variable {E : Type} [SeminormedAddCommGroup E] {ι : Type} [Fintype ι] {s : Hy ℝ}

theorem bpi {x : Hy (ι → E)} (h : ∀ i, ‖x i‖ ≲ s) : ‖x‖ ≲ s := by
  calc
    ‖x‖ ≲ ∑ i, ‖x i‖ := Bound.of_le (by filter_upwards with n; positivity) (by
        filter_upwards with n
        exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
          Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i))
    _ ≲ s := Bound.sum (fun i _ => h i)

theorem beval {x : Hy (ι → E)} (h : ‖x‖ ≲ s) (i : ι) : ‖x i‖ ≲ s :=
  (Bound.of_le (by filter_upwards with n; positivity)
    (by filter_upwards with n; exact norm_le_pi_norm _ i)).trans h

theorem breal {x : Hy ℝ} (h : x ≲ s) : ‖x‖ ≲ s := h.abs

theorem of_breal {x : Hy ℝ} (h : ‖x‖ ≲ s) : x ≲ s := by
  simpa only [Bound, Real.norm_eq_abs, abs_abs] using h

theorem bmat {x : Hy (Mat 4 4)} (h : ‖x‖ ≲ s) (i j) : x i j ≲ s :=
  of_breal (beval (beval (x := fun a b => x a b) h i) j)

theorem b4 {x : Hy (T4 4)} (h : ‖x‖ ≲ s) (i j k l) : x i j k l ≲ s :=
  of_breal (beval (beval (beval (beval h i) j) k) l)

theorem bvec {x : Hy (ι → ℝ)} (h : ‖x‖ ≲ s) (i) : x i ≲ s := of_breal (beval h i)

private theorem b3 {x : Hy (T3 4)} (h : ‖x‖ ≲ s) (i j k) : x i j k ≲ s :=
  of_breal (beval (beval (beval h i) j) k)

theorem bmul {x y : Hy ℝ} (hx : x ≲ 1) (hy : y ≲ s) : x * y ≲ s := by ugrow [hx, hy]
theorem bmul' {x y : Hy ℝ} (hx : x ≲ s) (hy : y ≲ 1) : x * y ≲ s := by ugrow [hx, hy]
private theorem bdiv {x : Hy ℝ} {d : ℝ} (hx : x ≲ s) : x / d ≲ s := by ugrow [hx]

theorem bdot {x y : Hy (ι → ℝ)} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ s) :
    x ⬝ᵥ y ≲ s :=
  Bound.sum (fun i _ => bmul (bvec hx i) (bvec hy i))

end

local macro "bsums" : tactic => `(tactic| repeat (apply Bound.sum; intro _ _))

private theorem multi_b {p q : Hy (Mat 4 4)} {A : Hy (T4 4)} {P Q R : Hy ℝ}
    (hp : ‖p‖ ≲ P) (hq : ‖q‖ ≲ Q) (ha : ‖A‖ ≲ R) :
    ‖multi p q A A‖ ≲ P * Q * R * R := by
  refine bpi fun a => breal <| Bound.add (bdiv <| Bound.neg ?_) (bdiv <| bmul (.const _) ?_)
  · bsums
    exact (((bmat hp ..).mul (bmat hq ..)).mul (b4 ha ..)).mul ((b4 ha ..).sub (b4 ha ..))
  · bsums
    exact (((bmat hp ..).mul (bmat hq ..)).mul (b4 ha ..)).mul (b4 ha ..)

section

variable {h : Hy (Mat 4 4)} {A : Hy (T4 4)} {R S : Hy ℝ}

theorem J_b (hh : ‖h‖ ≲ 1) (ha : ‖A‖ ≲ R) : ‖J h A‖ ≲ R ^ 2 :=
  (multi_b hh hh ha).trans (by ugrow [])

theorem variation_b {dh : Hy (Fin 4 → Mat 4 4)} (hh : ‖h‖ ≲ 1) (ha : ‖A‖ ≲ R)
    (hd : ‖dh‖ ≲ S) : variation h A dh ≲ S * R ^ 2 :=
  Bound.sum (fun a _ =>
    .add ((bvec (multi_b (beval hd a) hh ha) a).trans (by ugrow []))
      ((bvec (multi_b hh (beval hd a) ha) a).trans (by ugrow [])))

theorem work_b {d : Hy (T3 4)} {c : Hy Grad}
    (hh : ‖h‖ ≲ 1) (ha : ‖A‖ ≲ R) (hd : ‖d‖ ≲ S) (hc : ‖c‖ ≲ S) :
    work h A d c ≲ S * R := by
  refine Bound.add (.neg ?_) (bdiv ?_)
  · bsums
    exact (bmul' (b3 hd ..) (bmat hh ..)).mul (b4 ha ..)
  · bsums
    exact (bmul' (bmul' (b4 (beval hc _) ..) (bmat hh ..)) (bmat hh ..)).mul (b4 ha ..)

private theorem J_diff (h g : Mat 4 4) (A : T4 4) :
    J h A - J g A = multi (h-g) h A A + multi g (h-g) A A := by
  ext
  simp only [J, multi, Pi.sub_apply, Pi.add_apply, Matrix.sub_apply]
  tensor_ring

private theorem flux_diff {ν : Hy (V 4)} (hh : ‖h - eta 4‖ ≺ 1) (hn : ‖ν‖ ≲ 1) :
    ν ⬝ᵥ J h A - ν ⬝ᵥ J (eta 4) A ≺₀ ‖A‖ ^ 2 := by
  simp only [← dotProduct_sub, J_diff, dotProduct_add]
  have ha : ‖A‖ ≲ ‖A‖ := .rfl
  have hh' : ‖h‖ ≲ 1 := by vgrow! [hh]
  ugrow [hh, bdot hn (multi_b (.refl ‖h - eta 4‖) hh' ha),
    bdot hn (multi_b (Bound.const ‖eta 4‖) (.refl ‖h - eta 4‖) ha)]

theorem coercive {c : ℝ} {v : Hy (V 4)}
    (hh : ‖h - eta 4‖ ≺ 1) (ha : Ev (Algebra A)) (hc : c ∈ Icc 0 0.4)
    (hv : ‖v‖ ≲ 1) (hu : Ev (v 0 = 0 ∧ ∑ i, v i * v i = 1)) :
    Ev (0.01 * ‖A‖ ^ 2 ≤ forward c v ⬝ᵥ J h A) := by
  have hf : ‖forward c v‖ ≲ 1 := bpi fun i =>
    breal ((Bound.const _).sub (bmul (.const _) (bvec hv i)))
  filter_upwards [flux_diff (A := A) hh hf (show 0 < 0.04 by norm_num), ha, hu] with i hi ha hu
  rw [abs_of_nonneg (sq_nonneg ‖A‖)] at hi
  linarith only [(abs_le.mp hi).1, flat_flux ha hc hu.1 hu.2]

end

/-! ## Near-standard estimates -/

section

variable {E F : Type} [NormedAddCommGroup E] {x : Hy E} {a : E}

theorem nb (hx : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, hC, he⟩ := hx.bounded
  exact bound_one_iff.mpr ⟨C, by
    filter_upwards [he] with i hi
    simpa only [abs_norm] using hi.le⟩

theorem close (h : ‖x - a‖ ≺ 1) : Near (𝓝 a) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.lt_mul he] with i hi
  simpa only [dist_eq_norm, abs_norm, abs_one, mul_one] using hi

theorem small (hx : Near (𝓝 a) x) : ‖x - a‖ ≺ 1 := by
  refine Little.strict (fun C hc => ?_) (.of_forall one_ne_zero)
  filter_upwards [Metric.tendsto_nhds.mp hx.tendsto C hc] with i hi
  simpa only [dist_eq_norm, abs_norm, abs_one, mul_one] using hi.le

private theorem near_lip [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : DifferentiableAt ℝ f a) (hx : Near (𝓝 a) x) :
    ‖f x - f a‖ ≲ ‖x - a‖ :=
  Bound.of_big (hf.hasFDerivAt.isBigO_sub.comp_tendsto hx.tendsto).norm_norm

end

/-! ## Fixed config and sector halo -/

set_option genInjectivity false in
set_option genSizeOf false in
structure Config where
  w : ℝ
  cap : ℝ
  g : V 4 → Mat 4 4
  D : V 4 → T4 4
  o : Rose
  c : Charge
  L : V 4 → T4 4
  valid : o.Valid
  inp : Input w cap g D
  etched : Etched o c D
  model : Leading o c L

namespace Config

variable (p : Config)

def h (y : V 4) := (p.g y)⁻¹
def A (y : V 4) := p.D y - p.L y
def stress (y : V 4) := J (p.h y) (p.A y)

theorem wall : p.w < 0.4 := lt_trans p.inp.wall.2 (by norm_num)

theorem w1 : p.w < 1 := lt_trans p.wall (by norm_num)

variable {x : V 4}

theorem mx (hx : x ∈ zone p.w) : MaxwellAt (fun _ => eta 4) p.L x :=
  p.model.maxwell _ (zone_mono p.w1.le hx)

theorem symm (hx : x ∈ sector p.w p.cap) : (p.h x).IsSymm :=
  (p.inp.metric _ hx).isSymm.inv

theorem alg (hx : x ∈ sector p.w p.cap) : Algebra (p.A x) :=
  (algebra (p.inp.maxwell _ hx).weyl).sub (algebra (p.mx hx.1).weyl)

theorem A_cd (hx : x ∈ sector p.w p.cap) : ContDiffAt ℝ ∞ p.A x :=
  (p.inp.maxwell _ hx).cd.sub (p.mx hx.1).cd

theorem h_cd (hx : x ∈ sector p.w p.cap) : ContDiffAt ℝ ∞ p.h x :=
  (p.inp.metric _ hx).contDiffAt.matrix_inv (p.inp.metric _ hx).det_ne

theorem stress_cd (hx : x ∈ sector p.w p.cap) : ContDiffAt ℝ ∞ p.stress x :=
  J_cd (p.h_cd hx) (p.A_cd hx)

end Config

structure Tip (p : Config) (y : Hy (V 4)) : Prop where
  mem : Ev (y ∈ sector p.w p.cap)
  thin : gap y ≺ 1

namespace Tip
open Ultra.Extensions

variable {p : Config} {y : Hy (V 4)}

theorem pos (t : Tip p y) : Ev (0 < gap y) :=
  t.mem.mono fun hy => gap_pos p.wall hy.1

theorem alg (t : Tip p y) : Ev (Algebra (p.A y)) := t.mem.mono fun hy => p.alg hy

private theorem normalized (t : Tip p y) :
    ∃ (x : Hy (V 4)), (∃ z ∈ zone p.w, Near (𝓝 z) x) ∧ Ev (x ∈ zone p.w) ∧
      Ev (gap y • x = y) := by
  let x : Hy (V 4) := (gap y)⁻¹ • y
  have h : Ev (x ∈ zone p.w ∩ gap ⁻¹' Icc 1 1) := by
    filter_upwards [t.mem, t.pos] with i hi hp
    refine ⟨smul_mem_zone (inv_pos.mpr hp) hi.1, ?_⟩
    rw [mem_preimage, gap_smul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨z, hz, hn⟩ := (isCompact_zone_inter p.wall one_pos 1).exists_near h
  exact ⟨x, ⟨z, hz.1, hn⟩, h.mono (fun hx => hx.1),
    t.pos.mono fun hp => smul_inv_smul₀ hp.ne' _⟩

private theorem pd_dilate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : V 4} {f : V 4 → E} {d : ℝ} (hf : DifferentiableAt ℝ f (d • x)) (i) :
    pd i (fun z => f (d • z)) x = d • pd i f (d • x) := by
  tangent_deriv (disch := assumption)
  rw [zero_smul, zero_add, map_smul]
  rfl

private theorem metric (t : Tip p y) :
    ‖p.g y - eta 4‖ ≲ gap y ^ (0.62 : ℝ) ∧
    ‖jacD p.g y‖ ≲ gap y ^ (-0.38 : ℝ) := by
  obtain ⟨x, ⟨z, hz, hn⟩, hx, he⟩ := t.normalized
  have hj := p.inp.flat _ z x t.pos t.thin hz hn hx
  constructor
  · exact Bound.trans (Bound.of_ev_eq (he.mono (fun he => by rw [he])))
      (Budget.bound_base.mp hj.val)
  refine bpi fun i => ?_
  change ‖pd i p.g y‖ ≲ _
  have hi : ‖gap y • pd i p.g y‖ ≲ gap y ^ (0.62 : ℝ) := by
    refine Bound.trans (Bound.of_ev_eq ?_) (Budget.bound_base.mp (hj.pd (k := 0) i).val)
    filter_upwards [he, t.mem] with n he hn
    have hf : DifferentiableAt ℝ p.g (gap y • x) := by
      rw [he]; exact (p.inp.metric _ hn).contDiffAt.differentiableAt (by decide)
    rw [pd_sub_const, pd_dilate hf, he]
  vgrow [hi, t.pos]

private theorem cd_inv {g : Mat 4 4} (hg : g.det ≠ 0) :
    ContDiffAt ℝ 1 Inv.inv g := contDiffAt_id.matrix_inv hg

private theorem near_g (t : Tip p y) : Near (𝓝 (eta 4)) (p.g y) := close (by
  ugrow [t.metric.1, t.pos, t.thin])

private theorem h_res (t : Tip p y) :
    ‖p.h y - eta 4‖ ≲ gap y ^ (0.62 : ℝ) := by
  simpa only [Config.h, inv_eta] using (near_lip ((cd_inv (lorentz_eta 4).det_ne).differentiableAt
    one_ne_zero) t.near_g).trans t.metric.1

theorem h_small (t : Tip p y) : ‖p.h y - eta 4‖ ≺ 1 := by ugrow [t.h_res, t.pos, t.thin]

theorem h_b (t : Tip p y) : ‖p.h y‖ ≲ 1 := nb (close t.h_small)

private theorem h_pd (t : Tip p y) :
    ‖jacD p.h y‖ ≲ gap y ^ (-0.38 : ℝ) := by
  have hi := nb (t.near_g.map_nhds
    ((cd_inv (lorentz_eta 4).det_ne).continuousAt_fderiv one_ne_zero))
  refine bpi fun i => ?_
  have he : Ev (jacD p.h y i = fderiv ℝ Inv.inv (p.g y) (jacD p.g y i)) := by
    filter_upwards [t.mem] with n hn
    have m := p.inp.metric _ hn
    exact pd_fun_comp (i := i) ((cd_inv m.det_ne).differentiableAt one_ne_zero)
      (m.contDiffAt.differentiableAt (by decide))
  vgrow [he, hi, beval t.metric.2 i]

private theorem model_b (t : Tip p y) : ‖p.L y‖ ≲ gap y ^ (-3 : ℝ) := by
  obtain ⟨x, ⟨z, hz, hn⟩, hx, he⟩ := t.normalized
  have hb := nb (hn.map_nhds (p.mx hz).cd.continuousAt)
  have h : Ev (gap y ^ 3 • p.L y = p.L x) := by
    filter_upwards [hx, he, t.pos] with i hx he hp
    simpa only [he] using p.model.homog _ (zone_mono p.w1.le hx) _ hp
  vgrow [t.pos, hb, h]

private theorem pd_homog {p : Config} {d : ℝ} (hd : 0 < d) {x : V 4}
    (hz : zone 1 ∈ 𝓝 (d • x)) (i) :
    d ^ 4 • pd i p.L (d • x) = pd i p.L x := by
  have he : d ^ 3 • (fun z => p.L (d • z)) =ᶠ[𝓝 x] p.L := by
    have hc : Tendsto (fun z => d • z) (𝓝 x) (𝓝 (d • x)) :=
      tendsto_const_nhds.smul tendsto_id
    filter_upwards [hc.eventually (show ∀ᶠ z in 𝓝 (d • x), z ∈ zone 1 from hz)] with z hz
    have hz' : z ∈ zone 1 := by
      simpa only [inv_smul_smul₀ hd.ne'] using smul_mem_zone (inv_pos.mpr hd) hz
    exact p.model.homog _ hz' _ hd
  have hf := (p.model.maxwell _ (mem_of_mem_nhds hz)).cd.differentiableAt (by decide)
  have h := (he.pd i).eq_of_nhds
  rwa [pd_const_smul, pd_dilate hf, smul_smul, ← pow_succ] at h

private theorem model_pd (t : Tip p y) (hint : Ev (zone 1 ∈ 𝓝 y)) :
    ‖jacD p.L y‖ ≲ gap y ^ (-4 : ℝ) := by
  obtain ⟨x, ⟨z, hz, hn⟩, -, he⟩ := t.normalized
  refine bpi fun i => ?_
  have hb := nb (hn.map_nhds ((p.mx hz).cd.pd (m := 0) i (by decide)).continuousAt)
  have h : Ev (gap y ^ 4 • jacD p.L y i = pd i p.L x) := by
    filter_upwards [hint, he, t.pos] with n hi he hp
    simpa only [he, jacD] using pd_homog (p := p) hp (x := x) (by rwa [he]) i
  vgrow [t.pos, hb, h]

private theorem gamma (t : Tip p y) :
    ‖Coord.christ p.g y‖ ≲ gap y ^ (-0.38 : ℝ) := by
  refine bpi fun i => bpi fun j => bpi fun k => breal ?_
  have b := fun i => bmat (beval t.metric.2 i)
  exact bmul (.const _) (Bound.sum fun l _ => bmul (bmat t.h_b i l)
    (((b j k l).add (b k j l)).sub (b l j k)))

end Tip

/-! ## Maxwell residuals -/

def tr (h : Mat 4 4) (A : T4 4) : Mat 4 4 := of fun j l =>
  ∑ i, ∑ k, h i k * A i j k l

theorem tr_sub (h : Mat 4 4) (A B : T4 4) :
    tr h (A - B) = tr h A - tr h B := by
  ext
  simp only [tr, Matrix.sub_apply, of_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem tr_sub_left (h g : Mat 4 4) (A : T4 4) :
    tr (h - g) A = tr h A - tr g A := by
  ext
  simp only [tr, Matrix.sub_apply, of_apply, sub_mul, Finset.sum_sub_distrib]

theorem tr_b {h : Hy (Mat 4 4)} {A : Hy (T4 4)} {r s : Hy ℝ}
    (hh : ‖h‖ ≲ r) (ha : ‖A‖ ≲ s) : ‖tr h A‖ ≲ r * s := by
  refine bpi (x := fun j l => tr h A j l) fun j => bpi fun l => breal ?_
  simp only [tr, of_apply]
  exact Bound.sum (fun i _ => Bound.sum fun k _ => (bmat hh i k).mul (b4 ha i j k l))

private theorem tr_zero {g : Mat 4 4} {A : T4 4} (hw : Weyl g A) : tr g⁻¹ A = 0 :=
  Matrix.ext fun j l => hw.trace j l

theorem Tip.trace {p : Config} {y : Hy (V 4)} (t : Tip p y) :
    ‖tr (p.h y) (p.A y)‖ ≲ gap y ^ (-2.38 : ℝ) := by
  have he : Ev (tr (p.h y) (p.A y) = -tr (p.h y - eta 4) (p.L y)) := by
    filter_upwards [t.mem] with i hi
    have h := tr_zero (p.mx hi.1).weyl
    rw [inv_eta] at h
    rw [Config.A, Config.h, tr_sub, tr_zero (p.inp.maxwell _ hi).weyl, tr_sub_left, h,
      sub_zero, zero_sub]
  vgrow [he, tr_b t.h_res t.model_b, t.pos]

private theorem curl_sub (x y : Grad) :
    curl (x - y) = curl x - curl y := by
  ext; simp only [curl, Pi.sub_apply]; abel

private theorem coDiv_sub (h : Mat 4 4) (x y : Grad) :
    coDiv h (x - y) = coDiv h x - coDiv h y := by
  ext
  simp only [coDiv, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem coDiv_sub_left (h g : Mat 4 4) (x : Grad) :
    coDiv (h - g) x = coDiv h x - coDiv g x := by
  ext
  simp only [coDiv, Pi.sub_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem curl_b {x : Hy Grad} {s : Hy ℝ} (hx : ‖x‖ ≲ s) : ‖curl x‖ ≲ s := by
  refine bpi fun a => bpi fun i => bpi fun j => bpi fun k => bpi fun l => breal ?_
  have b := fun a => b4 (beval hx a)
  exact ((b a i j k l).add (b i j a k l)).add (b j a i k l)

private theorem coDiv_b {x : Hy Grad} {h : Hy (Mat 4 4)} {r s : Hy ℝ}
    (hh : ‖h‖ ≲ r) (hx : ‖x‖ ≲ s) :
    ‖coDiv h x‖ ≲ r * s := by
  refine bpi fun j => bpi fun k => bpi fun l => breal ?_
  unfold coDiv
  exact Bound.sum fun a _ => Bound.sum fun i _ => (bmat hh a i).mul (b4 (beval hx a) i j k l)

private theorem equations {g : V 4 → Mat 4 4} {D : V 4 → T4 4} {y : V 4}
    (he : MaxwellAt g D y) :
    curl (Coord.nabla4 g D y) = 0 ∧ coDiv (g y)⁻¹ (Coord.nabla4 g D y) = 0 := by
  constructor
  · ext; exact he.curl ..
  · ext; exact he.div ..

private theorem nabla_eta (D : V 4 → T4 4) (y : V 4) :
    Coord.nabla4 (fun _ => eta 4) D y = jacD D y := by
  have hz : Coord.christ (fun _ => eta 4) y = 0 := by
    ext; simp [Coord.christ, pd_const]
  ext; simp [Coord.nabla4, hz, jacD]

namespace Config

private def err (p : Config) (y : V 4) : Grad := jacD p.D y - Coord.nabla4 p.g p.D y

private theorem residual (p : Config) {y : V 4} (hy : y ∈ sector p.w p.cap) :
    curl (jacD p.A y) = curl (p.err y) ∧
    coDiv (p.h y) (jacD p.A y) = coDiv (p.h y) (p.err y) -
      coDiv (p.h y - eta 4) (jacD p.L y) := by
  have hd := p.inp.maxwell y hy
  have hl := p.mx hy.1
  have e : jacD p.A y = jacD p.D y - jacD p.L y :=
    funext fun _ => pd_fun_sub (hd.cd.differentiableAt (by decide))
      (hl.cd.differentiableAt (by decide))
  have el := equations hl
  rw [nabla_eta, inv_eta] at el
  simp only [e, err, curl_sub, h, coDiv_sub, coDiv_sub_left, el.1, el.2,
    (equations hd).1, (equations hd).2, sub_zero, and_self]

/-- Envelope for both the unknown and the background error. -/
def H (p : Config) (y : V 4) := gap y ^ (-2.3875 : ℝ) + ‖p.A y‖

end Config

namespace Tip

variable {p : Config} {y : Hy (V 4)}

private theorem A_H (t : Tip p y) : ‖p.A y‖ ≲ p.H y := by
  unfold Config.H
  ugrow [t.pos]

private theorem baseline (t : Tip p y) : gap y ^ (-2.3875 : ℝ) ≲ p.H y := by
  unfold Config.H
  ugrow [t.pos]

private theorem D_H (t : Tip p y) :
    ‖p.D y‖ ≲ gap y ^ (-0.6125 : ℝ) * p.H y := by
  have b := t.A_H
  unfold Config.A at b
  vgrow! [t.model_b, b, t.pos, t.thin, t.baseline]

private theorem err_b (t : Tip p y) :
    ‖p.err y‖ ≲ gap y ^ (-0.9925 : ℝ) * p.H y := by
  refine bpi fun a => bpi fun i => bpi fun j => bpi fun k => bpi fun l => breal ?_
  simp only [Config.err, Pi.sub_apply, jacD, Coord.nabla4, sub_sub_cancel]
  have b := b3 t.gamma
  have c := b4 t.D_H
  exact Bound.sum fun r _ => Bound.trans
    (((((b r a i).mul (c r j k l)).add ((b r a j).mul (c i r k l))).add
      ((b r a k).mul (c i j r l))).add ((b r a l).mul (c i j k r)))
    (by ugrow [t.pos])

private theorem curl_res (t : Tip p y) :
    ‖curl (jacD p.A y)‖ ≲ gap y ^ (-0.9925 : ℝ) * p.H y := by
  have he : Ev (curl (jacD p.A y) = curl (p.err y)) := t.mem.mono fun h => (p.residual h).1
  vgrow [he, curl_b t.err_b]

private theorem div_res (t : Tip p y) (hi : Ev (zone 1 ∈ 𝓝 y)) :
    ‖coDiv (p.h y) (jacD p.A y)‖ ≲ gap y ^ (-0.9925 : ℝ) * p.H y := by
  have he : Ev (coDiv (p.h y) (jacD p.A y) = coDiv (p.h y) (p.err y) -
      coDiv (p.h y - eta 4) (jacD p.L y)) :=
    t.mem.mono fun h => (p.residual h).2
  vgrow [he, coDiv_b t.h_b t.err_b, coDiv_b t.h_res (t.model_pd hi), t.pos, t.baseline]

/-- Bulk cost is strictly lower order against spacetime weight. -/
theorem divergence (t : Tip p y) (hi : Ev (zone 1 ∈ 𝓝 y)) :
    divV p.stress y ≺ p.H y ^ 2 / gap y := by
  have he : Ev (divV p.stress y = variation (p.h y) (p.A y) (jacD p.h y) +
      work (p.h y) (p.A y) (coDiv (p.h y) (jacD p.A y)) (curl (jacD p.A y))) :=
    t.mem.mono fun h => div_J ((p.h_cd h).differentiableAt (by decide))
      ((p.A_cd h).differentiableAt (by decide)) (p.symm h) (p.alg h)
  ugrow [he, variation_b t.h_b t.A_H t.h_pd, work_b t.h_b t.A_H (t.div_res hi) t.curl_res,
    t.pos, t.thin, t.baseline]

end Tip

/-! ## Weighted current -/

/-- Signed face function. `face (-1)` is nonpositive and `face w` nonnegative
in the sector. `face 0.4` is the foliation gap. -/
def face (c : ℝ) (y : V 4) : ℝ := c * rad (sp y) - y 0

theorem face_cont (c : ℝ) : Continuous (face c) :=
  (continuous_const.mul (continuous_rad.comp continuous_sp)).sub (continuous_apply 0)

theorem face_cd {y : V 4} (hy : sp y ≠ 0) (c : ℝ) : ContDiffAt ℝ ∞ (face c) y := by
  unfold face
  smooth_at
  exact contDiffAt_rad hy

def unit (y : V 4) : V 4 := tx 0 (dir (sp y))

private theorem unit_zero (y : V 4) : unit y 0 = 0 := tx_zero ..

private theorem unit_dot (y v : V 4) :
    unit y ⬝ᵥ v = dir (sp y) ⬝ᵥ sp v := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [unit, tx_zero, tx_succ, zero_mul, zero_add]
  rfl

private theorem unit_one {y : V 4} (hy : sp y ≠ 0) : unit y ⬝ᵥ unit y = 1 := by
  rw [unit_dot, unit, sp_tx]
  exact rad_eq_one.mp (rad_dir hy)

theorem forward_dot (c : ℝ) (y v : V 4) :
    forward c (unit y) ⬝ᵥ v = v 0 - c * (unit y ⬝ᵥ v) := by
  simp only [dotProduct, forward]
  tensor_ring!

theorem d_face {y : V 4} (hy : sp y ≠ 0) (v : V 4) (c : ℝ) :
    fderiv ℝ (face c) y v = -(forward c (unit y) ⬝ᵥ v) := by
  unfold face
  tangent_deriv
  · rw [fderiv_rad hy, ← unit_dot y v]
    rw [forward_dot]
    ring
  · exact differentiableAt_rad hy

private theorem unit_dot_self {y : V 4} (hy : sp y ≠ 0) :
    unit y ⬝ᵥ y = rad (sp y) := by
  rw [unit_dot, dir, smul_dotProduct, ← rad_sq, smul_eq_mul, sq,
    inv_mul_cancel_left₀ (rad_pos_iff.mpr hy).ne']

def tweak (y : V 4) : V 4 :=
  -y + (0.0001 * y 0) • Pi.single 0 1

private theorem tweak_cd (y : V 4) : ContDiffAt ℝ ∞ tweak y := by
  unfold tweak
  smooth_at

private theorem d_face_tweak {y : V 4} (hy : sp y ≠ 0) (c : ℝ) :
    fderiv ℝ (face c) y (tweak y) = -face c y - 0.0001 * y 0 := by
  rw [d_face hy, tweak, dotProduct_add, dotProduct_neg, dotProduct_smul,
    dotProduct_single, forward_dot, unit_dot_self hy]
  simp [forward, unit_zero, face]
  ring

theorem divV_smul {f : V 4 → ℝ} {X : V 4 → V 4} {y : V 4}
    (hf : DifferentiableAt ℝ f y) (hx : DifferentiableAt ℝ X y) :
    divV (fun z => f z • X z) y = f y * divV X y + fderiv ℝ f y (X y) := by
  rw [fderiv_apply_eq_sum_pd]
  simp only [divV, pd_fun_smul hf hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring!

private theorem divV_add {X Y : V 4 → V 4} {y : V 4}
    (hx : DifferentiableAt ℝ X y) (hy : DifferentiableAt ℝ Y y) :
    divV (fun z => X z + Y z) y = divV X y + divV Y y := by
  simp only [divV, pd_fun_add hx hy, Pi.add_apply, Finset.sum_add_distrib]

private theorem div_tweak (y : V 4) : divV tweak y = -3.9999 := by
  have h (i) : pd i tweak y = -(Pi.single i 1 : V 4) +
      (0.0001 * (Pi.single i 1 : V 4) 0) • Pi.single 0 1 := by
    unfold tweak
    tangent_deriv
    simp
  simp only [divV, h, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  rw [show (-3.9999 : ℝ) = -4 + 0.0001 by norm_num]
  tensor_ring!

namespace Config

/-- Barrier has divergence roughly -(4-3.995) times d^-3.995; since
-3.995 = 0.78 - 2 * 2.3875 it absorbs the background contribution.
A small time tilt also makes it strictly outflow on the faces. -/
def current (p : Config) (y : V 4) : V 4 :=
  gap y ^ (1.78 : ℝ) • p.stress y + gap y ^ (-3.995 : ℝ) • tweak y

def weight (p : Config) (y : V 4) : ℝ :=
  0.001 * gap y ^ (0.78 : ℝ) * ‖p.A y‖ ^ 2

variable (p : Config) {y : V 4}

theorem pos (hy : y ∈ sector p.w p.cap) : 0 < gap y := gap_pos p.wall hy.1

theorem sp_ne (hy : y ∈ sector p.w p.cap) : sp y ≠ 0 := rad_pos_iff.mp hy.1.1

private theorem gap_pow (hy : y ∈ sector p.w p.cap) (a : ℝ) :
    ContDiffAt ℝ ∞ (fun z => gap z ^ a) y :=
  (contDiffAt_gap (p.sp_ne hy)).rpow_const_of_ne (p.pos hy).ne'

theorem current_cd (hy : y ∈ sector p.w p.cap) : ContDiffAt ℝ ∞ p.current y :=
  ((p.gap_pow hy _).smul (p.stress_cd hy)).add ((p.gap_pow hy _).smul (tweak_cd y))

theorem weight_nn (hy : y ∈ sector p.w p.cap) : 0 ≤ p.weight y := by
  have := p.pos hy
  unfold weight; positivity

theorem weight_cont (hy : y ∈ sector p.w p.cap) : ContinuousAt p.weight y :=
  (continuousAt_const.mul (p.gap_pow hy _).continuousAt).mul
    ((p.A_cd hy).continuousAt.norm.pow _)

private theorem div_pow (hy : y ∈ sector p.w p.cap) (a : ℝ) {X : V 4 → V 4}
    (hx : DifferentiableAt ℝ X y) :
    divV (fun z => gap z ^ a • X z) y =
      gap y ^ a * divV X y +
      (a * gap y ^ (a-1)) * fderiv ℝ (face 0.4) y (X y) := by
  have hd := (face_cd (p.sp_ne hy) 0.4).differentiableAt (by decide)
  change DifferentiableAt ℝ gap y at hd
  have ha := hd.hasFDerivAt.rpow_const (p := a) (.inl (p.pos hy).ne')
  rw [divV_smul ha.differentiableAt hx, ha.fderiv]
  rfl

theorem face_flux (hy : y ∈ sector p.w p.cap) (c : ℝ) :
    fderiv ℝ (face c) y (p.current y) =
      gap y ^ (1.78 : ℝ) * -(forward c (unit y) ⬝ᵥ p.stress y) +
      gap y ^ (-3.995 : ℝ) * (-face c y - 0.0001 * y 0) := by
  rw [current, map_add, map_smul, map_smul, d_face_tweak (p.sp_ne hy), d_face (p.sp_ne hy)]
  rfl

private theorem time_le (hy : y ∈ sector p.w p.cap) : y 0 ≤ gap y := by
  have he := zone_mono p.inp.wall.2.le hy.1
  unfold gap
  linarith only [he.2.2, he.1]

private theorem div_tweak_le (hy : y ∈ sector p.w p.cap) :
    divV (fun z => gap z ^ (-3.995 : ℝ) • tweak z) y ≤
      -0.004 * gap y ^ (-3.995 : ℝ) := by
  have hp := p.pos hy
  have he : -gap y - 0.0001 * gap y ≤ -face 0.4 y - 0.0001 * y 0 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (p.time_le hy) (by norm_num)) _
  rw [p.div_pow hy _ ((tweak_cd y).differentiableAt (by decide)), div_tweak,
    d_face_tweak (p.sp_ne hy)]
  have hm : -3.995 * gap y ^ ((-3.995 : ℝ) - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  refine (add_le_add le_rfl (mul_le_mul_of_nonpos_left he hm)).trans ?_
  have ht := Real.rpow_add_one hp.ne' ((-3.995 : ℝ) - 1)
  rw [sub_add_cancel] at ht
  linarith only [ht, Real.rpow_pos_of_pos hp (-3.995)]

private theorem div_le (hy : y ∈ sector p.w p.cap)
    (hf : 0.01 * ‖p.A y‖ ^ 2 ≤ forward 0.4 (unit y) ⬝ᵥ p.stress y)
    (he : gap y ^ (1.78 : ℝ) * divV p.stress y ≤
      0.004 * gap y ^ (-3.995 : ℝ) + p.weight y) :
    divV p.current y ≤ -p.weight y := by
  have hp := p.pos hy
  have ds := (p.stress_cd hy).differentiableAt (by decide)
  have dt := (tweak_cd y).differentiableAt (by decide)
  have dg := fun a => (p.gap_pow hy a).differentiableAt (by decide)
  unfold current
  rw [divV_add ((dg _).fun_smul ds) ((dg _).fun_smul dt),
    p.div_pow hy _ ds, d_face (p.sp_ne hy), show (1.78 : ℝ) - 1 = 0.78 by norm_num]
  refine (add_le_add (add_le_add he
    (mul_le_mul_of_nonneg_left (neg_le_neg hf) (by positivity))) (p.div_tweak_le hy)).trans ?_
  have hw := p.weight_nn hy
  unfold weight at hw ⊢
  linarith only [hw]

end Config

namespace Tip

variable {p : Config} {y : Hy (V 4)}

theorem unit_b (t : Tip p y) : ‖unit y‖ ≲ 1 :=
  Bound.of_le (.of_forall (norm_nonneg _)) (t.mem.mono fun hy =>
    (norm_le_rad _).trans (rad_eq_one.mpr (unit_one (p.sp_ne hy))).le)

private theorem coercion (t : Tip p y) {c : ℝ} (hc : c ∈ Icc 0 0.4) :
    Ev (0.01 * ‖p.A y‖ ^ 2 ≤ forward c (unit y) ⬝ᵥ p.stress y) :=
  coercive t.h_small t.alg hc t.unit_b
    (t.mem.mono fun hy => ⟨unit_zero _, unit_one (p.sp_ne hy)⟩)

theorem div_le (t : Tip p y) (hi : Ev (zone 1 ∈ 𝓝 y)) :
    Ev (divV p.current y ≤ -p.weight y) := by
  have he : Ev (gap y ^ (1.78 : ℝ) * divV p.stress y ≤
      0.004 * gap y ^ (-3.995 : ℝ) + p.weight y) := by
    have hd := t.divergence hi
    unfold Config.H at hd; unfold Config.weight
    ugrow [hd, t.pos]
  filter_upwards [t.mem, t.coercion (right_mem_Icc.mpr (by norm_num)), he] with i hy hf he
  exact p.div_le hy hf he

private theorem face_neg (t : Tip p y) {c : ℝ} (hc : c ∈ Icc p.w 0.4) :
    Ev (fderiv ℝ (face c) y (p.current y) < 0) := by
  have hp := p.inp.wall.1.trans_le hc.1
  filter_upwards [t.mem, t.coercion ⟨hp.le, hc.2⟩] with i hy hf
  have hg := p.pos hy
  rw [p.face_flux hy]
  apply add_neg_of_nonpos_of_neg
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr
      ((mul_nonneg (by norm_num) (sq_nonneg _)).trans hf))
  · apply mul_neg_of_pos_of_neg (by positivity)
    have hz := zone_mono hc.1 hy.1
    unfold face
    linarith only [hz.2.2, mul_pos hp hz.1]

theorem wall_neg (t : Tip p y) : Ev (fderiv ℝ (face p.w) y (p.current y) < 0) :=
  t.face_neg ⟨le_rfl, p.wall.le⟩

theorem cone_pos_of_flux (t : Tip p y) (hc : Ev (face (-1) y = 0))
    (hf : forward (-1) (unit y) ⬝ᵥ p.stress y ≲ gap y ^ (-4.77 : ℝ)) :
    Ev (0 < fderiv ℝ (face (-1)) y (p.current y)) := by
  have he : Ev (fderiv ℝ (face (-1)) y (p.current y) =
      gap y ^ (1.78 : ℝ) * -(forward (-1) (unit y) ⬝ᵥ p.stress y) +
      gap y ^ (-3.995 : ℝ) * (gap y / 14000)) := by
    filter_upwards [hc, t.mem] with i hc hy
    rw [p.face_flux hy]
    have : -face (-1) y - 0.0001 * y 0 = gap y / 14000 := by
      unfold face at *
      unfold gap
      linarith only [hc]
    rw [this]
  ugrow [he, hf, t.pos, t.thin]

end Tip

/-! ## Cap estimate -/

open MeasureTheory Metric

/-- Required input from cone estimate. -/
def Flux (p : Config) : Prop :=
  ∀ y : Hy (V 4), Tip p y → Ev (face (-1) y = 0) →
    forward (-1) (unit y) ⬝ᵥ p.stress y ≲ gap y ^ (-4.77 : ℝ)

variable {p : Config}

private theorem tiny : ∃ d : Hy ℝ, Ev (0 < d) ∧ d ≺ 1 := by
  obtain ⟨d, hd⟩ := exists_near (𝓝[>] (0 : ℝ))
  exact ⟨d, hd.mem_of_within, by vgrow [small hd.of_within]⟩

/-- Back face function, nonnegative in sector. -/
private def back (y : V 4) := -face (-1) y

private theorem back_cont : Continuous back := (face_cont _).neg

/-- Directional flux. -/
private def rate (p : Config) (f : V 4 → ℝ) (y : V 4) :=
  fderiv ℝ f y (p.current y)

private def Cap (p : Config) (c : ℝ) : Prop :=
  0 < c ∧ c ≤ p.cap ∧ ∀ y ∈ sector p.w c,
    rate p (face p.w) y < 0 ∧
    (back y = 0 → rate p back y < 0) ∧
    (zone 1 ∈ 𝓝 y → divV p.current y ≤ -p.weight y)

private theorem tip_back (hf : Flux p) {y : Hy (V 4)} (t : Tip p y)
    (hb : Ev (back y = 0)) : Ev (rate p back y < 0) := by
  simp only [back, neg_eq_zero] at hb
  filter_upwards [t.cone_pos_of_flux hb (hf y t hb)] with i hi
  unfold rate back
  rw [fderiv_fun_neg]
  exact neg_neg_of_pos hi

private theorem get_cap (hf : Flux p) : ∃ c, Cap p c := by
  obtain ⟨d, hd, hs⟩ := tiny
  have h : Ev (Cap p d) := by
    have hl : Ev (d ≤ p.cap) := by ugrow [hs, p.inp.pos]
    refine hd.and (hl.and (ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_))
    have t : Tip p y := by
      constructor
      · filter_upwards [hy, hl] with i hy hl using sector_mono le_rfl hl hy
      · have he : Ev (0 < gap y ∧ gap y ≤ d) := hy.mono fun h =>
          ⟨gap_pos p.wall h.1, h.2⟩
        ugrow [he, hs]
    exact t.wall_neg.and ((ev_imp.mpr (tip_back hf t)).and (ev_imp.mpr t.div_le))
  obtain ⟨i, hi⟩ := h.exists
  exact ⟨@d i, hi⟩

variable {c : ℝ} {y : V 4}

private theorem Cap.orig (hc : Cap p c) (hy : y ∈ sector p.w c) :
    y ∈ sector p.w p.cap := sector_mono le_rfl hc.2.1 hy

private theorem wall_le_gap : face p.w y ≤ gap y :=
  sub_le_sub (mul_le_mul_of_nonneg_right p.wall.le (rad_nonneg _)) le_rfl

private theorem mem_zone (hw : 0 < face p.w y) (hb : 0 ≤ back y) : y ∈ zone p.w :=
  mem_zone_of_gap_pos (hw.trans_le wall_le_gap)
    (by simpa only [back, face, neg_one_mul, neg_sub, sub_nonneg] using hb)
    (sub_pos.mp hw).le

private def inner (p : Config) (c : ℝ) : Set (V 4) :=
  {y | 0 < face p.w y ∧ 0 < back y ∧ gap y ≤ c / 2}

private theorem zone_nhds (hw : 0 < face p.w y) (hb : 0 < back y) :
    zone 1 ∈ 𝓝 y := by
  filter_upwards [(face_cont p.w).continuousAt.eventually (lt_mem_nhds hw),
    back_cont.continuousAt.eventually (lt_mem_nhds hb)] with z hz hb
  exact zone_mono p.w1.le (mem_zone hz hb.le)

private theorem rate_cont {f : V 4 → ℝ} (hf : ContDiffAt ℝ ∞ f y)
    (hy : y ∈ sector p.w p.cap) : ContinuousAt (rate p f) y :=
  (hf.continuousAt_fderiv (by decide)).clm_apply (p.current_cd hy).continuousAt

private theorem Cap.collar (hc : Cap p c) {d : ℝ} (hd : 0 < d) :
    ∃ e, 0 < e ∧ ∀ y ∈ sector p.w c,
      d ≤ gap y → back y < e → rate p back y < 0 := by
  let K := zone p.w ∩ gap ⁻¹' Icc d c
  have hs {y} (hy : y ∈ K) : y ∈ sector p.w c := ⟨hy.1, hy.2.2⟩
  have hr : ContinuousOn (rate p back) K := by
    intro y hy
    have hy' := hc.orig (hs hy)
    exact (rate_cont ((face_cd (p.sp_ne hy') _).neg) hy').continuousWithinAt
  have hp (y) (hy : y ∈ K) : 0 < max (back y) (- rate p back y) := by
    have hb : 0 ≤ back y := by
      simpa only [back, face, neg_one_mul, neg_sub, sub_nonneg] using hy.1.2.1
    rcases hb.eq_or_lt with hb | hb
    · exact lt_max_of_lt_right (neg_pos.mpr ((hc.2.2 y (hs hy)).2.1 hb.symm))
    · exact lt_max_of_lt_left hb
  obtain ⟨e, he, hel⟩ := (isCompact_zone_inter p.wall hd c).exists_forall_le'
    (back_cont.continuousOn.sup hr.neg) hp
  exact ⟨e, he, fun y hy hd hb => neg_pos.mp (he.trans_le
    ((le_max_iff.mp (hel y ⟨hy.1, hd, hy.2⟩)).resolve_left hb.not_ge))⟩

/-! ## Cutoffs -/

private def rise (d t : ℝ) : ℝ :=
  Real.smoothTransition ((2*t - d) / d)

private theorem rise_mem (d t : ℝ) : rise d t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem rise_cd (d : ℝ) : ContDiff ℝ ∞ (rise d) := by
  unfold rise
  apply Real.smoothTransition.contDiff.comp
  fun_prop

private theorem rise_one {d t : ℝ} (hd : 0 < d) (ht : d ≤ t) : rise d t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith only [ht]))

private theorem rise_zero {d t : ℝ} (hd : 0 < d) (ht : t ≤ d / 2) : rise d t = 0 :=
  Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ hd).mpr (by linarith only [ht]))

private theorem rate_zero {f : V 4 → ℝ} (hm : ∀ z, f z ≤ 1) (hy : f y = 1) :
    rate p f y = 0 := by
  have h : IsLocalMax f y := Eventually.of_forall fun z => (hm z).trans_eq hy.symm
  rw [rate, h.fderiv_eq_zero]
  rfl

private theorem rate_rise {f : V 4 → ℝ} {d : ℝ}
    (hf : ContDiffAt ℝ ∞ f y) (hd : 0 < d) (hn : f y < d → rate p f y < 0) :
    rate p (rise d ∘ f) y ≤ 0 := by
  by_cases hy : d ≤ f y
  · exact (rate_zero (f := rise d ∘ f) (fun z => (rise_mem ..).2) (rise_one hd hy)).le
  have hm : Monotone (rise d) := fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right
      (mul_le_mul_of_nonneg_left h (by norm_num)) _) hd.le)
  rw [rate, (((rise_cd d).differentiable (by decide) _).hasDerivAt.comp_hasFDerivAt y
    (hf.differentiableAt (by decide)).hasFDerivAt).fderiv]
  exact mul_nonpos_of_nonneg_of_nonpos hm.deriv_nonneg (hn (lt_of_not_ge hy)).le

private theorem rate_mul {f g : V 4 → ℝ} {M : ℝ}
    (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y)
    (fp : 0 ≤ f y) (gp : g y ∈ Icc 0 1)
    (hp : 0 ≤ M) (rf : rate p f y ≤ M) (rg : rate p g y ≤ 0) :
    rate p (fun z => f z * g z) y ≤ M := by
  rw [rate, fderiv_fun_mul (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))]
  have h : g y * rate p f y ≤ M :=
    (mul_le_mul_of_nonneg_left rf gp.1).trans (mul_le_of_le_one_left hp gp.2)
  exact add_le_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos fp rg) h

private def fade (c : ℝ) (y : V 4) := 1 - rise c (gap y)

private theorem fade_cd (hs : sp y ≠ 0) : ContDiffAt ℝ ∞ (fade c) y :=
  contDiffAt_const.sub ((rise_cd _).contDiffAt.comp y (contDiffAt_gap hs))

private theorem fade_nn : 0 ≤ fade c y := sub_nonneg.mpr (rise_mem ..).2

private theorem fade_one (hc : 0 < c) (hy : gap y ≤ c / 2) : fade c y = 1 := by
  rw [fade, rise_zero hc hy, sub_zero]

private def cost (p : Config) (c : ℝ) : V 4 → ℝ :=
  (zone p.w ∩ gap ⁻¹' Icc (c/2) c).indicator fun z => |rate p (fade c) z|

private theorem cost_nn : 0 ≤ cost p c y :=
  indicator_nonneg (fun _ _ => abs_nonneg _) _

private theorem Cap.integrable (hc : Cap p c) : Integrable (cost p c) := by
  have hk := isCompact_zone_inter p.wall (half_pos hc.1) c
  apply IntegrableOn.integrable_indicator _ hk.measurableSet
  apply ContinuousOn.integrableOn_compact hk
  intro y hy
  have h := hc.orig (y := y) ⟨hy.1, hy.2.2⟩
  exact (rate_cont (fade_cd (p.sp_ne h)) h).abs.continuousWithinAt

private theorem Cap.rate_fade (hc : Cap p c) (hy : y ∈ sector p.w c) :
    rate p (fade c) y ≤ cost p c y := by
  rcases le_total (c/2) (gap y) with he | he
  · rw [cost, indicator_of_mem (show y ∈ zone p.w ∩ gap ⁻¹' Icc (c/2) c from
      ⟨hy.1, he, hy.2⟩)]
    exact le_abs_self _
  · have hm (z) : fade c z ≤ 1 := sub_le_self _ (rise_mem ..).1
    rw [rate_zero hm (fade_one hc.1 he)]
    exact cost_nn

/-- Taper on all three faces. Choose wall depth d first, to avoid the
singular tip: the surviving strip already has gap ≥ d/2. Then we can
choose back thickness by compactness. `rate` of each of these two tapers
is nonpositive; radial `fade` is uncontrolled but fixed. -/
private theorem Cap.cut (hc : Cap p c) {K : Set (V 4)} (hk : IsCompact K)
    (hs : K ⊆ inner p c) :
    ∃ φ : V 4 → ℝ, (∀ y ∈ K, φ y = 1) ∧ HasCompactSupport φ ∧
      ∀ y ∈ tsupport φ, 0 ≤ φ y ∧ y ∈ sector p.w c ∧ zone 1 ∈ 𝓝 y ∧
        ContDiffAt ℝ ∞ φ y ∧ rate p φ y ≤ cost p c y := by
  obtain ⟨d, hd, hkw⟩ := hk.exists_forall_le' (face_cont p.w).continuousOn fun _ hy =>
    (hs hy).1
  obtain ⟨e₀, he₀, hkb⟩ := hk.exists_forall_le' back_cont.continuousOn fun _ hy =>
    (hs hy).2.1
  obtain ⟨e₁, he₁, hcol⟩ := hc.collar (half_pos hd)
  let e := min e₀ e₁
  have he : 0 < e := lt_min he₀ he₁
  let f := rise d ∘ face p.w
  let g := rise e ∘ back
  let φ := fun z => fade c z * f z * g z
  have hsupp : tsupport φ ⊆ {z | d/2 ≤ face p.w z} ∩ {z | e/2 ≤ back z} ∩ {z | gap z ≤ c} := by
    apply closure_minimal _ (((isClosed_le continuous_const (face_cont _)).inter
      (isClosed_le continuous_const back_cont)).inter (isClosed_le continuous_gap continuous_const))
    intro z hz
    have hne : fade c z * rise d (face p.w z) * rise e (back z) ≠ 0 := hz
    simp only [ne_eq, mul_eq_zero, not_or] at hne
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact le_of_not_gt fun h => hne.1.2 (rise_zero hd h.le)
    · exact le_of_not_gt fun h => hne.2 (rise_zero he h.le)
    · exact le_of_not_gt fun h => hne.1.1 (sub_eq_zero.mpr (rise_one hc.1 h.le).symm)
  have hgood (y) (hy : y ∈ tsupport φ) :
      y ∈ sector p.w c ∧ zone 1 ∈ 𝓝 y ∧ d / 2 ≤ gap y :=
    let h := hsupp hy
    let hw := (half_pos hd).trans_le h.1.1
    let hb := (half_pos he).trans_le h.1.2
    ⟨⟨mem_zone hw hb.le, h.2⟩, zone_nhds hw hb, le_trans h.1.1 wall_le_gap⟩
  refine ⟨φ, fun y hy => ?_, ?_, fun y hy => ?_⟩
  · simp only [φ, f, g, Function.comp_apply, fade_one hc.1 (hs hy).2.2,
      rise_one hd (hkw y hy), rise_one he ((min_le_left ..).trans (hkb y hy)), one_mul]
  · apply (isCompact_zone_inter p.wall (half_pos hd) c).of_isClosed_subset (isClosed_tsupport φ)
    intro y hy
    obtain ⟨h, -, h'⟩ := hgood y hy
    exact ⟨h.1, h', h.2⟩
  · obtain ⟨hz, hi, hlo⟩ := hgood y hy
    have hn := p.sp_ne (hc.orig hz)
    have df := face_cd hn p.w
    have dg : ContDiffAt ℝ ∞ back y := (face_cd hn _).neg
    have hf : ContDiffAt ℝ ∞ f y := (rise_cd _).contDiffAt.comp y df
    have hg : ContDiffAt ℝ ∞ g y := (rise_cd _).contDiffAt.comp y dg
    have hmul : ContDiffAt ℝ ∞ (fun z => fade c z * f z) y := (fade_cd hn).mul hf
    have hmn : 0 ≤ fade c y * f y := mul_nonneg fade_nn (rise_mem ..).1
    refine ⟨mul_nonneg hmn (rise_mem ..).1, hz, hi, hmul.mul hg,
      rate_mul hmul hg hmn (rise_mem ..) cost_nn
        (rate_mul (fade_cd hn) hf fade_nn (rise_mem ..) cost_nn (hc.rate_fade hz)
          (rate_rise df hd fun _ => (hc.2.2 y hz).1))
        (rate_rise dg he fun hb => hcol y hz hlo (hb.trans_le (min_le_right ..)))⟩

/-! ## Integration -/

private theorem int_pd {f : V 4 → ℝ} (hs : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) (i) :
    Integrable (pd i f) ∧ (∫ y, pd i f y) = 0 := by
  have hi : Integrable (pd i f) :=
    ((hf.continuous_fderiv (by decide)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (Pi.single i 1))
  have hj : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  refine ⟨hi, ?_⟩
  simpa [pd] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => 1) (g := f) (v := Pi.single i 1)
    (by simp) (by simp only [one_mul]; exact hi)
    (by simpa only [one_mul] using hj)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hf.differentiable (by decide) _)

private theorem int_div {X : V 4 → V 4} (hs : HasCompactSupport X)
    (hx : ContDiff ℝ ∞ X) :
    Integrable (divV X) ∧ (∫ y, divV X y) = 0 := by
  unfold divV
  simp only [← pd_apply (hx.differentiable (by decide) _)]
  have hi := fun i => int_pd (f := fun y => X y i) (hs.comp_left (g := fun v : V 4 => v i) rfl)
    (contDiff_pi.mp hx i) i
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  exact Finset.sum_eq_zero fun i _ => (hi i).2

private theorem Cap.integrate (hc : Cap p c) {K : Set (V 4)} (hk : IsCompact K)
    (hs : K ⊆ inner p c) {m : ℝ} (hm : ∀ y ∈ K, m ≤ p.weight y) :
    volume.real K * m ≤ ∫ y, cost p c y := by
  obtain ⟨φ, hone, hcs, hg⟩ := hc.cut hk hs
  let Y : V 4 → V 4 := φ • p.current
  have step (y) : ContDiffAt ℝ ∞ Y y ∧
      K.indicator (fun _ => m) y + divV Y y ≤ cost p c y := by
    by_cases hy : y ∈ tsupport φ
    · obtain ⟨hp, hs', hi, hφ, hr⟩ := hg y hy
      have hx := p.current_cd (hc.orig hs')
      refine ⟨hφ.smul hx, ?_⟩
      have hl : K.indicator (fun _ => m) y ≤ φ y * p.weight y := by
        by_cases h : y ∈ K
        · rw [indicator_of_mem h, hone y h, one_mul]
          exact hm y h
        · rw [indicator_of_notMem h]
          exact mul_nonneg hp (p.weight_nn (hc.orig hs'))
      change _ + divV (fun z => φ z • p.current z) y ≤ _
      rw [divV_smul (hφ.differentiableAt (by decide)) (hx.differentiableAt (by decide)),
        ← add_assoc]
      apply add_le_of_nonpos_of_le _ hr
      exact (add_le_add hl
        (mul_le_mul_of_nonneg_left ((hc.2.2 y hs').2.2 hi) hp)).trans_eq (by simp)
    · have he := notMem_tsupport_iff_eventuallyEq.mp hy
      have hz : Y =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [he] with z hz
        change φ z • p.current z = 0
        rw [hz]; exact zero_smul _ _
      have h : y ∉ K := fun hy => zero_ne_one (he.eq_of_nhds.symm.trans (hone y hy))
      have hd : divV Y y = 0 := by simp [divV, pd, hz.fderiv_eq]
      rw [indicator_of_notMem h, hd, add_zero]
      exact ⟨contDiffAt_const.congr_of_eventuallyEq hz, cost_nn⟩
  obtain ⟨hi, hz⟩ := int_div (X := Y) hcs.smul_right
    (contDiff_iff_contDiffAt.mpr fun y => (step y).1)
  have hm' : Integrable (K.indicator (fun _ => m)) :=
    (continuousOn_const.integrableOn_compact hk).integrable_indicator hk.measurableSet
  have ha := integral_mono (hm'.add hi) hc.integrable (fun y => (step y).2)
  rw [integral_add' hm' hi, integral_indicator hk.measurableSet, setIntegral_const,
    hz, add_zero, smul_eq_mul] at ha
  exact ha

private theorem Cap.mem (hc : Cap p c) (hy : y ∈ inner p c) :
    y ∈ sector p.w p.cap :=
  hc.orig ⟨mem_zone hy.1 hy.2.1.le, hy.2.2.trans (half_le_self hc.1.le)⟩

private theorem Cap.ball_point (hc : Cap p c) :
    ∃ C : ℝ, ∀ (b : V 4) (r : ℝ), 0 < r → closedBall b r ⊆ inner p c →
      ∃ y ∈ closedBall b r, r ^ 4 * p.weight y ≤ C := by
  let V₀ : ℝ := volume.real (ball (0 : V 4) 1)
  have hv : 0 < V₀ :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨(∫ y, cost p c y) / V₀, fun b r hr hs => ?_⟩
  have hk := isCompact_closedBall b r
  obtain ⟨y, hy, hm⟩ := hk.exists_isMinOn (nonempty_closedBall.mpr hr.le)
    (fun _ hz => (p.weight_cont (hc.mem (hs hz))).continuousWithinAt)
  have h := hc.integrate hk hs (m := p.weight y) (fun _ hz => hm hz)
  rw [Measure.addHaar_real_closedBall _ _ hr.le,
    show Module.finrank ℝ (V 4) = 4 by simp [V], mul_right_comm] at h
  exact ⟨y, hy, (le_div_iff₀ hv).mpr h⟩

/-! ## Interpolation from dense points -/

section

variable {x y : Hy (V 4)} {z : V 4} {A δ : Hy ℝ} {f : Hy (V 4 → T4 4)}

private theorem close_of (hx : Near (𝓝 z) x) (hy : ‖y-x‖ ≺ 1) :
    Near (𝓝 z) y := by
  apply close
  have he : Ev (y - z = y - x + (x - z)) := by filter_upwards with i; abel
  vgrow [small hx, hy, he]

private theorem close_ball (hx : Near (𝓝 z) x) (hd : δ ≺ 1)
    (hy : Ev (y ∈ closedBall x δ)) : Near (𝓝 z) y := by
  simp only [mem_closedBall, dist_eq_norm] at hy
  exact close_of hx (by ugrow [hy, hd])

private theorem change_b
    (ha : ∀ u : Hy (V 4), Near (𝓝 z) u → AllJetAt .base A f u)
    (hx : Near (𝓝 z) x) (hd : δ ≺ 1) (hy : Ev (y ∈ closedBall x δ)) :
    ‖f y - f x‖ ≲ A * δ := by
  obtain ⟨C, hc, -, he⟩ := jetAt_uniform .base (fun u => u ∈ closedBall x δ) (fun _ => 1)
    (fun _ => A) (fun _ => f) id (fun _ hu => ha _ (close_ball hx hd hu) 1)
  have hb : Ev (‖f y - f x‖ ≤ (C * |A|) * ‖y - x‖) := by
    filter_upwards [he, hy] with i he hy
    exact (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => (he u hu).1.differentiableAt (by decide))
      (fun u hu => (fderiv_le_jnorm le_rfl).trans (he u hu).2)
      (mem_closedBall_self (dist_nonneg.trans hy)) hy
  simp only [mem_closedBall, dist_eq_norm] at hy
  ugrow [hb, hy, hc]

private theorem gain_step (ha : ∀ u : Hy (V 4), Near (𝓝 z) u → AllJetAt .base A f u)
    (hd : δ ≺ 1) (hp : Ev (0 ≤ δ))
    (he : ∀ u : Hy (V 4), Near (𝓝 z) u →
      ∃ v : Hy (V 4), Ev (v ∈ closedBall u δ) ∧ ‖f v‖ ≲ A * δ)
    (hx : Near (𝓝 z) x) :
    AllJetAt .base (A * δ ^ (0.5 : ℝ)) f x := by
  refine InterpCone.halo.all_gain (fun u hu => ?_)
    (fun _ hu => ha _ (close_of hx (by ugrow [hu]))) hp (by norm_num) (by norm_num)
  have hn : Near (𝓝 z) u := close_of hx (by ugrow [hu])
  obtain ⟨v, hv, hb⟩ := he u hn
  vgrow! [hb, change_b ha hn hd hv]

/-- Bootstrap jet gains to an exponent just below the dense value
estimate. The current jet estimate and density first give uniform value
gain by one step; interpolation gives half a step of all-order gain. -/
private theorem gain_dense {d : Hy ℝ} (hd : d ≺ 1) (hp : Ev (0 < d))
    (ha : ∀ u : Hy (V 4), Near (𝓝 z) u → AllJetAt .base 1 f u)
    (he : ∀ u : Hy (V 4), Near (𝓝 z) u →
      ∃ v : Hy (V 4), Ev (v ∈ closedBall u (d ^ (0.001 : ℝ))) ∧
        ‖f v‖ ≲ d ^ (1.608 : ℝ))
    (hx : Near (𝓝 z) x) :
    AllJetAt .base (d ^ (1.605 : ℝ)) f x := by
  have iter (n : ℕ) (hn : n ≤ 3210) (u : Hy (V 4)) (hu : Near (𝓝 z) u) :
      AllJetAt .base (d ^ ((n : ℝ) * 0.0005)) f u := by
    induction n generalizing u with
    | zero => simpa only [Nat.cast_zero, zero_mul, Real.rpow_zero] using ha u hu
    | succ n ih =>
      simp only [Nat.cast_succ]
      refine (gain_step (δ := d ^ (0.001 : ℝ)) (ih (Nat.le_of_succ_le hn))
        (by ugrow [hd, hp]) (by ugrow [hp]) ?_ hu).mono (by ugrow [hp])
      intro u hu
      obtain ⟨v, hv, hb⟩ := he u hu
      refine ⟨v, hv, hb.trans (Bound.of_le (by ugrow [hp]) ?_)⟩
      have hnr : (n : ℝ) ≤ 3210 := by exact_mod_cast Nat.le_of_succ_le hn
      filter_upwards [hp, show Ev (d ≤ 1) by ugrow [hd]] with i hp hi
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_ge hp hi (by linarith only [hnr])
  convert iter 3210 le_rfl x hx using 2
  rw [show ((3210 : ℕ) : ℝ) * 0.0005 = 1.605 by norm_num]

end

/-! ## Apply around any target interior point -/

private def diff (p : Config) (d : ℝ) (z : V 4) : T4 4 :=
  d ^ 4 • p.D (d • z) - d • p.L z

private structure Zoom (p : Config) (d : Hy ℝ) (z : V 4) : Prop where
  pos : Ev (0 < d)
  tiny : d ≺ 1
  target : |z 0| < p.w * rad (sp z)

namespace Zoom

variable {d : Hy ℝ} {z : V 4} {x : Hy (V 4)}

private theorem strict (h : Zoom p d z) : 0 < face p.w z ∧ 0 < back z := by
  refine ⟨sub_pos.mpr ((le_abs_self _).trans_lt h.target), ?_⟩
  have hl := mul_le_of_le_one_left (rad_nonneg (sp z)) p.w1.le
  unfold back face
  linarith only [(abs_lt.mp h.target).1, hl]

private theorem mem (h : Zoom p d z) : z ∈ zone p.w :=
  mem_zone h.strict.1 h.strict.2.le

private theorem rough (h : Zoom p d z) (hx : Near (𝓝 z) x) :
    AllJetAt .base 1 (diff p d) x := by
  refine (p.inp.tame d z x h.pos h.tiny h.target hx).sub ?_
  have ha := AllJetAt.of_near (b := .base) (p.mx h.mem).cd hx
  simpa only [mul_one] using ha.const_smul (c := d) (B := 1) (by ugrow [h.tiny])

private theorem ev_strict (h : Zoom p d z) (hx : Near (𝓝 z) x) :
    Ev (0 < face p.w x ∧ 0 < back x) :=
  (hx.mem ((face_cont _).continuousAt (lt_mem_nhds h.strict.1))).and
    (hx.mem (back_cont.continuousAt (lt_mem_nhds h.strict.2)))

private theorem gap_comp (h : Zoom p d z) (hx : Near (𝓝 z) x) :
    gap (d • x) ≐ d := by
  have hn := small (hx.map_nhds continuous_gap.continuousAt)
  have he : Ev (gap (d • x) = d * gap x) := h.pos.mono fun hp => gap_smul hp.le _
  vgrow! [gap_pos p.wall h.mem, he, hn]

private theorem inside (h : Zoom p d z) (hx : Near (𝓝 z) x) (hc : 0 < c) :
    Ev (d • x ∈ inner p c) := by
  have hg : Ev (gap (d • x) ≤ c/2) := by ugrow [hc, h.gap_comp hx, h.tiny]
  filter_upwards [h.ev_strict hx, hg, h.pos] with i hi hg hp
  have hf (a) : face a (d • x) = d * face a x := by
    rw [face, face, sp_smul, rad_smul, abs_of_pos hp, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, hg⟩
  · rw [hf]; exact mul_pos hp hi.1
  · rw [back, hf, ← mul_neg]; exact mul_pos hp hi.2

private theorem scaled_ball (hc : Cap p c) :
    ∃ C : ℝ, ∀ (d r : ℝ) (x : V 4), 0 < d → 0 < r →
      (∀ v ∈ closedBall x r, d • v ∈ inner p c) →
      ∃ v ∈ closedBall x r, (d * r)^4 * p.weight (d • v) ≤ C := by
  obtain ⟨C, hh⟩ := hc.ball_point
  refine ⟨C, fun d r x hd hr hs => ?_⟩
  have e (y : V 4) := smul_inv_smul₀ hd.ne' y
  have mem' (y) (hy : y ∈ closedBall (d • x) (d * r)) : d⁻¹ • y ∈ closedBall x r := by
    rw [mem_closedBall, ← e y, dist_smul₀, Real.norm_eq_abs, abs_of_pos hd] at hy
    exact (mul_le_mul_iff_right₀ hd).mp hy
  have hs' : closedBall (d • x) (d * r) ⊆ inner p c := fun y hy => by
    rw [← e y]; exact hs _ (mem' y hy)
  obtain ⟨y, hy, hb⟩ := hh _ _ (mul_pos hd hr) hs'
  exact ⟨_, mem' y hy, by rw [e]; exact hb⟩

private theorem diff_eq (h : Zoom p d z) (hx : Near (𝓝 z) x) :
    Ev (diff p d x = d^4 • p.A (d • x)) := by
  filter_upwards [h.ev_strict hx, h.pos] with i hi hp
  have he := p.model.homog _ (zone_mono p.w1.le (mem_zone hi.1 hi.2.le)) _ hp
  rw [diff, Config.A, smul_sub, ← he, smul_smul, ← pow_succ']

private theorem dense (hc : Cap p c) (h : Zoom p d z) (hx : Near (𝓝 z) x) :
    ∃ v : Hy (V 4), Ev (v ∈ closedBall x (d ^ (0.001 : ℝ))) ∧
      ‖diff p d v‖ ≲ d ^ (1.608 : ℝ) := by
  obtain ⟨C, hC⟩ := scaled_ball hc
  have hd : d ^ (0.001 : ℝ) ≺ 1 := by ugrow [h.tiny, h.pos]
  have hs : Ev (∀ v ∈ closedBall x (d ^ (0.001 : ℝ)), d • v ∈ inner p c) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hv => h.inside (close_ball hx hd hv) hc.1
  have he : Ev (∃ v ∈ closedBall x (d ^ (0.001 : ℝ)),
      (d * d ^ (0.001 : ℝ))^4 * p.weight (d • v) ≤ C) := by
    filter_upwards [hs, h.pos] with i hs hp using hC _ _ _ hp (by positivity) hs
  obtain ⟨v, hv⟩ := ev_exists.mp he
  refine ⟨v, hv.left, ?_⟩
  have hn := close_ball hx hd hv.left
  have hg : Ev (0 < gap (d • v)) :=
    (h.inside hn hc.1).mono fun hy => p.pos (hc.mem hy)
  have hb := hv.right
  unfold Config.weight at hb
  vgrow [h.gap_comp hn, hg, h.pos, hb, h.diff_eq hn]

end Zoom

theorem gain (p : Config) (hf : Flux p) : Gain p.w p.D p.L := by
  obtain ⟨c, hc⟩ := get_cap hf
  intro d z x hp hd hz hx
  have h : Zoom p d z := ⟨hp, hd, hz⟩
  exact gain_dense hd hp (fun _ => h.rough) (fun _ => h.dense hc) hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.EM
