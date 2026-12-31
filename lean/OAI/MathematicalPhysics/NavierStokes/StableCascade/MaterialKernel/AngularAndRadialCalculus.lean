module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.KernelCalculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Geometry
import Mathlib.Analysis.Calculus.Deriv.CompMul
import OAI.Algebra.BigOperators.SumPair
import OAI.Combinatorics.Fin.SmallCardinal

/-!
# Angular and radial calculus for conormal recovery

* `Blur`: smallness modulo angular polynomials.
* `blur_pulse`: commutation of angular smallness with radial coefficient
  extraction, using samples off the diagonal.
* `Separates.bounds`: reading off endpoint coefficients from angular
  smallness at one conormal order.
-/

open OAI.Algebra.BigOperators OAI.Analysis.AsymptoticField.AnalyticDisc
open OAI.Analysis.NormEstimates OAI.Combinatorics.Fin

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.MaterialKernel

open Filter Analysis.AsymptoticField Set
open Real (exp)
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastNormed FastCol FastMatrix Fast

variable [Scale]
variable {A : Aperture} {n : ℕ}

/-!
## Angular errors modulo polynomials

We will test rays based at slightly more general angles than
`![-b,1,q]`. Thus we can vary even one coordinate of an angular
error on the cone and differentiate it. Using the moment formulation
of polynomial approximation is convenient throughout.
-/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E] {ε : ℝ}

namespace Moment
variable (τ : Moment n) {f g : 𝓡 → E}

lemma congr_apply (h : ∀ q, ‖q‖ ≤ 1 → f q = g q) : τ.apply f = τ.apply g :=
  Finset.sum_congr rfl fun i _ => congrArg _ (h _ (τ.small i))

lemma apply_sub (f g : 𝓡 → E) :
    τ.apply (fun q => f q - g q) = τ.apply f - τ.apply g := by
  simp only [apply, smul_sub, Finset.sum_sub_distrib]

lemma apply_smul (a : 𝓡) (f : 𝓡 → E) :
    τ.apply (fun q => a • f q) = a • τ.apply f := by
  simp only [apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma apply_poly (hf : PolyFn n f) : τ.apply f = 0 := by
  obtain ⟨c, rfl⟩ := hf
  simp only [apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k hk => by
    rw [← Finset.sum_smul, τ.annihilates _ (Finset.mem_range.mp hk), zero_smul]

variable [IsUltrametricDist E]

lemma norm_apply_le (h : ∀ q, ‖q‖ ≤ 1 → ‖f q‖ ≤ ε) : ‖τ.apply f‖ ≤ ε := by
  have he := (norm_nonneg _).trans (h 0 (by simp))
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he fun i _ => ?_
  exact um_smul_left (τ.bound i) (h _ (τ.small i))

lemma norm_apply_approx (hf : TateApprox n ε f) : ‖τ.apply f‖ ≤ ε := by
  obtain ⟨p, hp, he⟩ := hf
  have := τ.norm_apply_le (f := fun q => f q - p q) he
  rwa [apply_sub, τ.apply_poly hp, sub_zero] at this

lemma disc {f : 𝓡 → 𝓡 → E}
    (hf : ∀ q, ‖q‖ ≤ 1 → BDisc (fun t => f t q) ε) :
    BDisc (fun t => τ.apply (f t)) ε := by
  have he := (hf 0 (by simp)).nonneg
  refine .sum he fun i _ =>
    ((hf _ (τ.small i)).const_smul _).weaken (mul_le_of_le_one_left he (τ.bound i))

end Moment

open Tate

/-- Interpolation residual moment. -/
def interpolationMoment {u : Fin n → 𝓡} (hu : UnitNodes u)
    {x : 𝓡} (hx : ‖x‖ ≤ 1) : Moment n where
  size := n + 1
  pt := Fin.cons x u
  wt := Fin.cons 1 (fun i => -cardinal u i x)
  small := Fin.cases (by simpa) (fun i => by simpa using hu.norm_le i)
  bound := Fin.cases (by simp) (fun i => by simpa using hu.norm_cardinal_le i hx)
  annihilates k hk := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, Finset.sum_neg_distrib]
    rw [cardinal_moment hu.injective x ⟨k, hk⟩, add_neg_cancel]

lemma interpolationMoment_apply {u : Fin n → 𝓡} (hu : UnitNodes u)
    {x : 𝓡} (hx : ‖x‖ ≤ 1) (f : 𝓡 → E) :
    (interpolationMoment hu hx).apply f = f x - ∑ i, cardinal u i x • f (u i) := by
  change (∑ i : Fin (n + 1), Fin.cons (α := fun _ => 𝓡) 1 (fun j => -cardinal u j x) i •
    f (Fin.cons (α := fun _ => 𝓡) x u i)) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- Converse to `Moment.norm_apply_approx`. Uniform smallness against
all moments annihilating degree `< n` implies approximation on the disc
by a polynomial of degree `< n`. Indeed interpolation residuals are among
the moments tested. -/
lemma moment_approx {f : 𝓡 → E} (h : ∀ τ : Moment n, ‖τ.apply f‖ ≤ ε) :
    TateApprox n ε f := by
  obtain ⟨u, hu⟩ := InfResidue.fin 𝓡 n
  refine ⟨_, poly_interp u (fun i => f (u i)), fun x hx => ?_⟩
  exact interpolationMoment_apply hu hx f ▸ h (interpolationMoment hu hx)

namespace Aperture

/-- A thickening of the testing angles. The third-coordinate unit ball
is used for moments, but the extra room allows taking derivatives in other
directions while still controlling those moments. -/
def cone (A : Aperture) : Set AsymptoticVector3 :=
  {X | ‖X‖ ≤ exp A.ω ∧ ‖X 1 - 1‖ < 1}

variable (A) {X v : AsymptoticVector3} {q : 𝓡}

lemma cone_angles : A.cone ⊆ A.angles :=
  fun _ hx => ⟨hx.1, by trop [hx.2]⟩

lemma cone_shift (hx : X ∈ A.cone) (hq : ‖q‖ ≤ 1) : X + q • asymptoticUnitVec 2 ∈ A.cone :=
  ⟨by trop [hx.1, hq, norm_asymptoticUnitVec (2 : Fin 3), A.budget], by simpa [asymptoticUnitVec]
    using hx.2⟩

lemma cone_add (hx : X ∈ A.cone) (hv : ‖v‖ < 1) : X + v ∈ A.cone := by
  constructor
  · trop [hx.1, hv, A.budget]
  · rw [Pi.add_apply, add_sub_right_comm]
    trop [hx.2, (norm_le_pi_norm v 1).trans_lt hv]

end Aperture

lemma slit_norm {b q : 𝓡} {r : ℝ} (hr : 1 ≤ r) (hb : ‖b‖ ≤ r) (hq : ‖q‖ ≤ r) :
    ‖(![-b, 1, q] : AsymptoticVector3)‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg (zero_le_one.trans hr)).mpr
    (cases_fin_three ((norm_neg _).trans_le hb) (norm_one.trans_le hr) hq)

lemma slit_base {b : 𝓡} (hb : ‖b‖ ≤ exp A.ω) : ![-b, 1, 0] ∈ A.cone :=
  ⟨slit_norm (by trop [A.budget]) hb (by trop []), by simp⟩

lemma slit_shift (b q : 𝓡) : ![-b, 1, 0] + q • asymptoticUnitVec 2 = ![-b, 1, q] := by
  apply ext3 <;> simp [asymptoticUnitVec]

/-- Small modulo angular polynomials of degree less than n. -/
def Blur (A : Aperture) (n : ℕ) (f : AsymptoticVector3 → E) (ε : ℝ) : Prop :=
  ∀ X ∈ A.cone, ∀ τ : Moment n, ‖τ.apply (fun q => f (X + q • asymptoticUnitVec 2))‖ ≤ ε

namespace Blur
variable {f g : AsymptoticVector3 → E}

lemma congr (hf : Blur A n f ε) (h : ∀ X ∈ A.cone, g X = f X) :
    Blur A n g ε := by
  intro X hx τ
  have he : τ.apply (fun q => g (X + q • asymptoticUnitVec 2)) =
    τ.apply (fun q => f (X + q • asymptoticUnitVec 2)) :=
    τ.congr_apply fun _ hq => h _ (A.cone_shift hx hq)
  rw [he]
  exact hf X hx τ

lemma slit (hf : Blur A n f ε) {b : 𝓡} (hb : ‖b‖ ≤ exp A.ω) (τ : Moment n) :
    ‖τ.apply (fun q => f ![-b, 1, q])‖ ≤ ε := by
  simpa only [slit_shift] using hf _ (slit_base hb) τ

lemma approx (hf : Blur A n f ε) {b : 𝓡} (hb : ‖b‖ ≤ exp A.ω) :
    TateApprox n ε (fun q => f ![-b, 1, q]) :=
  moment_approx (hf.slit hb)

lemma test (hf : Blur A n f ε) (τ : Test n) : ‖τ.apply f‖ ≤ ε :=
  hf.slit (τ.small.trans (by trop [A.budget])) τ.moment

lemma mono {δ} (hf : Blur A n f ε) (hd : ε ≤ δ) : Blur A n f δ :=
  fun _ hx τ => (hf _ hx τ).trans hd

lemma const_smul (hf : Blur A n f ε) (a : 𝓡) :
    Blur A n (fun X => a • f X) (‖a‖ * ε) := by
  intro X hx τ
  dsimp only
  rw [Moment.apply_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf X hx τ) (norm_nonneg _)

variable [IsUltrametricDist E]

lemma sub (hf : Blur A n f ε) (hg : Blur A n g ε) :
    Blur A n (fun X => f X - g X) ε := by
  intro X hx τ
  dsimp only
  rw [Moment.apply_sub]
  exact um_sub (hf X hx τ) (hg X hx τ)

lemma of_le (h : ∀ X ∈ A.cone, ‖f X‖ ≤ ε) : Blur A n f ε :=
  fun _ hx τ => τ.norm_apply_le (fun _ hq => h _ (A.cone_shift hx hq))

lemma of_close (hf : Blur A n f ε) (h : ∀ X ∈ A.cone, ‖g X - f X‖ ≤ ε) :
    Blur A n g ε := by
  have hd : Blur A n (fun X => f X - g X) ε :=
    of_le fun X hx => (norm_sub_rev ..).trans_le (h X hx)
  simpa only [sub_sub_cancel] using hf.sub hd

variable [CompleteSpace E]

/-- Differentiating with respect to an external parameter. -/
lemma derivative {F : 𝓡 → AsymptoticVector3 → E} {B}
    (hf : ∀ t, ‖t‖ < 1 → Blur A n (F t) ε)
    (ha : ∀ X ∈ A.cone, BDisc (fun t => F t X) B)
    (hd : ∀ X ∈ A.cone, HasDerivAt (fun t => F t X) (g X) 0) :
    Blur A n g ε := by
  intro X hx τ
  let r (t) := τ.apply fun q => F t (X + q • asymptoticUnitVec 2)
  have hr : BDisc r B := τ.disc fun _ hq => ha _ (A.cone_shift hx hq)
  have hr' : BDisc r ε := ⟨hr.tate, fun ht => hf _ ht _ hx τ⟩
  have he : HasDerivAt r (τ.apply fun q => g (X + q • asymptoticUnitVec 2)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact (hd _ (A.cone_shift hx (τ.small i))).const_smul _
  rw [← he.deriv]
  exact hr'.norm_deriv_le (by simp)

lemma direction {B} (hf : Blur A n f ε) {v : AsymptoticVector3} (hv : ‖v‖ ≤ 1)
    (ha : ∀ X ∈ A.cone, BDisc (fun t : 𝓡 => f (X + t • v)) B)
    (hd : ∀ X ∈ A.cone, HasDerivAt (fun t : 𝓡 => f (X + t • v)) (g X) 0) :
    Blur A n g ε := by
  refine derivative (F := fun t X => f (X + t • v)) ?_ ha hd
  intro t ht X hx τ
  have hy := A.cone_add hx (show ‖t • v‖ < 1 by trop [ht, hv])
  simpa only [add_right_comm X (t • v)] using hf _ hy τ

end Blur
end

/-!
## A conormal coefficient extractor

The testing grid lets us control moments in a rescaled angular
component of a reading, at radial samples leaving the source on the
negative side. At each conormal order we multiply by a suitable
power of radius; the result is analytically continuable, up to
controlled errors. The first derivative at zero gives the coefficient
we want. We say this derivative is the pulse of the reading.
-/

namespace Window
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Radial samples uniform over an angular cone. -/
structure Sample (w : Window A) (x : AsymptoticVector3) (r : 𝓡) : Prop where
  pos : 0 < r
  depth : ‖r‖ = exp w.s
  band : ∀ X ∈ A.cone, x - r • X ∈ w.band (-1)

/-- Radial analyticity up to testing depth. -/
abbrev Radial (w : Window A) (f : 𝓡 → E) : Prop :=
  IsTate (fun t => f (cpowN w.s * t))

/-- The order-`(k-1)` pulse of `f` is `d`, with error tolerance `ε`. -/
def Pulse (w : Window A) (x : AsymptoticVector3) (k : ℕ) (ε : ℝ) (f : 𝓡 → E) (d : E) : Prop :=
  ∃ g : 𝓡 → E, w.Radial g ∧ HasDerivAt g d 0 ∧
    ∀ r, w.Sample x r → ‖r ^ (3 + k) • f r - g r‖ ≤ ε

variable {w : Window A} {x : AsymptoticVector3}

lemma Sample.small {r} (hr : w.Sample x r) : ‖r‖ ≤ 1 := by
  trop [hr.depth, A.budget, w.scale]

lemma sample_add (hx : x ∈ w.test) (hp : 0 < x 1)
    {c : 𝓡} (hc : 0 < c) (hn : ‖c‖ = exp w.s) :
    w.Sample x (x 1 + c) := by
  have hm := norm_mono hc.le (le_add_of_nonneg_left hp.le)
  have hr : ‖x 1 + c‖ = exp w.s := by trop [hn, hm, w.test_depth hx]
  refine ⟨add_pos hp hc, hr, ?_⟩
  intro X hX
  have hy := (A.cone_angles hX).2
  let r := x 1 + c
  let a := r * (X 1 - 1)
  have ha : ‖a‖ < exp w.s := by unfold a r; trop [hr, hX.2]
  have hpos : -c < a := (abs_lt.mp (col_abs_lt hc.le (hn.symm ▸ ha))).1
  have he : (x - r • X : AsymptoticVector3) 1 = -c - a := by
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    unfold a r
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    apply w.test_add hx
    constructor
    · trop [hr, hX.1]
    · rw [Pi.neg_apply, Pi.smul_apply]
      trop [hr, hy]
  · rw [he]; trop [hn, ha]
  · rw [he, neg_one_mul]
    exact neg_pos.mpr (sub_neg.mpr hpos)

lemma sample_nodes (hx : x ∈ w.test) (hp : 0 < x 1) :
    ∃ u : ℕ → 𝓡, UnitNodes u ∧ ∀ i, w.Sample x (cpowN w.s * u i) := by
  let b := x 1 / cpowN w.s
  have hb : ‖b‖ ≤ 1 := by unfold b; trop [w.test_depth hx]
  refine ⟨fun i => b + ((i + 1 : ℕ) : 𝓡), ⟨?_, ?_⟩, ?_⟩
  · intro i
    trop [hb, nodes_norm i]
  · intro i j hij
    rw [add_sub_add_left_eq_sub]
    exact nodes_pos.apart hij
  · intro i
    unfold b
    rw [mul_add, mul_div_cancel₀ _ (cpowN_pos _).ne']
    exact sample_add hx hp (mul_pos (cpowN_pos _) (by positivity))
      (by trop [nodes_norm i])

variable [IsUltrametricDist E]
variable {f g : 𝓡 → E} {d e : E} {k : ℕ} {ε : ℝ}

namespace Pulse

omit [IsUltrametricDist E] in
lemma of_small (h : ∀ r, w.Sample x r → ‖f r‖ ≤ ε) : w.Pulse x k ε f 0 :=
  ⟨fun _ => 0, IsTate.const _, hasDerivAt_const _ _, fun r hr => by
    rw [sub_zero]
    refine um_smul_left ?_ (h r hr)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hr.small⟩

lemma add (hf : w.Pulse x k ε f d) (hg : w.Pulse x k ε g e) :
    w.Pulse x k ε (fun r => f r + g r) (d + e) := by
  obtain ⟨p, hp, hp', he⟩ := hf
  obtain ⟨q, hq, hq', he'⟩ := hg
  refine ⟨fun r => p r + q r, IsTate.add hp hq, hp'.add hq', fun r hr => ?_⟩
  rw [smul_add, add_sub_add_comm]
  exact um_add (he r hr) (he' r hr)

lemma of_close (hf : w.Pulse x k ε f d) (h : ∀ r, w.Sample x r → ‖g r - f r‖ ≤ ε) :
    w.Pulse x k ε g d := by
  simpa only [zero_add, sub_add_cancel] using
    (of_small (f := fun r => g r - f r) h).add hf

omit [IsUltrametricDist E] in
lemma smul {a : 𝓡} (hf : w.Pulse x k ε f d) (ha : ‖a‖ ≤ 1) :
    w.Pulse x k ε (fun r => a • f r) (a • d) := by
  obtain ⟨p, hp, hp', he⟩ := hf
  refine ⟨fun r => a • p r, IsTate.smul (.const _) hp,
    hp'.const_smul _, fun r hr => ?_⟩
  rw [smul_comm, ← smul_sub]
  exact um_smul_left ha (he r hr)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → 𝓡 → E} {d : ι → E}
    (he : 0 ≤ ε) (hf : ∀ i ∈ s, w.Pulse x k ε (f i) (d i)) :
    w.Pulse x k ε (fun r => ∑ i ∈ s, f i r) (∑ i ∈ s, d i) := by
  simp only [← Finset.sum_apply]
  have hz : w.Pulse x k ε (0 : 𝓡 → E) 0 :=
    of_small fun _ _ => norm_zero.trans_le he
  exact sum_induction₂ (w.Pulse x k ε) hz (fun ha hb => add ha hb) hf

variable [CompleteSpace E]

lemma bound (hf : w.Pulse x k ε f d) (hx : x ∈ w.test) (hp : 0 < x 1)
    (h : ∀ r, w.Sample x r → ‖f r‖ ≤ ε) :
    ‖d‖ ≤ exp (-w.s) * ε := by
  have h0 : w.Pulse x k ε (fun _ => 0) d :=
    hf.of_close (fun r hr => by simpa using h r hr)
  obtain ⟨p, ha, hd, he⟩ := h0
  obtain ⟨u, hu, hs⟩ := sample_nodes hx hp
  have hb t (ht : ‖t‖ ≤ 1) : ‖p (cpowN w.s * t)‖ ≤ ε :=
    IsTate.norm_le ha hu (fun i => by simpa using he _ (hs i)) ht
  have := IsTate.norm_deriv_le ha hb (by simp : ‖(0 : 𝓡)‖ ≤ 1)
  rw [deriv_comp_mul_left _ p, mul_zero, hd.deriv] at this
  trop [this]

end Pulse

/-- Extract the pulse of an angularly small reading. -/
lemma blur_pulse [CompleteSpace E] {F : 𝓡 → AsymptoticVector3 → E} {d : AsymptoticVector3 → E}
    (hx : x ∈ w.test) (hp : 0 < x 1) (he : 0 ≤ ε)
    (hf : ∀ X ∈ A.cone, w.Pulse x k ε (fun r => F r X) (d X))
    (hb : ∀ r, w.Sample x r → Blur A n (F r) ε) :
    Blur A n d (exp (-w.s) * ε) := by
  intro X hX τ
  refine Pulse.bound (f := fun r => τ.apply (fun q => F r (X + q • asymptoticUnitVec 2))) (k := k)
    ?_ hx hp (fun r hr => hb r hr X hX τ)
  exact Pulse.sum he (fun i _ => (hf _ (A.cone_shift hX (τ.small i))).smul (τ.bound i))

/-- A term of order `j` after scaling has a regular extension
with value `d` at zero. -/
def Leading (w : Window A) (x : AsymptoticVector3) (j : ℕ) (f : 𝓡 → E) (d : E) : Prop :=
  ∃ g : 𝓡 → E, w.Radial g ∧ g 0 = d ∧
    ∀ r, w.Sample x r → r ^ (3 + j) • f r = g r

omit [IsUltrametricDist E] in
lemma Radial.mul_id (hf : w.Radial f) : w.Radial (fun r => r • f r) :=
  IsTate.smul (IsTate.mul (.const _) .id) hf

variable [CompleteSpace E]

lemma Radial.diff (hf : w.Radial f) : DifferentiableAt 𝓡 f 0 := by
  let e : 𝓡 ≃L[𝓡] 𝓡 := .smulLeft (Units.mk0 _ (cpowN_pos w.s).ne')
  rw [← map_zero e, ← e.comp_right_differentiableAt_iff]
  exact IsTate.differentiableAt hf (by simp)

lemma Leading.pulse (hf : w.Leading x k f d) (he : 0 ≤ ε) :
    w.Pulse x (k + 1) ε f d := by
  obtain ⟨g, hg, rfl, heq⟩ := hf
  refine ⟨_, hg.mul_id, ?_, fun r hr => ?_⟩
  · simpa using! (hasDerivAt_id' (0 : 𝓡)).smul hg.diff.hasDerivAt
  · rw [← add_assoc, pow_succ', mul_smul, heq r hr, sub_self, norm_zero]
    exact he

omit [CompleteSpace E] [IsUltrametricDist E] in
lemma Leading.raise (hf : w.Leading x k f d) {j} (h : k < j) :
    w.Leading x j f 0 := by
  have step {i d} (hi : w.Leading x i f d) : w.Leading x (i + 1) f 0 := by
    obtain ⟨g, hg, _, he⟩ := hi
    refine ⟨_, hg.mul_id, zero_smul .., fun r hr => ?_⟩
    rw [← add_assoc, pow_succ', mul_smul, he r hr]
  induction j, h using Nat.le_induction with
  | base => exact step hf
  | succ _ _ ih => exact step ih

end Window

/-!
## Normalizing conormal tuples

* A one-sided canonical action is detected directly by separation.
* Evaluated on our angular set, a two-sided action permits trading a
  common scalar across, exactly. Also, among scalar derivative terms,
  a radial one trades into an ordinary action.
* Accordingly, separation controls certain combinations. We use it
  first to read the higher-order scalar, without needing to bound its
  derivative; next, when we can bound this derivative, to read the
  current order (modulo opposite scalars).

Here we treat exact identities and direct bounds; the blur given in
the descent supplies the input for these.
-/

variable {m : Motion} {x X : AsymptoticVector3}
variable {j : ℕ}

theorem Heat.canon_zero : Heat.Canon (0 : Heat j) :=
  fun _ _ => ⟨Op.canon_zero, fun _ => rfl⟩

theorem irred_zero : Irred (j := j) 0 :=
  fun _ _ => rfl

section
variable (p q : CScalar j) (f : AsymptoticVector3 → AsymptoticMatrix3)

theorem Scalar.zero_act : (0 : CScalar j).act f x = 0 := by
  simp [act]

theorem Scalar.sub_act : (p - q).act f x = p.act f x - q.act f x := by
  simp [act, sub_smul, Finset.sum_sub_distrib]

theorem pdiff_zero (i) : pdiff i (0 : CScalar (j + 1)) = 0 := by
  funext _
  simp [pdiff]
end

theorem Motion.conormal_left (a : COp j) :
    m.conormal x a 0 0 0 0 = a.actMat (m.principal x) := by
  funext X
  simp [Motion.conormal, Op.zero_actMat, pdiff_zero, Scalar.zero_act]

theorem SeparatesAt.left {s : Finset (Test n)}
    (h : SeparatesAt A m j n s) (hx : x ∈ A.domain)
    {a : COp j} (ha : a.Canon) :
    ∃ τ ∈ s, ‖a‖ ≤ ‖τ.apply (a.actMat (m.principal x))‖ := by
  obtain ⟨τ, hτ, he⟩ :=
    h x hx a 0 0 0 0 ha Op.canon_zero Heat.canon_zero irred_zero rfl
  rw [Motion.conormal_left, Prod.norm_def] at he
  exact ⟨τ, hτ, (le_max_left ..).trans he⟩

theorem Separates.left (h : Separates A m) (hj : j ≤ 3) (hx : x ∈ A.domain)
    {a : COp j} (ha : a.Canon) {ε} (hb : Blur A n (a.actMat (m.principal x)) ε) :
    ‖a‖ ≤ ε := by
  obtain ⟨s, hs⟩ := h.tests j hj n
  obtain ⟨τ, -, he⟩ := hs.left hx ha
  exact he.trans (hb.test τ)

/-! ## Eliminating radial terms -/

abbrev Gradient (j : ℕ) := Fin 3 → CScalar (j + 1)

/-- Coefficient of the radial part, obtained by looking at powers of
the third variable in the third component. -/
def radial (c : Gradient j) : CScalar j :=
  fun s => c 2 (2 ::ₛ s)

/-- Eliminate radial terms. -/
def trim (c : Gradient j) : Gradient j :=
  fun i => c i - pshift i (radial c)

/-- The receiver correction by Euler homogeneity. -/
def toll (c : Gradient j) : COp j :=
  (-((3 + j : ℕ) : 𝓡)) • (radial c).proj

theorem irred_trim (c : Gradient j) : Irred (trim c) := by
  intro s hs
  dsimp [trim]
  rw [pshift, dite_eq_left hs, radial]
  simp

theorem norm_radial_le (c : Gradient j) : ‖radial c‖ ≤ ‖c‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s =>
    (norm_le_pi_norm (c 2) (2 ::ₛ s)).trans (norm_le_pi_norm _ _)

theorem norm_toll_le (c : Gradient j) : ‖toll c‖ ≤ ‖c‖ := by
  rw [toll, norm_smul, norm_neg, Scalar.norm_proj]
  trop [norm_radial_le c]

theorem Op.first_add (a b : COp j) : (a + b).first = a.first + b.first := rfl

theorem first_clear {b : COp j} {e} (he : e = -b.first) :
    (b + e.proj).first = 0 := by
  rw [Op.first_add, Scalar.first_proj, he, add_neg_cancel]

namespace Controls
variable (H : Controls A m)
include H

theorem principal_scalar (hx : x ∈ A.domain) (hX : X ∈ A.angles) (p : CScalar j) :
    p.proj.actMat (m.principal x) X = p.act (m.principal x) X :=
  p.actMat_proj ((H.principal.right x).atPoint ⟨hx, hX⟩)
    fun i => (A.isOpen_angles.eventually_mem hX).mono
      fun _ hY => H.principal_div hx hY i

theorem principal_trans_md (hx : x ∈ A.domain) (hX : X ∈ A.angles) (s : Multi j) :
    (md s (m.principal x) X)ᵀ = md s (m.principal x) X := by
  have hr : RegularAt (m.principal x) X := (H.principal.right x).atPoint ⟨hx, hX⟩
  rw [← md_transpose hr]
  exact md_congr ((A.isOpen_angles.eventually_mem hX).mono
    fun _ hY => H.principal_symm hx hY) _

theorem principal_trans_scalar (hx : x ∈ A.domain) (hX : X ∈ A.angles) (p : CScalar j) :
    (p.proj.actMat (m.principal x) X)ᵀ = p.proj.actMat (m.principal x) X := by
  simp [H.principal_scalar hx hX, Scalar.act, Matrix.transpose_sum, H.principal_trans_md hx hX]

theorem principal_toll (hx : x ∈ A.domain) (hX : X ∈ A.angles) (c : Gradient j) :
    ∑ i, X i • Scalar.act (pshift i (radial c)) (m.principal x) X =
      (toll c).actMat (m.principal x) X := by
  rw [toll, Op.smul_actMat, H.principal_scalar hx hX]
  have hr : RegularAt (m.principal x) X := (H.principal.right x).atPoint ⟨hx, hX⟩
  apply Scalar.euler _ hr
  filter_upwards [lt_mem_nhds (show (0 : 𝓡) < 1 from zero_lt_one)] with r hr
  filter_upwards [A.isOpen_angles.mem_nhds hX] with Y hY
  exact H.principal_hom hx hY hr

theorem normalize (hx : x ∈ A.domain) (hX : X ∈ A.angles)
    (a b : COp j) (T : Heat j) (p : CScalar (j + 1)) (c : Gradient j) (e : CScalar j) :
    m.conormal x (a - e.proj + toll c) (b + e.proj) T p (trim c) X =
      m.conormal x a b T p c X := by
  simp only [Motion.conormal, Op.add_actMat, Op.sub_actMat, Matrix.transpose_add,
    H.principal_trans_scalar hx hX, trim, Scalar.sub_act, smul_sub,
    Finset.sum_sub_distrib, H.principal_toll hx hX]
  abel

end Controls

/-- Separation on an arbitrary conormal blur, homogeneous problem.
Use this to read the endpoint pair modulo a scalar; their smallness
needs control of the scalar derivative `c` on just one side. -/
theorem Separates.bounds (h : Separates A m)
    (H : Controls A m) (hj : j ≤ 3) (hx : x ∈ A.domain)
    {a b : COp j} {T : Heat j} {p : CScalar (j + 1)} {c : Gradient j} {e : CScalar j}
    (ha : a.Canon) (hb : b.Canon) (hT : T.Canon)
    (he : e = -b.first)
    {ε} (hf : Blur A n (m.conormal x a b T p c) ε) :
    ‖p‖ ≤ ε ∧ ‖T‖ ≤ ε ∧
    ‖b + e.proj‖ ≤ ε ∧ ‖a - e.proj‖ ≤ max ε ‖c‖ := by
  have hg : Blur A n (m.conormal x (a - e.proj + toll c) (b + e.proj) T p (trim c)) ε :=
    hf.congr fun _ hX => H.normalize hx (A.cone_angles hX) ..
  obtain ⟨s, hs⟩ := h.tests j hj n
  have ht : (toll c).Canon := (radial c).canon_proj.smul _
  obtain ⟨τ, -, hle⟩ := hs x hx _ _ T p _ ((ha.sub e.canon_proj).add ht)
    (hb.add e.canon_proj) hT (irred_trim c) (first_clear he)
  have := hle.trans (hg.test τ)
  simp only [Prod.norm_def, max_le_iff] at this
  obtain ⟨ha', hb', hT', hp, -⟩ := this
  exact ⟨hp, hT', hb', by trop [ha', norm_toll_le c]⟩

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
