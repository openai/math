module

public import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Config
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Pair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Based -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.AnchorAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolvePaceField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RawSpace.SobIntRaw -- internal
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

-- internal

/-!
# Uniform elliptic inversion for the gauge

Write `H = D Z` for divergence composed with its adjoint, on fields
with dyadic period k. We need existence and uniqueness as well as
bounds uniform in k (cf. V C1.2–3). The anchor supplies a right inverse
B to D; it is this input which controls low frequencies.

* On the flat torus define a Fourier multiplier `flat` inverting a
  model operator (divergence of minus the symmetrized gradient, plus
  mass). Prove that `⟨f, flat f⟩` dominates the squared Sobolev norm in
  order -1, by a direct calculation.
* Localize this inverse on each dyadic annulus and glue back with
  powers of the radius chosen so both the principal symbol and the pairings
  match. The resulting positive right parametrix R gains two orders, and
  `H R - I` gains one. We work on high-regularity fields even in estimating
  low norms; no distributional completions needed.
* By adjointness and estimates on B, `⟨f,u⟩ = ⟨Bf, Zu⟩ ≲ ‖f‖₋₁ ‖Zu‖₀`.
  Test first on `f=Hu` to bound `‖Zu‖₀` in terms of Hu (again adjointness);
  then test on `u=Rf` to get HR bounded below at order -1. The same argument
  gives triviality of kernel of H. Higher order bounds via the remainder.
* At fixed period apply the Fredholm alternative to HR in order 6:
  compactness from gain of one order. This gives the desired existence
  with uniform bounds as above (`solve`).
* Specialize to `DZ_coercive` and `DZ_surj` (the public API).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false
open scoped FastGear
open scoped Accelerate FastAdditive

open scoped Price

-- begin internal

namespace Ell

open MeasureTheory Filter
open scoped Real ComplexConjugate ContDiff Topology

abbrev I := Fin 4
abbrev X4 := X 4
abbrev Sc := X4 → ℝ

section torus
open Torus

/-! ### Flat inverse: Fourier algebra -/

abbrev Lat := Torus.Z 4
abbrev Profile := I → ℂ

def Freq (k : Lat) := ∑ i : I, (k i : ℝ)^2

def projK (k : Lat) (u : Profile) : ℂ := ∑ i : I, (k i : ℂ) * u i

def magSq (u : Profile) := ∑ i : I, ‖u i‖^2

def pairing (u v : Profile) := ∑ i : I, (conj (u i) * v i).re

/-- Two-parameter family of symbols at mode k:
`aI + b k kᵀ` (complex linear). We will take
`a = ⟨k⟩²/2`, `b = 1/2` for the operator, and `flatK` below for its inverse. -/
def mult (k : Lat) (a b : ℝ) (u : Profile) : Profile :=
  fun i => a * u i + b * (k i : ℂ) * projK k u

lemma pairing_mult (k : Lat) (a b : ℝ) (u : Profile) :
    pairing u (mult k a b u) = a * magSq u + b * ‖projK k u‖^2 := by
  have he (i : I) :
      conj (u i) * mult k a b u i =
        a * (conj (u i) * u i) + b * (conj ((k i : ℂ) * u i) * projK k u) := by
    rw [mult, map_mul, map_intCast]
    ring
  unfold pairing
  rw [← Complex.re_sum]
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
  simp only [projK, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, magSq]

lemma proj_mult (k : Lat) (a b : ℝ) (u : Profile) :
    projK k (mult k a b u) = a * projK k u + b * (Freq k : ℂ) * projK k u := by
  unfold projK mult Freq
  push_cast
  rw [Finset.mul_sum (a := (a : ℂ)), Finset.mul_sum (a := (b : ℂ)), Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  unfold projK
  ring

/-- Rank-one perturbation formula. -/
def flatK (k : Lat) (u : Profile) : Profile :=
  mult k (2 / wt k^2) (-2 / wt k^2 / (wt k^2 + Freq k)) u

lemma freq_nonneg (k : Lat) : 0 ≤ Freq k := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma invertK (k : Lat) (u : Profile) :
    mult k (wt k^2 / 2) (1/2) (flatK k u) = u := by
  have hw := wt_pos k; have hf := freq_nonneg k
  have nz : (wt k : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hn : (wt k : ℂ)^2 + (Freq k : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < wt k ^ 2 + Freq k by positivity).ne'
  funext i
  rw [flatK, mult, proj_mult, mult]
  push_cast
  field_simp
  ring

lemma magSq_nonneg (u : Profile) : 0 ≤ magSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma single_mag (u : Profile) (i : I) : ‖u i‖^2 ≤ magSq u :=
  Finset.single_le_sum (f := fun i => ‖u i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma projK_le (k : Lat) (u : Profile) :
    ‖projK k u‖^2 ≤ Freq k * magSq u := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa [Freq, magSq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : I => |(k i : ℝ)|) (fun i => ‖u i‖)

/-- Uniform positivity on each mode:
since `Freq k = |k|² ≤ ⟨k⟩²`, the possible eigenvalues
`2/⟨k⟩²` and `2/(⟨k⟩²+|k|²)` are both comparable to `1/⟨k⟩²`. -/
lemma energyK (k : Lat) (u : Profile) :
    (wt k^2)⁻¹ * magSq u ≤ pairing u (flatK k u) ∧
    pairing u (flatK k u) ≤ 2 / wt k^2 * magSq u := by
  have hw := wt_pos k
  have hf := freq_nonneg k
  have le : 2 * Freq k ≤ wt k^2 + Freq k := by
    unfold Freq; rw [sq_wt]; linarith only
  rw [flatK, pairing_mult]
  constructor
  · field_simp
    linarith only [projK_le k u, mul_le_mul_of_nonneg_right le (magSq_nonneg u)]
  · field_simp
    linarith only [sq_nonneg ‖projK k u‖]

lemma pair_sym (u v : Profile) : pairing u v = pairing v u := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_re, map_mul, starRingEnd_self_apply, mul_comm]

lemma mag_flat (k : Lat) (u : Profile) :
    (wt k^2)^2 * magSq (flatK k u) ≤ 4 * magSq u := by
  have h := pairing_mult k (wt k^2 / 2) (1/2) (flatK k u)
  rw [invertK, pair_sym] at h
  have le := (energyK k u).2
  rw [h] at le
  have hw := wt_pos k
  field_simp at le
  linarith only [le, mul_nonneg (sq_nonneg (wt k)) (sq_nonneg ‖projK k (flatK k u)‖)]

/-! ### Flat inverse on fields -/

abbrev val (f : Vec) (i : I) : Sc := fun x => f x i

variable {s r : ℝ} {f g : Vec}

lemma val_bd (h : Bd s f r) (i : I) : Bd s (val f i) r := h.apply i

lemma val_has (h : Has s f) (i : I) : Has s (val f i) := h.apply i

lemma of_val (h : ∀ i, Bd s (val f i) r) : Bd s f (4 * r) := by
  simpa [I] using bd_pi' h

def fcK (f : Vec) (k : Lat) : Profile := fun i => fcr (val f i) k

def co (f : Vec) (i : I) : Torus.D 4 := fun k => flatK k (fcK f k) i

lemma co_bd (h : Bd s f r) (i : I) : (tor 4).Bd (s+2) (co f i) (4 * r) := by
  refine bd_tor_iff.mpr ⟨mul_nonneg (by norm_num) h.nonneg, fun S => ?_⟩
  calc
    _ ≤ ∑ k ∈ S, (wt k ^ s)^2 * (4 * magSq (fcK f k)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Real.rpow_add (wt_pos k), Real.rpow_two, mul_assoc, mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply le_trans _ (mag_flat k (fcK f k))
      exact mul_le_mul_of_nonneg_left (single_mag _ i) (sq_nonneg _)
    _ = 4 * ∑ i, ∑ k ∈ S, (wt k ^ s * ‖fcK f k i‖)^2 := by
      simp only [magSq, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    _ ≤ 4 * ∑ _i : I, r^2 := by
      gcongr with j
      exact (bd_tor_iff.mp (val_bd h j).fcr).sums S
    _ = _ := by simp [I]; ring

/-- Synthesize from Fourier coefficients `co`, i.e.
applying `flatK` to `fcK` mode by mode. -/
def flat (f : Vec) : Vec := fun x i => synr (co f i) x

lemma real_co (f : Vec) (i : I) : conjD (co f i) = co f i := by
  funext k
  have he (j : I) : conj (fcK f (-k) j) = fcK f k j := congrFun (conjD_fcr (val f j)) k
  have e : Freq (-k) = Freq k := by simp [Freq]
  simp only [conjD, co, flatK, mult, wt_neg, e, projK, map_add, map_mul, map_sum,
    Complex.conj_ofReal, map_intCast, he]
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]

lemma co_sum (h : Has 6 f) (i : I) : Summable (co f i) :=
  (co_bd h.bd i).has.tor_summable (by norm_num)

lemma flat_real (f : Vec) (i : I) :
    (fun x => (flat f x i : ℂ)) = syn (co f i) :=
  funext (ofReal_synr (real_co f i))

lemma fc_flat (h : Has 6 f) (i : I) :
    fcr (val (flat f) i) = co f i :=
  (congrArg fc (flat_real f i)).trans (fc_syn (co_sum h i))

lemma bd_flat (h : Has 6 f) (hb : Bd s f r) : Bd (s+2) (flat f) (16 * r) := by
  rw [show 16 * r = 4 * (4*r) by ring]
  apply of_val; intro i
  refine HScale.Bd.torus_real ?_ ?_ (Complex.continuous_re.comp (continuous_syn (co_sum h i)))
  · rw [fc_flat h]; exact co_bd hb i
  · intro k x; exact congrArg Complex.re (per_syn (co f i) k x)

lemma hi_flat (h : Has 6 f) : Has 8 (flat f) :=
  (bd_flat h h.bd).has.lower (by norm_num)

lemma flat_add (h : Has 6 f) (q : Has 6 g) : flat (f+g) = flat f + flat g := by
  funext x i
  have eq : co (f+g) i = co f i + co g i := by
    funext k
    have e (j : I) : fcK (f+g) k j = fcK f k j + fcK g k j :=
      congrFun (fcr_add_cont (val_has h j).cont (val_has q j).cont) k
    simp only [co, flatK, mult, projK, e, mul_add, Finset.sum_add_distrib, Pi.add_apply]
    exact add_add_add_comm ..
  simp [flat, synr, eq, syn_add (co_sum h i) (co_sum q i)]

lemma flat_smul (f : Vec) (a : ℝ) : flat (a • f) = a • flat f := by
  funext x i
  have eq : co (a • f) i = a • co f i := by
    funext k
    have e (j : I) : fcK (a • f) k j = a • fcK f k j := congrFun (fcr_smul_real a (val f j)) k
    simp only [co, flatK, mult, projK, e, Complex.real_smul, mul_left_comm _ (a : ℂ),
      ← Finset.mul_sum, Pi.smul_apply]
    rw [mul_add]
  simp [flat, synr, eq, syn_smul]

/-! ### Flat inverse: verification of equation -/

lemma cc {u : Sc} (h : Continuous u) : Continuous (fun x => (u x : ℂ)) :=
  Complex.continuous_ofReal.comp h

lemma fcr_sum {u : I → Sc} (h : ∀ i, Continuous (u i)) :
    fcr (∑ i, u i) = ∑ i, fcr (u i) := by
  simpa [fcr] using fc_sum Finset.univ fun i _ => integrable_μ (cc (h i))

lemma fcr_eq {u v : Sc} (h : Has s u) (g : Has s v) (e : fcr u = fcr v) : u = v := by
  have e' := eq_of_fc_eq (fun k x => congrArg Complex.ofReal (h.per k x)) (cc h.cont)
    (fun k x => congrArg Complex.ofReal (g.per k x)) (cc g.cont) e
  exact funext fun x => Complex.ofReal_injective (congrFun e' x)

lemma c1 {u : Sc} (h : Has s u) (hs : 4 ≤ s) : ContDiff ℝ 1 u := by
  simpa using h.contDiff (k := 1) (by price only [hs])

lemma fcr_pd {u : Sc} (h : Has s u) (hs : 4 ≤ s) (i : I) : fcr (pd i u) = dp i (fcr u) :=
  fcr_pd_real h.per (c1 h hs) i

/-- Minus symmetrized gradient, componentwise. -/
def sym (u : Vec) (j i : I) : Sc :=
  (-1/2 : ℝ) • (pd j (val u i) + pd i (val u j))

lemma sym_bd (h : Has 8 f) (hb : Bd s f r) (j i : I) :
    Bd (s-1) (sym f j i) r := by
  have b (j i : I) := (val_bd hb i).pd_of_c1 (c1 (val_has h i) (by norm_num)) j
  apply (((b j i).add (b i j)).smul _).mono
  norm_num; linarith only

lemma hi_sym (h : Has 8 f) (j i : I) : Has 7 (sym f j i) :=
  (sym_bd h h.bd j i).has.lower (by norm_num)

/-- Flat operator on a component. -/
def lhs (u : Vec) (i : I) : Sc :=
  (∑ j, pd j (sym u j i)) + (1/2 : ℝ) • val u i

lemma term_fc (h : Has 8 f) (j i : I) (k : Lat) :
    fcr (pd j (sym f j i)) k =
      (1/2 : ℂ) * ((k j : ℂ)^2 * fcK f k i + k i * (k j * fcK f k j)) := by
  rw [fcr_pd (hi_sym h j i) (by norm_num), sym, fcr_smul_real,
    fcr_add_cont ((val_has h i).pd (by norm_num) j).cont ((val_has h j).pd (by norm_num) i).cont,
    fcr_pd (val_has h i) (by norm_num), fcr_pd (val_has h j) (by norm_num)]
  simp only [dp, Pi.smul_apply, Complex.real_smul, Pi.add_apply, fcK]
  push_cast
  linear_combination
    (-(k j : ℂ) * ((k j : ℂ) * fcr (val f i) k + k i * fcr (val f j) k) / 2) *
      Complex.I_sq

lemma symbol (h : Has 8 f) (i : I) :
    Has 6 (lhs f i) ∧ ∀ k, fcr (lhs f i) k = mult k (wt k^2 / 2) (1/2) (fcK f k) i := by
  have p (j : I) : Has 6 (pd j (sym f j i)) :=
    ((hi_sym h j i).pd (by norm_num) j).lower (by norm_num)
  have s := has_sum (S := Finset.univ) fun j _ => p j
  have v := ((val_has h i).lower (show (6 : ℝ) ≤ 8 by norm_num)).smul (1/2)
  refine ⟨s.add v, fun k => ?_⟩
  rw [lhs, fcr_add_cont s.cont v.cont, fcr_sum (fun j => (p j).cont), fcr_smul_real, mult, sq_wt]
  simp only [Pi.add_apply, Finset.sum_apply, term_fc h, Pi.smul_apply, Complex.real_smul,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  unfold fcK projK
  push_cast
  ring

/-- `flat` inverts the flat operator. -/
lemma flat_eq (h : Has 6 f) (i : I) : lhs (flat f) i = val f i := by
  obtain ⟨has, formula⟩ := symbol (hi_flat h) i
  apply fcr_eq has (val_has h i)
  funext k
  have eq : fcK (flat f) k = flatK k (fcK f k) :=
    funext fun j => congrFun (fc_flat h j) k
  rw [formula, eq, invertK]
  rfl

/-! ### Positivity and flat energy -/

def work (f : Vec) := ∫ x, (f x ⬝ᵥ flat f x) ∂μ 4

lemma work_sum (h : Has 6 f) :
    HasSum (fun k => pairing (fcK f k) (flatK k (fcK f k))) (work f) := by
  unfold work dotProduct
  rw [integral_finsetSum]
  · refine hasSum_sum fun i _ => ?_
    have hi := parseval_fc (memLp_μ (cc (val_has h i).cont) _)
      (memLp_μ (cc (val_has (hi_flat h) i).cont) _)
    change HasSum (fun k => conj (fcK f k i) * fcr (val (flat f) i) k) _ at hi
    simp only [fc_flat h, Complex.conj_ofReal, ← Complex.ofReal_mul,
      integral_complex_ofReal] at hi
    exact Complex.hasSum_re hi
  · intro i _
    exact integrable_μ ((val_has h i).cont.mul (val_has (hi_flat h) i).cont)

lemma flat_energy (h : Has 6 f) : hnorm (-1) f ^ 2 ≤ 16 * work f := by
  have hw := work_sum h
  have hn (k : Lat) : 0 ≤ pairing (fcK f k) (flatK k (fcK f k)) :=
    le_trans (mul_nonneg (by positivity) (magSq_nonneg _)) (energyK _ _).1
  have nn : 0 ≤ work f := by rw [← hw.tsum_eq]; exact tsum_nonneg hn
  suffices hb : ∀ i, Bd (-1) (val f i) √(work f) by
    exact (pow_le_pow_left₀ (hnorm_nonneg ..) (of_val hb).le 2).trans (by
      rw [mul_pow, Real.sq_sqrt nn]; norm_num)
  intro i
  refine HScale.Bd.torus_real ?_ (val_has h i).per (val_has h i).cont
  refine bd_tor_iff.mpr ⟨by positivity, fun S => ?_⟩
  rw [Real.sq_sqrt nn, ← hw.tsum_eq]
  apply le_trans _ (hw.summable.sum_le_tsum S (fun k _ => hn k))
  apply Finset.sum_le_sum; intro k _
  rw [Real.rpow_neg_one, mul_pow, inv_pow]
  exact le_trans (mul_le_mul_of_nonneg_left (single_mag (fcK f k) i) (by positivity))
    (energyK _ _).1

end torus

/-! ### Positive parametrix by dyadic localization

Window bookkeeping. `W`, `W₂`, `W₃` are the standard cutoff times
radius to power 1, 2, 3 respectively (in annulus coordinates).

* For the pairing: gluing with W is adjoint to localizing with
  `V = radius⁻⁴ × W`, by the density in the period integral.
* For the principal symbol: each normalized derivative commuting
  through the glue picks up a factor of radius. Thus the top order
  term in HR is glued with W₃. But localizing with V and gluing with W₃
  gives back the input (`reconstruct`), since V times W₃ is the
  squared standard cutoff.
-/

open DSS

def lenMul (w : Sc) : Sc := fun x => len x * w x

def W : Sc := lenMul χ
def W₂ := lenMul W
def W₃ := lenMul W₂
def V : Sc := fun y => (len y ^ 4)⁻¹ * W y

lemma wW : Window W := window_χ.len_mul
lemma wW₂ : Window W₂ := wW.len_mul
lemma wW₃ : Window W₃ := wW₂.len_mul
lemma wV : Window V := wW.density

def localize (f : Vec) (j : ℤ) := loc V j f
def tiles (f : Vec) (j : ℤ) := flat (localize f j)

/-- The right parametrix: localize with `V`, apply `flat`, glue with `W`. -/
def R (f : Vec) := glue W (tiles f)

lemma reconstruct {f : Vec} (z : f 0 = 0) : glue W₃ (localize f) = f := by
  have he (y : X4) (i : ℤ) :
      W₃ y • localize f i y = χ y • loc χ i f y := by
    by_cases h : χ y = 0
    · simp [W₃, W₂, W, lenMul, h]
    have hy : y ∈ Torus.cube 4 := window_χ.in_cube (subset_tsupport _ h)
    have hn : len y ≠ 0 := len_ne_zero.mpr (by rintro rfl; exact h window_χ.zero)
    rw [localize, wV.loc_apply _ _ hy, window_χ.loc_apply _ _ hy, smul_smul, smul_smul]
    congr 1
    simp only [W₃, W₂, V, W, lenMul]
    field_simp
  funext x
  by_cases hx : x = 0
  · subst x; rw [z, wW₃.glue_zero]
  exact Eq.trans (tsum_congr fun i => he _ i) (glue_loc f hx)

section param
variable {k : ℕ} {f g : Vec}

lemma local_hi (h : Gear.Has k 6 f) (j : ℤ) : Torus.Has 6 (localize f j) :=
  h.2.loc wV j

lemma tiles_hi (h : Gear.Has k 6 f) (j : ℤ) : Torus.Has 8 (tiles f j) :=
  hi_flat (local_hi h j)

lemma tiles_per (h : Gear.Has k 6 f) : Function.Periodic (tiles f) (k : ℤ) :=
  fun j => congrArg flat (h.2.per.loc_periodic V j)

lemma R_add (h : Gear.Has k 6 f) (q : Gear.Has k 6 g) :
    R (f+g) = R f + R g := by
  unfold R
  rw [← wW.glue_add]; congr 1
  funext j
  rw [tiles, localize, wV.loc_add]
  exact flat_add (local_hi h j) (local_hi q j)

lemma R_smul (a : ℝ) (f : Vec) : R (a • f) = a • R f := by
  unfold R
  rw [← wW.glue_smul]; congr 1
  funext j
  rw [tiles, localize, wV.loc_smul, flat_smul]
  rfl

lemma R_hi (h : Gear.Has k 6 f) : Gear.Has k 8 (R f) :=
  ⟨wW.glue_zero _, wW.has_glue (tiles_per h) (tiles_hi h)⟩

end param

def vv (k : ℕ) (f g : Vec) : ℝ := periodIntegral k (fun x => f x ⬝ᵥ g x)

/-- Uniform positivity. -/
lemma R_energy : ∃ C > (0 : ℝ), ∀ {k : ℕ} {f : Vec}, Gear.Has k 6 f →
    Gear.norm k (-1) f ^ 2 ≤ C * vv k f (R f) := by
  -- Control the norm by those of localizations, via reconstruction.
  obtain ⟨b, bp, B⟩ := wW₃.bd_glue (E := X4) (-1)
  have hp : 0 < Torus.cvol 4 := by unfold Torus.cvol; positivity
  refine ⟨b^2 * (16 * Torus.cvol 4), by positivity, fun {k f} h => ?_⟩
  have h1 := (B (u := localize f) (k := k) (h.2.per.loc_periodic V)
    (fun i => (local_hi h i).lower (by norm_num))).le
  rw [reconstruct h.1] at h1
  refine (pow_le_pow_left₀ (hnorm_nonneg ..) h1 2).trans ?_
  -- The test is a sum of the corresponding flat tests.
  have e := wW.periodIntegral_glue h.2.per h.2.cont (tiles_per h)
    (fun i => (tiles_hi h i).cont) (dotCLM I)
  simp only [dotCLM_apply] at e
  rw [mul_pow, periodNorm_sq, vv, R, e, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have le := flat_energy (local_hi h i)
  rw [work, Torus.integral_μ, smul_eq_mul, ← mul_assoc] at le
  exact le

lemma val_glue {w : Sc} (hw : Window w) (u : ℤ → Vec) (i : I) :
    val (glue w u) i = glue w (fun j => val (u j) i) := by
  funext x
  unfold val glue
  rw [Pi.tsum_apply]
  · rfl
  · apply summable_of_hasFiniteSupport
    exact ((hw.finite x).preimage neg_injective.injOn).subset fun _ hj => left_ne_zero_of_smul hj

def valTile (f : Vec) (i : I) (l : ℤ) := val (tiles f l) i
def symTile (f : Vec) (j i : I) (l : ℤ) := sym (tiles f l) j i

section estimates
variable {k : ℋ ℕ} {f : ℋ Vec} {s : ℝ} {d : ℋ ℝ}

lemma glue_est (h : Ev (Gear.Has k 6 f)) (hb : Gear.O k s f d)
    {w : Sc} (hw : Window w) {t : ℝ} (T : Vec → Sc)
    (ht : ∀ {u r}, Torus.Has 8 u → Torus.Bd (s+2) u r → Torus.Bd t (T u) r) :
    Gear.O k t (glue w (fun i => T (tiles f i))) d := by
  obtain ⟨b, bp, B⟩ := hw.bd_glue (E := ℝ) t
  obtain ⟨c, cp, S⟩ := wV.stripNorm_bound (E := X4) s
  obtain ⟨m, mp, hb⟩ := hb
  refine ⟨b * (16 * (c * m)), by positivity, ?_⟩
  evt [h, hb]
  change Gear.Bd .. at hb ⊢
  have localB (i : ℤ) :
      Torus.Bd t (T (tiles f i)) (16 * stripNorm V i s f) :=
    ht (tiles_hi h i) (bd_flat (local_hi h i) (hb.1.2.loc wV i).bd)
  have out := B (k := k) (u := fun i => T (tiles f i))
    (fun i => congrArg T (tiles_per h i)) fun i => (localB i).has
  refine ⟨⟨hw.glue_zero _, out.has⟩, out.le.trans ?_⟩
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ bp.le
  apply le_trans (periodNorm_mono k (fun i => Torus.hnorm_nonneg ..) (fun i => (localB i).le))
  rw [periodNorm_mul, abs_of_pos (by norm_num)]
  exact mul_le_mul_of_nonneg_left (S ⟨hb.1.2, hb.2⟩) (by norm_num)

lemma val_est (h : Ev (Gear.Has k 6 f)) (hb : Gear.O k s f d)
    {w : Sc} (hw : Window w) (i : I) :
    Gear.O k (s+2) (glue w (valTile f i)) d :=
  glue_est h hb hw (fun u => val u i) (fun _ hv => val_bd hv i)

lemma sym_est (h : Ev (Gear.Has k 6 f)) (hb : Gear.O k s f d)
    {w : Sc} (hw : Window w) (j i : I) :
    Gear.O k (s+1) (glue w (symTile f j i)) d :=
  glue_est h hb hw (fun u => sym u j i)
    (fun hu hv => (sym_bd hu hv j i).lower (by price only))

lemma R_est (h : Ev (Gear.Has k 6 f)) (hb : Gear.O k s f d) :
    Gear.O k (s+2) (R f) d := by
  refine Gear.pace_pi hb.nn fun i => (val_est h hb wW i).congr ?_
  evt []
  exact (val_glue wW (tiles f) i).symm

end estimates

/-! ### Order -1 remainder: commute through the glue -/

def H (a : Anchor) (u : Vec) := D a.g (Z a.g u)

def hr (a : Anchor) (f : Vec) := H a (R f)

def remn (a : Anchor) (f : Vec) := f - hr a f

/-- Lead term of `Z(Rf)`. -/
def lead (f : Vec) : Met := fun x j i => glue W₂ (symTile f j i) x

def gradient (f : Vec) (j i : I) : Sc :=
  glue W₂ (fun l => pd j (valTile f i l))

lemma lead_eq (f : Vec) (j i : I) : (fun x => lead f x j i) =
    (-1/2 : ℝ) • (gradient f j i + gradient f i j) := by
  rw [gradient, gradient, ← wW₂.glue_add, ← wW₂.glue_smul]; rfl

section ident
variable {k : ℕ} {f : Vec}

abbrev proj (i : I) : X4 →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- Take the rpd componentwise. -/
lemma rpd_proj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : E →L[ℝ] ℝ) {u : X4 → E} (h : Gear.Has k 6 u) (x : X4) (j : I) :
    len x * p (pd j u x) = rpd j (fun y => p (u y)) x := by
  by_cases hx : x = 0
  · simp [hx, rpd_zero]
  exact congrArg (len x * ·) (pd_clm j p ((sixC h x hx).diff le_rfl)).symm

lemma gradient_eq (h : Gear.Has k 6 f) (j i : I) (x : X4) :
    len x * pd j (R f) x i - gradient f j i x = glue (rpd j W) (valTile f i) x := by
  have e : rpd j (val (R f) i) = glue (rpd j W) (valTile f i) + gradient f j i := by
    rw [R, val_glue wW]
    exact wW.rpd_glue (fun l => c1 (val_has (tiles_hi h l) i) (by norm_num)) j
  exact sub_eq_iff_eq_add.mpr
    ((rpd_proj (proj i) ((R_hi h).lower (by norm_num)) x j).trans (congrFun e x))

lemma glueSum (t : I → ℤ → Sc) :
    glue W₃ (∑ j, t j) = ∑ j, glue W₃ (t j) := by
  let L : (ℤ → Sc) →ₗ[ℝ] Sc := ⟨⟨glue W₃, wW₃.glue_add⟩, wW₃.glue_smul⟩
  exact map_sum L t _

def principalErr (f : Vec) (i : I) : Sc :=
  (∑ j, glue (rpd j W₂) (symTile f j i)) - (1/2 : ℝ) • glue W₃ (valTile f i)

/-- Order zero term: applying `C` to `lead` recovers the input to leading order. -/
lemma principal (h : Gear.Has k 6 f) (hl : Gear.Has k 6 (lead f)) (i : I) :
    val (C (lead f) - f) i = principalErr f i := by
  let z (j : I) := rpd j (fun x => lead f x j i)
  have lhs : val (C (lead f) - f) i = (∑ j, z j) - val f i := by
    funext x
    simp only [val, C, Pi.sub_apply, Finset.mul_sum, Finset.sum_apply]
    exact congrArg (· - f x i) (Finset.sum_congr rfl fun j _ =>
      rpd_proj ((proj i).comp (ContinuousLinearMap.proj j : Mat 4 →L[ℝ] X4)) hl x j)
  rw [lhs]
  let t (j : I) (l : ℤ) := pd j (symTile f j i l)
  have e : (∑ j, t j) + (1/2 : ℝ) • valTile f i = fun l => val (localize f l) i := by
    funext l
    rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    exact flat_eq (local_hi h l) i
  have g := congrArg (glue W₃) e
  rw [← val_glue wW₃, reconstruct h.1, wW₃.glue_add, wW₃.glue_smul, glueSum] at g
  have p (j : I) : z j = glue (rpd j W₂) (symTile f j i) + glue W₃ (t j) :=
    wW₂.rpd_glue (fun l => c1 (hi_sym (tiles_hi h l) j i) (by norm_num)) j
  simp only [p, Finset.sum_add_distrib, ← g, principalErr]
  abel

end ident

section remainder
variable {n : ℕ} {k : ℋ ℕ} {a : ℋ Anchor} {f : ℋ Vec} {s : ℝ} {d : ℋ ℝ}

lemma fuel_le (n : ℕ) : (n : ℝ) + 100 ≤ fuel n := by
  unfold fuel; price only

lemma fuel10 (n : ℕ) : (10 : ℝ) ≤ fuel n := by price only [fuel_le n]

def Maps (k : ℕ) (a : Anchor) :=
  ∀ ⦃u⦄, Gear.Has k 8 u → Gear.Has k 6 (Z a.g u) ∧ Gear.Has k 6 (H a u)

/-- High spaces used throughout the inversion: order 6 on the RHS
and order 8 on solutions. -/
lemma maps (ha : Moored n k a) : Ev (Maps k a) := by
  refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
  have b := ha.based
  have t := fuel10 n
  have z := b.Z_bound t (by norm_num) (by price only [t])
    (hu.mono fun hu => hu.lower (by norm_num)) (Gear.big_norm hu)
  have z6 := (z.lower (by norm_num : (6 : ℝ) ≤ 8-1)).has
  have d := b.D_bound t (by norm_num) (by price only [t]) z6 z
  exact z6.and (d.lower (by norm_num)).has

variable (ha : Moored n k a) (h : Ev (Gear.Has k 6 f)) (hb : Gear.O k s f d)
  (hs : -1 ≤ s) (hu : s ≤ fuel n - 3)
include h hb

include ha hs hu in
lemma lead_err : Gear.O k (s+2) (Z a.g (R f) - lead f) d := by
  refine Gear.pace_pi hb.nn fun i => Gear.pace_pi hb.nn fun j => ?_
  refine (ha.based.Z_error (fuel10 n) (by price only [hs]) (by price only [hu])
    (h.mono fun x => (R_hi x).lower (by norm_num)) (R_est h hb) (gradient f)
    ?_ i j).congr ?_
  · intro l m
    refine (val_est h hb (wW.rpd l) m).congr ?_
    evt [h]
    exact funext fun x => (gradient_eq h l m x).symm
  · evt []
    rw [← lead_eq]; rfl

lemma lead_est : Gear.O k (s+1) (lead f) d :=
  Gear.pace_pi hb.nn fun j => Gear.pace_pi hb.nn fun i => sym_est h hb wW₂ j i

omit hb in
lemma lead_has : Ev (Gear.Has k 6 (lead f)) :=
  ((lead_est h (Gear.big_norm h)).lower (by norm_num)).has

lemma principal_est : Gear.O k (s+1) (C (lead f) - f) d := by
  refine Gear.pace_pi hb.nn fun i => ?_
  have p : Gear.O k (s+1) (principalErr f i) d :=
    (Gear.pace_sum hb.nn (fun j _ => sym_est h hb (wW₂.rpd j) j i)).sub
      (((val_est h hb wW₃ i).lower (by price only)).const_smul _)
  refine p.congr ?_
  have q := lead_has h
  evt [h, q]
  exact (principal h q i).symm

include ha hs hu

/-- Remainder gains one order. Decompose its negative (HR - id) into

* `L`: (D-C) Z R,
* `M`: C (Z R - lead),
* `principal_est`: C lead - id.
-/
lemma remainder : Gear.O k (s+1) (remn a f) d := by
  have err := lead_err ha h hb hs hu
  have z := ((err.lower (by price only)).add (lead_est h hb)).congr (Ev.all (sub_add_cancel ..))
  have hi := ((maps ha).and h).mono fun p => (p.1 (R_hi p.2)).1
  have q := lead_has h
  have L := ha.based.D_lower (fuel10 n) (by price only [hs]) (by price only [hu]) hi z
  have M := (C_bound ha.based.pos ((hi.and q).mono fun p => p.1.sub p.2)
    err).lower (show s+1 ≤ s+2-1 by price only)
  refine ((L.add M).add (principal_est h hb)).neg.congr ?_
  evt [hi, q]
  have e : C (Z a.g (R f) - lead f) = C (Z a.g (R f)) - C (lead f) := by
    funext x
    simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg, Pi.sub_apply] using
      C_lin 1 (-1) (sixC hi x) (sixC q x)
  rw [e, remn, hr, H]
  abel

end remainder

/-! ### Energy estimate at order -1 -/

open Solve (pair frobMet frobMet_apply)

lemma square (u : Mat 4) : ‖u‖^2 ≤ ∑ i, ∑ j, u i j * u i j := by
  have := show ‖u‖ ≤ len fun i => len (u i) from
    (pi_norm_le_iff_of_nonneg (len_nonneg _)).mpr fun i =>
      (norm_le_len _).trans ((le_abs_self _).trans (abs_apply_le_len (fun j => len (u j)) i))
  apply (pow_le_pow_left₀ (norm_nonneg _) this 2).trans
  rw [len_sq]
  exact Finset.sum_le_sum fun i _ => (len_sq_dot _).le

lemma lower_pair : ∃ C > (0 : ℝ), ∀ {k} {w : Met}, Gear.Has k 6 w →
    Gear.norm k 0 w ^ 2 ≤ C * pair k w w := by
  obtain ⟨C, cp, hc⟩ := periodIntegral_norm_sq 4 (Mat 4)
  refine ⟨C, cp, fun hk => (hc (hk.2.lower (by norm_num))).1.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ cp.le
  refine periodIntegral_mono _ (fun x hx => (hk.2.cont x hx).norm.pow _) ?_ (fun x _ => square _)
  intro x hx
  have h := hk.2.cont x hx
  simpa only [Function.comp_def, frobMet_apply] using
    ((frobMet.continuous.continuousAt.comp h).clm_apply h)

/-- A fixed-period energy bound (same constant across the family). -/
structure Energy (k : ℕ) (a : Anchor) (P : ℝ) : Prop where
  pos : 0 < k
  maps : Maps k a
  test : ∀ {f u : Vec}, Gear.Has k 6 f → Gear.Has k 8 u →
    vv k f u ≤ P * Gear.norm k (-1) f * Gear.norm k (-1) (H a u)

section
variable {n k : ℕ} {a : Anchor} {K : ℝ} {f u : Vec}

lemma adj (ha : Dock n k a K) (h : Gear.Has k 8 u) {w : Met}
    (hw : Gear.Has k 6 w) (hs : w.Symm) :
    vv k (D a.g w) u = pair k w (Z a.g u) :=
  adjoint ha.pos (ha.has.lower (by price only [fuel10 n])) ha.temp
    (h.lower (by norm_num)) hw hs

lemma adjB (ha : Dock n k a K) (h : Gear.Has k 8 u) (hf : Gear.Has k 6 f) :
    vv k f u = pair k (a.B f) (Z a.g u) := by
  obtain ⟨hb, symb, e⟩ := ha.B_spec le_rfl (by price only) hf
  rw [← adj ha h (hb.lower (by norm_num)) symb, e]

end

lemma absorb {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y * x) : x ≤ y := by
  by_contra! h'
  exact (mul_lt_mul_of_pos_right h' (hy.trans_lt h')).not_ge (by simpa [sq] using h)

lemma energy {n : ℕ} {k : ℋ ℕ} {a : ℋ Anchor} (ha : Moored n k a) :
    ∃ P > (0 : ℝ), Ev (Energy k a P) := by
  -- Order -1 bound for B implies control of all pairings with u by ‖Z u‖₀.
  obtain ⟨M, m, b⟩ := Gear.pace_uniform (fun f => a.B f)
    (Gear.norm k (-1)) (Gear.Has k 6) (s := 0) fun f hf =>
    (ha.B (by price only) hf
      (Gear.big_norm (s := -1) (hf.mono fun h => h.lower (by norm_num)))).lower (by norm_num)
  obtain ⟨P, p, bound⟩ := Solve.pair_bound 0
  rw [neg_zero] at bound
  obtain ⟨C, c, lower⟩ := lower_pair
  have map := maps ha
  obtain ⟨_, dock⟩ := ha
  refine ⟨P*M*(C*(P*M)), by positivity, ?_⟩
  evt [b, dock, map]
  refine ⟨dock.pos, map, fun {f u} hf hu => ?_⟩
  obtain ⟨hz, hh⟩ := map hu
  have nn (g : Vec) : 0 ≤ P*M*Gear.norm k (-1) g :=
    mul_nonneg (by positivity) (Gear.norm_nonneg ..)
  have dot {g} (hg : Gear.Has k 6 g) :
      vv k g u ≤ P*M*Gear.norm k (-1) g * Gear.norm k 0 (Z a.g u) := by
    obtain ⟨has, le⟩ := b g hg
    rw [adjB dock hu hg, mul_assoc P]
    exact (le_abs_self _).trans ((bound has (hz.lower (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le p.le) (Gear.norm_nonneg ..)))
  -- With g=Hu, the same bound controls ‖Z u‖₀ itself.
  have z : Gear.norm k 0 (Z a.g u) ≤ C*(P*M*Gear.norm k (-1) (H a u)) := by
    refine absorb (mul_nonneg c.le (nn _)) ((lower hz).trans ?_)
    rw [← adj dock hu hz (Z_symm _), mul_assoc C]
    exact mul_le_mul_of_nonneg_left (dot hh) c.le
  exact (dot hf).trans ((mul_le_mul_of_nonneg_left z (nn _)).trans (le_of_eq (by ring)))

namespace Energy
variable {k : ℕ} {a : Anchor} {P : ℝ} {f u : Vec}

lemma definite (hk : 0 < k) (h : Gear.Has k 6 f)
    (z : vv k f (R f) ≤ 0) : f = 0 := by
  obtain ⟨C, c, lower⟩ := R_energy
  have hf := h.lower (show (-1 : ℝ) ≤ 6 by norm_num)
  exact (hf.2.hnorm_eq_zero hk hf.1).mp (sq_eq_zero_iff.mp (le_antisymm
    ((lower h).trans (mul_nonpos_of_nonneg_of_nonpos c.le z)) (sq_nonneg _)))

lemma nonpos (e : Energy k a P) (h : Gear.Has k 6 f) (q : Gear.Has k 8 u)
    (eq : H a u = 0) : vv k f u ≤ 0 := by
  simpa [eq] using e.test h q

lemma ker (e : Energy k a P) (h : Gear.Has k 8 u) (eq : H a u = 0) : u = 0 := by
  have h6 := h.lower (show (6 : ℝ) ≤ 8 by norm_num)
  apply definite e.pos h6
  simpa only [vv, dotProduct_comm] using e.nonpos ((R_hi h6).lower (by norm_num)) h eq

lemma hrker (e : Energy k a P) (h : Gear.Has k 6 f) (eq : hr a f = 0) : f = 0 :=
  definite e.pos h (e.nonpos h (R_hi h) eq)

end Energy

section recovery
variable {n : ℕ} {k : ℋ ℕ} {a : ℋ Anchor} {f : ℋ Vec} {d : ℋ ℝ}

/-- Bound HR from below in order -1 using energy. -/
lemma recover_low (ha : Moored n k a) (h : Ev (Gear.Has k 6 f))
    (hd : Gear.O k (-1) (hr a f) d) : Gear.O k (-1) f d := by
  obtain ⟨P, p, e⟩ := energy ha
  obtain ⟨C, c, lower⟩ := R_energy
  obtain ⟨B, b, high⟩ := hd
  refine ⟨C*P*B, by positivity, ?_⟩
  evt [e, h, high]
  obtain ⟨_, le⟩ := high
  refine ⟨h.lower (by norm_num), le_trans
    (b := C*P*Gear.norm k (-1) (hr a f)) ?_ ?_⟩
  · refine absorb (mul_nonneg (by positivity) (Gear.norm_nonneg ..))
      ((lower h).trans ((mul_le_mul_of_nonneg_left (e.test h (R_hi h)) c.le).trans ?_))
    exact le_of_eq (by unfold hr H; ring)
  · rw [mul_assoc (C*P)]
    exact mul_le_mul_of_nonneg_left le (by positivity)

/-- Gain regularity and estimate at order s, bootstrapping via `remainder`. -/
lemma recover_est (ha : Moored n k a) (h : Ev (Gear.Has k 6 f)) {s : ℝ}
    (hs : -1 ≤ s) (hu : s ≤ fuel n - 3) (hd : Gear.O k s (hr a f) d) :
    Gear.O k s f d := by
  obtain ⟨m, hm⟩ := exists_nat_ge (s+1)
  induction m generalizing s with
  | zero =>
    have : s = -1 := by push_cast at hm; linarith only [hs, hm]
    subst s; exact recover_low ha h hd
  | succ m ih =>
    let t := max (-1) (s-1)
    have lo : -1 ≤ t := le_max_left ..
    have up : t ≤ s := max_le hs (by price only)
    have step : s ≤ t+1 := sub_le_iff_le_add.mp (le_max_right ..)
    have b := ih lo (up.trans hu) (hd.lower up) (by unfold t; price only [hm])
    refine (hd.add ((remainder ha h b lo (up.trans hu)).lower step)).congr ?_
    exact Ev.all (add_sub_cancel ..)

end recovery

/-! ### Fredholm alternative on a fixed high order space -/

lemma fred {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) (hc : IsCompactOperator L) (hk : ∀ x, L x = x → x = 0) (y : E) :
    ∃ x, x - L x = y := by
  rcases hc.hasEigenvalue_or_mem_resolventSet (show (1 : ℝ) ≠ 0 from one_ne_zero) with h|h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have e := hx.apply_eq_smul
    rw [one_smul] at e
    exact False.elim (hx.2 (hk x e))
  · change IsUnit (algebraMap ℝ _ 1 - L) at h
    rw [map_one] at h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    exact ⟨b y, DFunLike.congr_fun hb y⟩

abbrev space (k : ℕ) := raw 4 X4 k 6
abbrev El (k : ℕ) := (space k).El

namespace Energy
variable {k : ℕ} {a : Anchor} {P : ℝ}

lemma compact_gain (hk : 0 < k) (C : ℝ) :
    IsCompact {x : El k | Bd k 7 x.val C} := by
  apply IsSeqCompact.isCompact
  intro u h
  obtain ⟨f, p, b, z, m, _, t⟩ := seq_compact hk (by norm_num)
    (show ∀ i, Bd k 7 (u i).val C from h)
  exact ⟨⟨f, z, b.1.lower (by norm_num)⟩, b, p, m,
    ((space k).tendsto_iff ..).mpr (t 6 (by norm_num))⟩

variable (e : Energy k a P)
include e

lemma lin {u v : Vec} (h : Gear.Has k 8 u) (q : Gear.Has k 8 v)
    (c d : ℝ) : H a (c • u + d • v) = c • H a u + d • H a v := by
  have he : Z a.g (c • u + d • v) = c • Z a.g u + d • Z a.g v :=
    funext fun x => Z_lin c d (sixC (h.lower (by norm_num)) x) (sixC (q.lower (by norm_num)) x)
  rw [H, he]
  exact funext fun x => D_lin c d (sixC (e.maps h).1 x) (sixC (e.maps q).1 x)

lemma unique {u v : Vec} (h : Gear.Has k 8 u) (q : Gear.Has k 8 v)
    (he : H a u = H a v) : u = v := by
  rw [← sub_eq_zero]
  apply e.ker (h.sub q)
  simpa [sub_eq_add_neg, he] using e.lin h q 1 (-1)

lemma remn_lin {u v : Vec} (h : Gear.Has k 6 u) (q : Gear.Has k 6 v)
    (c d : ℝ) : remn a (c • u + d • v) = c • remn a u + d • remn a v := by
  unfold remn hr
  rw [R_add (h.smul c) (q.smul d), R_smul, R_smul, e.lin (R_hi h) (R_hi q) c d]
  simp only [smul_sub]; abel

/-- Fredholm applied to HR on `space k`, given the remainder bound at order 6. -/
lemma surj {C : ℝ} (cp : 0 ≤ C)
    (b : ∀ x : El k, Gear.Bd k 7 (remn a x.val) (C * ‖x‖))
    {f : Vec} (hf : Gear.Has k 6 f) : ∃ g, Gear.Has k 6 g ∧ hr a g = f := by
  let : (space k).Sep := raw_sep _ _ e.pos
  let : (space k).Complete := raw_complete e.pos (by norm_num)
  have h6 (x : El k) : Gear.Has k 6 x.val := x.has
  have lo (x : El k) := (b x).lower (show (6 : ℝ) ≤ 7 by norm_num)
  let T : El k →ₗ[ℝ] El k := {
    toFun := fun x => ⟨_, (lo x).1⟩
    map_add' := fun x y => RawSpace.El.ext (by
      simpa using! e.remn_lin (h6 x) (h6 y) 1 1)
    map_smul' := fun c x => RawSpace.El.ext (by
      simpa using! e.remn_lin (h6 x) (h6 x) c 0) }
  let L := T.mkContinuous C (fun x => (lo x).2)
  have hc : IsCompactOperator L := by
    apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
    refine ⟨_, Metric.ball_mem_nhds _ zero_lt_one, _, compact_gain e.pos C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hh := (b x).mono (mul_le_of_le_one_right cp hx.le)
    exact ⟨hh.1.2, hh.2⟩
  have eq (x : El k) : hr a x.val = (x - L x).val :=
    (sub_sub_cancel x.val (hr a x.val)).symm
  have hk (x : El k) (h : L x = x) : x = 0 := by
    apply RawSpace.El.ext
    apply e.hrker (h6 x)
    rw [eq, h, sub_self]
    rfl
  obtain ⟨x, h⟩ := fred L hc hk ⟨f, hf⟩
  exact ⟨_, h6 x, (eq x).trans (congrArg RawSpace.El.val h)⟩

end Energy

/-! ### Solution on the family -/

lemma solve {n : ℕ} {k : ℋ ℕ} {a : ℋ Anchor} (ha : Moored n k a)
    {f : ℋ Vec} {s : ℝ} (hs : -1 ≤ s) (hu : s ≤ fuel n - 3)
    (hf : Ev (Gear.Has k 6 f)) {d : ℋ ℝ} (hd : Gear.O k s f d) :
    ∃ v : ℋ Vec, Ev (Gear.Has k 8 v) ∧ Ev (H a v = f) ∧ Gear.O k (s+2) v d := by
  have ex : Ev (∃ g, Gear.Has k 6 g ∧ hr a g = f) := by
    obtain ⟨_, _, e⟩ := energy ha
    -- Extract a uniform constant, gaining regularity for `remn`.
    obtain ⟨C, cp, b⟩ := Gear.pace_uniform (remn a) (Gear.norm k 6) (Gear.Has k 6)
      (s := 7) fun g hg =>
        (remainder ha hg (Gear.big_norm hg) (by norm_num) (by price only [fuel10 n])).lower
          (by norm_num)
    evt [e, b, hf]
    exact e.surj cp.le (fun x => b x.val x.has) hf
  -- Upgrade regularity via `recover_est` and hence control the solution.
  obtain ⟨g, hg⟩ := Ev.exists_iff.mp ex
  obtain ⟨h, e⟩ := Ev.and_iff.mp hg
  refine ⟨R g, h.mono (fun x => R_hi x), e, R_est h (recover_est ha h hs hu (hd.congr ?_))⟩
  evt [e]; exact e.symm

end Ell

-- end internal

/-- Elliptic estimate on any sequence of uniformly moored anchors. -/
public theorem Moored.DZ_coercive {k : ℋ ℕ} {a : ℋ Anchor} (ha : Moored 0 k a)
    {u : ℋ Vec} (hu : Ev (Gear.Has k 10 u))
    {d : ℋ ℝ} (hd : Gear.O k (-0.495) (D a.g (Z a.g u)) d) :
    Gear.O k 1.505 u d := /-impl-/ by
  have h : Ev (Gear.Has k 8 u) := hu.mono fun hu => hu.lower (by norm_num)
  obtain ⟨_, _, e⟩ := Ell.energy ha
  obtain ⟨v, hv, eq, bv⟩ := Ell.solve ha (by norm_num) (by price only [Ell.fuel10 0])
    ((e.and h).mono fun p => (p.1.maps p.2).2) hd
  refine (bv.lower (by norm_num)).congr ?_
  evt [e, hv, eq, h]
  exact e.unique hv h eq

/-- High-regularity surjectivity. -/
public theorem Moored.DZ_surj {n : ℕ} (hn : 20 ≤ n) {k : ℋ ℕ} {a : ℋ Anchor} (ha : Moored n k a)
    {f : ℋ Vec} {d : ℋ ℝ} (hf : Gear.O k n f d) :
    ∃ u : ℋ Vec, Ev (D a.g (Z a.g u) = f) ∧ Gear.O k (n+2) u d := /-impl-/ by
  have lo : (6 : ℝ) ≤ n := by exact_mod_cast Nat.le_trans (by decide) hn
  obtain ⟨v, _, e, bv⟩ := Ell.solve ha (by price only) (by price only [Ell.fuel_le n])
    (hf.lower lo).has hf
  exact ⟨v, e, bv⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
