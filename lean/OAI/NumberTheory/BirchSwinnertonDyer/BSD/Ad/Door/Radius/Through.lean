module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius.Gauss
import Mathlib.Analysis.Analytic.Binomial

/-!
# Gauss bounds through a finite degree

And implicit-equation applications:
* Inverting a unit germ.
* A family of idempotents at the center, whose squares are perturbed
  by linear combinations with small coefficients.
* Taking e-th roots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius
open Laurent Filter Topology Real

variable {v : AbsoluteValue ℂ ℝ} {a C D : ℝ} {f g : ℂ → ℂ} {l m n : ℤ}

def Through (v : AbsoluteValue ℂ ℝ) (a C : ℝ) (n : ℤ) (f : ℂ → ℂ) :=
  ∀ i ≤ n, v (coeff i f) ≤ exp (a*i) * C

lemma Fits.through (hf : Fits v a C f) (n : ℤ) : Through v a C n f :=
  fun i _ => hf.le i

namespace Through

lemma nonneg (hf : Through v a C n f) : 0 ≤ C :=
  nonneg_of_mul_nonneg_right ((v.nonneg _).trans (hf n le_rfl)) (exp_pos _)

lemma weaken (hf : Through v a C n f) (h : C ≤ D) : Through v a D n f :=
  fun i hi => (hf i hi).trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)

lemma congr (hf : Through v a C n f) (h : f =ᶠ[𝓝[≠] 0] g) : Through v a C n g :=
  fun i hi => by rw [← coeff_congr _ h]; exact hf i hi

lemma neg (hf : Through v a C n f) : Through v a C n (-f) :=
  fun i hi => by rw [map_neg, map_neg_eq_map]; exact hf i hi

lemma start (hs : Starts l f) (hn : n < l) (hc : 0 ≤ C) :
    Through v a C n f := by
  intro i hi
  rw [hs.coeff_eq_zero (hi.trans_lt hn), map_zero]
  positivity

lemma fits (hm : MeromorphicAt f 0) (hf : ∀ n : ℕ, Through v a C n f) :
    Fits v a C f := ⟨hm,fun i => hf i.toNat i (by omega)⟩

lemma unsmul {c : ℂ} (hc : c ≠ 0) (hf : Through v a (v c * C) n (c • f)) :
    Through v a C n f := by
  intro i hi
  have h := hf i hi
  rw [map_smul, smul_eq_mul, map_mul, mul_left_comm] at h
  exact le_of_mul_le_mul_left h (v.pos hc)

variable (hv : IsNonarchimedean v)
include hv

lemma add (hf : Through v a C n f) (hg : Through v a C n g) :
    Through v a C n (f+g) :=
  fun i hi => by rw [map_add]; exact (hv _ _).trans (max_le (hf i hi) (hg i hi))

lemma sub (hf : Through v a C n f) (hg : Through v a C n g) :
    Through v a C n (f-g) := by rw [sub_eq_add_neg]; exact hf.add hv hg.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ}
    (hc : 0 ≤ C) (h : ∀ i ∈ s, Through v a C n (f i)) :
    Through v a C n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add hv) ((fits_zero hc).through n) h

lemma mul (hs : Starts l f) (ht : Starts m g)
    (hf : Through v a C (n-m) f) (hg : Through v a D (n-l) g) :
    Through v a (C*D) n (f*g) := by
  have hc := hf.nonneg
  have hd := hg.nonneg
  intro i hi
  rw [conv hs ht]
  refine sum_le hv (by positivity) fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  rw [map_mul]
  exact (mul_le_mul (hf _ (by omega)) (hg _ (by omega)) (v.nonneg _) (by positivity)).trans
    (by rw [wt_mul, sub_add_cancel])

lemma mul_one' (hs : Starts l f) (ht : Starts m g)
    (hf : Through v a 1 (n-m) f) (hg : Through v a 1 (n-l) g) :
    Through v a 1 n (f*g) := by simpa using mul hv hs ht hf hg

end Through

lemma starts_one_iff (hf : Starts 0 f) : Starts 1 f ↔ coeff 0 f = 0 :=
  ⟨fun hs => hs.coeff_eq_zero (by omega), fun h =>
    hf.upgrade fun i hi => by simpa [show i = 0 by rw [Finset.mem_Ico] at hi; omega]⟩

lemma starts_const (c : ℂ) : Starts 0 (fun _ => c) := starts_holo analyticAt_const

lemma starts_unit_one : Starts 0 1 := starts_const 1

lemma starts_one_sub (hf : Starts 0 f) (h0 : coeff 0 f = 1) : Starts 1 (f-1) :=
  (starts_one_iff (hf.sub starts_unit_one)).mpr (by
    rw [map_sub, h0, sub_eq_zero]
    exact (coeff_zero (analyticAt_const (v := 1))).symm)

variable (hv : IsNonarchimedean v)
include hv

/-- Unit inverse. -/
lemma Fits.inv_of (hf : Fits v a 1 f) (hs : Starts 0 f) (h0 : coeff 0 f = 1)
    (ht : Starts 0 g) (h : f*g =ᶠ[𝓝[≠] 0] 1) : Fits v a 1 g := by
  have aux (n : ℤ) (ih : Through v a 1 (n-1) g) : Through v a 1 n g := by
    have hm := Through.mul_one' hv (starts_one_sub hs h0) ht (n := n)
      ((hf.sub hv fits_one).through _) ih
    refine ((fits_one.through n).sub hv hm).congr ?_
    rw [sub_mul, one_mul]
    refine ((EventuallyEq.refl _ _).sub (h.sub (EventuallyEq.refl _ _))).trans ?_
    rw [sub_sub_cancel]
  apply Through.fits ht.meromorphicAt
  intro n
  induction n with
  | zero => exact aux _ (Through.start ht (by omega) zero_le_one)
  | succ n ih => apply aux; simpa

lemma Fits.inv_unit (hf : Fits v a 1 f) (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 1) :
    Fits v a 1 f⁻¹ := by
  have hn : f 0 ≠ 0 := h0 ▸ one_ne_zero
  apply hf.inv_of hv (starts_holo ha) ((coeff_zero ha).trans h0) (starts_holo (ha.inv hn))
  filter_upwards [(ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with z hz
  exact mul_inv_cancel₀ hz

/-- Approximate idempotents. -/
lemma idempotent {I : Type*} [Fintype I]
    (y : I → ℂ → ℂ) (p : I → I → ℂ → ℂ)
    (hy : ∀ i, Starts 0 (y i))
    (hy0 : ∀ i, coeff 0 (y i) = 0 ∨ coeff 0 (y i) = 1)
    (hp : ∀ i j, Starts 1 (p i j))
    (hc : ∀ i j, Fits v a 1 (p i j))
    (h : ∀ i, y i * y i - y i =ᶠ[𝓝[≠] 0] ∑ j, p i j * y j)
    (i : I) : Fits v a 1 (y i) := by
  have step (n : ℤ) (ih : ∀ i, Through v a 1 (n-1) (y i)) (i : I) :
      Through v a 1 n (y i) := by
    have hq : Through v a 1 n (y i*y i - y i) :=
      (Through.sum hv zero_le_one fun j _ =>
        Through.mul_one' hv (hp i j) (hy j) ((hc i j).through _) (ih j)).congr (h i).symm
    rcases hy0 i with h0 | h1
    · have hs := (starts_one_iff (hy i)).mpr h0
      have hm := Through.mul_one' hv hs hs (n := n) (ih i) (ih i)
      simpa using hm.sub hv hq
    · have hs := starts_one_sub (hy i) h1
      have ht := (ih i).sub hv (fits_one.through _)
      have hm := Through.mul_one' hv hs hs (n := n) ht ht
      rw [show y i = y i*y i - y i - (y i-1)*(y i-1) + 1 by ring]
      exact (hq.sub hv hm).add hv (fits_one.through _)
  apply Through.fits (hy i).meromorphicAt
  intro n
  induction n generalizing i with
  | zero => exact step _ (fun j => Through.start (hy j) (by omega) zero_le_one) i
  | succ n ih => exact step _ (fun j => by simpa using ih j) i

omit hv in
lemma Through.cut (h : Through v a C n f) (hm : m ≤ n) : Through v a C m f :=
  fun i hi => h i (hi.trans hm)

/-- Taking e-th root of a unit, with a budget accounting for wild places. -/
lemma fits_radical {e : ℕ} (he : 0 < e)
    (hs : Starts 0 f) (h0 : coeff 0 f = 1)
    (hf : Fits v a (v e * v e) (f^e-1)) :
    Fits v a 1 f := by
  have hc := v.nonneg (e:ℂ)
  have hu : v e ≤ 1 := hv.apply_natCast_le_one (by simp) (map_one v)
  have ht := starts_one_sub hs h0
  suffices Fits v a (v e) (f-1) by simpa using (this.weaken hu).add hv fits_one
  apply Through.fits ht.meromorphicAt
  intro n
  induction n with
  | zero => exact Through.start ht (by omega) hc
  | succ n ih =>
    have aux (d : ℕ) : Starts 1 (f^d-1) ∧ Through v a (v e) n (f^d-1) ∧
        Through v a (v e * v e) ((n:ℤ)+1) (f^d-1-(d:ℂ) • (f-1)) := by
      induction d with
      | zero =>
        rw [pow_zero, sub_self, Nat.cast_zero, zero_smul, sub_self]
        exact ⟨starts_zero _, (fits_zero hc).through _, (fits_zero (mul_nonneg hc hc)).through _⟩
      | succ d hd =>
        have hm : Through v a (v e * v e) ((n:ℤ)+1) ((f^d-1)*(f-1)) :=
          Through.mul hv hd.1 ht (by simpa using hd.2.1) (by simpa)
        rw [pow_succ, show f^d*f-1 = (f^d-1)+(f-1)+(f^d-1)*(f-1) by ring]
        refine ⟨(hd.1.add ht).add ((hd.1.mul ht).weaken (by omega)),
          (hd.2.1.add hv ih).add hv ((hm.cut (by omega)).weaken (mul_le_of_le_one_right hc hu)), ?_⟩
        rw [Nat.cast_succ, add_smul, one_smul]
        convert hd.2.2.add hv hm using 1
        ring
    apply Through.unsmul (Nat.cast_ne_zero.mpr he.ne')
    simpa using (hf.through _).sub hv (aux e).2.2

lemma Fits.root {e : ℕ} (he : 0 < e)
    (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 1) (hf : Fits v a 1 (f^e)) :
    Fits v (a - 2 * log (v e)) 1 f := by
  refine fits_radical hv he (starts_holo ha) ((coeff_zero ha).trans h0) ?_
  have hs := starts_one_sub (starts_holo (ha.pow e)) (by
    rw [coeff_zero (ha.pow e)]; simp [h0])
  have hc := v.pos (Nat.cast_ne_zero.mpr he.ne')
  have hnon := log_nonpos hc.le (hv.apply_natCast_le_one (by simp) (map_one v))
  refine ((hf.sub hv fits_one).mono hs (show a ≤ a - 2 * log (v e) by linarith)).weaken ?_
  rw [sub_sub_cancel, Int.cast_one, mul_one, mul_one, two_mul, exp_add, exp_log hc]

lemma Fits.power_unit (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 1)
    (hf : Fits v a 1 f) (m : ℤ) :
    Fits v a 1 (fun z => (f z)^m) := by
  rcases Int.eq_nat_or_neg m with ⟨m,rfl|rfl⟩
  · simpa using! hf.pow hv m
  · simpa [← inv_pow] using! (hf.inv_unit hv ha h0).pow hv m

omit hv in
lemma coeff_binomial (a : ℂ) (j : ℕ) :
    coeff j (fun z => (1+z)^a) = Ring.choose a j := by
  have h := Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := a)
  have e := h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h
  rw [coeff_nat _ h.analyticAt]
  have hj := DFunLike.congr_fun (congrFun e j) (fun _ => 1)
  rw [binomialSeries_apply] at hj
  simpa using hj

lemma choose_cost {e : ℕ} (he : 0 < e) (m : ℤ) (j : ℕ) :
    v (Ring.choose ((m:ℂ)/e) j) ≤ exp (-(2*log (v e)) * j) := by
  let f (z : ℂ) := (1+z)^((m:ℂ)/e)
  have ha : AnalyticAt ℂ f 0 := Complex.one_add_cpow_hasFPowerSeriesAt_zero.analyticAt
  have h1 : Fits v 0 1 (fun z => 1+z) :=
    Fits.add hv fits_one (show Fits v 0 1 (fun z => z) by
      simpa [show shift 1 1 = (fun z => z) by ext; simp [shift]] using (fits_one (v := v) (a := 0)).shift 1)
  have hf : Fits v 0 1 (f^e) := by
    have E : f^e = fun z => (1+z)^m := by
      ext z
      unfold f
      rw [Pi.pow_apply, ← Complex.cpow_mul_nat, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne'),
        Complex.cpow_intCast]
    rw [E]
    exact h1.power_unit hv (analyticAt_const.add analyticAt_id) (by simp) m
  have h := (hf.root hv he ha (by simp [f])).le j
  simpa [f,coeff_binomial] using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius
