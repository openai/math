module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.SpecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderPoly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.CoreExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Stroke tables

Part of compiling the writer terminal (Cr3–4).
Algebra and generic estimates /
execution.

The codec output is a differential polynomial on each payload. The
ending instruction processes four such spectra to one writer slot,
including more differentiations (modeling temporal moments). All
but the first payload are dummy (broad cutoff). Regroup into masks
for each final differential monomial to be applied to the *first*
payload.

* `D`: scaled derivatives (for the payload problem, scale Hg).
* `weight`: coefficient of a final differential monomial.
* `tally`: regrouped instruction. These are our strokes.
* `sig`: how these monomials act, after synthesis, on temporal
  payload recipes.
* `Ratios.shell`, `Ratios.stable`: costs.
* `RatiosExec.tally`: execution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Stroke

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open Spec Filter Topology
open scoped ContDiff ComplexConjugate
open Micro (cis)

/-! ## Jet algebra -/

def D (g : ℂ) (n : ℕ) (f : Spec1) (x : ℝ) : ℂ :=
  g ^ n * iteratedDeriv n f x

def conv (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℂ) * a k * b (n-k)

section
variable (g : ℂ) (n : ℕ)

lemma D_zero (f : Spec1) : D g 0 f = f := by
  funext x
  rw [D, pow_zero, iteratedDeriv_zero, one_mul]

lemma D_const (c : ℂ) (x : ℝ) :
    D g n (fun _ => c) x = if n = 0 then c else 0 := by
  rw [D, iteratedDeriv_const]
  split
  · subst n; rw [pow_zero, one_mul]
  · rw [mul_zero]

lemma D_const_of_germ {f : Spec1} {x : ℝ} {c : ℂ} (hf : f =ᶠ[𝓝 x] fun _ => c) :
    D g n f x = if n = 0 then c else 0 := by
  rw [← D_const g _ _ x, D, hf.iteratedDeriv_eq, D]

lemma D_const_mul (c : ℂ) (f : Spec1) (x : ℝ) :
    D g n (fun x => c * f x) x = c * D g n f x := by
  rw [D, D, iteratedDeriv_const_mul_field, mul_left_comm]

private lemma toAt {f : Spec1} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n f x :=
  (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

lemma D_sum {I : Type*} {s : Finset I} {f : I → Spec1}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (x : ℝ) :
    D g n (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, D g n (f i) x := by
  rw [D, iteratedDeriv_fun_sum (fun i hi => toAt (hf i hi) n x), Finset.mul_sum]
  rfl

lemma D_comp (m : ℕ) (f : Spec1) (x : ℝ) :
    D g n (D g m f) x = D g (n+m) f x := by
  unfold D
  rw [iteratedDeriv_const_mul_field, pow_add, mul_assoc]
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

lemma D_smooth {f : Spec1} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D g n f) := by
  refine contDiff_const.mul ?_
  induction n with
  | zero => rwa [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv'

lemma D_mul {f f' : Spec1} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (x : ℝ) :
    D g n (fun x => f x * f' x) x =
      conv (fun k => D g k f x) (fun k => D g k f' x) n := by
  change D g n (f * f') x = _
  unfold conv D
  rw [iteratedDeriv_mul (toAt hf n x) (toAt hf' n x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← pow_mul_pow_sub _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  beta_reduce
  ac_rfl

lemma D_affine_pow {f : Spec1} {d : ℂ} (hf : ∀ x, HasDerivAt f d x) (a : ℕ) (x : ℝ) :
    D g n (fun x => f x ^ a) x =
      (g * d)^n * a.descFactorial n * f x ^ (a-n) := by
  have H : iteratedDeriv n (fun x => f x ^ a) =
      fun x => d^n * a.descFactorial n * f x ^ (a-n) := by
    induction n with
    | zero => simp only [pow_zero, Nat.descFactorial_zero, Nat.cast_one,
        one_mul, Nat.sub_zero, iteratedDeriv_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext y
      rw [(((hf y).fun_pow _).const_mul _).deriv, pow_succ,
        Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
      ac_rfl
  rw [D, H, mul_pow, mul_assoc, mul_assoc, ← mul_assoc (d^n)]

end

/-! ## Monomials and decoder -/

abbrev Key := ℕ × ℕ

def box (J : ℕ) : Finset Key := Finset.range J ×ˢ Finset.range J

def X (z q : ℝ) : ℂ := ↑((q-1)/z)

/-- A differential monomial acting on a spectrum. -/
def mon (z g : ℝ) (r : Key) (f : Spec1) (q : ℝ) : ℂ :=
  X z q ^ r.1 * D g r.2 f q

/-- Differential polynomial. The codec expression applied to one payload. -/
def decode (J : ℕ) (z g : ℝ) (c : Key → ℂ) (f : Spec1) (q : ℝ) : ℂ :=
  ∑ r ∈ box J, c r * mon z g r f q

lemma X_smooth (z : ℝ) : ContDiff ℝ ∞ (X z) := by
  unfold X
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.sub contDiff_const).div_const z)

lemma mon_smooth (z g : ℝ) (r : Key) {f : Spec1} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (mon z g r f) :=
  ((X_smooth z).pow r.1).mul (D_smooth g r.2 hf)

lemma decode_smooth (J : ℕ) (z g : ℝ) (c : Key → ℂ) {f : Spec1} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (decode J z g c f) :=
  ContDiff.sum fun _ _ => contDiff_const.mul (mon_smooth _ _ _ hf)

/-! ### Applying more derivatives -/

abbrev Split := Key × ℕ

def splits (J n : ℕ) : Finset Split := box J ×ˢ Finset.range (n+1)

def nextKey (n : ℕ) (s : Split) : Key :=
  (s.1.1-s.2, n-s.2+s.1.2)

def entry (z g : ℝ) (n : ℕ) (s : Split) : ℂ :=
  n.choose s.2 * ((g : ℂ) / z)^s.2 * s.1.1.descFactorial s.2

lemma D_decode (J : ℕ) (z g : ℝ) (c : Key → ℂ) (n : ℕ)
    {f : Spec1} (hf : ContDiff ℝ ∞ f) (q : ℝ) :
    D g n (decode J z g c f) q =
    ∑ s ∈ splits J n, c s.1 * entry z g n s * mon z g (nextKey n s) f q := by
  unfold decode
  rw [D_sum, splits, Finset.sum_product]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [D_const_mul]
    unfold mon
    rw [D_mul _ _ ((X_smooth z).pow _) (D_smooth _ _ hf), conv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have dx (x) : HasDerivAt (X z) (z : ℂ)⁻¹ x := by
      rw [← Complex.ofReal_inv, ← one_div]
      exact (((hasDerivAt_id' x).sub_const 1).div_const z).ofReal_comp
    rw [D_affine_pow _ _ dx, D_comp, ← div_eq_mul_inv]
    simp only [entry, nextKey, mul_assoc]
  · exact fun _ _ => contDiff_const.mul (mon_smooth _ _ _ hf)

/-! ## A pulse recoded -/

/-- Signed quartic basis multiplicativity. -/
lemma quad_mul (a b : Fin 4 → ℂ) :
    quad (fun i => a i * b i) = quad a * quad b := by
  simp only [quad, map_mul]
  ac_rfl

lemma quad_sum {I : Type*} (S : Fin 4 → Finset I) (a : Fin 4 → I → ℂ) :
    quad (fun i => ∑ x ∈ S i, a i x) =
    ∑ t ∈ Fintype.piFinset S, quad fun i => a i (t i) := by
  let sg (i : Fin 4) : ℂ →+ ℂ :=
    if i = 0 ∨ i = 1 then AddMonoidHom.id _ else (starRingEnd ℂ).toAddMonoidHom
  have Q (a : Fin 4 → ℂ) : quad a = ∏ i, sg i (a i) := by
    rw [Fin.prod_univ_four]
    rfl
  simp only [Q, map_sum]
  exact Finset.prod_univ_sum ..

lemma quad_zero {v : Fin 4 → ℂ} {i} (hi : v i = 0) : quad v = 0 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases this with rfl|rfl|rfl|rfl <;> simp only [quad, hi, map_zero, mul_zero, zero_mul]

abbrev Pack := Fin 4 → Split

def packs (J : ℕ) (p : Powers) : Finset Pack :=
  Fintype.piFinset fun i => splits J (p.1 i)

def child (p : Powers) (t : Pack) (i : Fin 4) : Key :=
  nextKey (p.1 i) (t i)

/-- Final monomial key of the product. -/
def total (p : Powers) (t : Pack) : Key :=
  (p.2 + ∑ i, (child p t i).1, (child p t 0).2)

/-- Selector for keys compatible with the three dummy inputs. -/
def sel (d : Fin 4 → ℕ) : ℂ :=
  quad fun i => if i = 0 ∨ d i = 0 then 1 else 0

/-- The three dummy payloads equal 1 on the support of the first. -/
def Plateau (f : Fin 4 → Spec1) : Prop :=
  ∀ q, (f 0 =ᶠ[𝓝 q] fun _ => 0) ∨ (∀ i, i ≠ 0 → f i =ᶠ[𝓝 q] fun _ => 1)

private lemma quad_plateau {f : Fin 4 → Spec1} (hf : Plateau f)
    (g : ℂ) (d : Fin 4 → ℕ) (q : ℝ) :
    quad (fun i => D g (d i) (f i) q) =
      sel d * D g (d 0) (f 0) q := by
  rcases hf q with h|h
  · have e : D g (d 0) (f 0) q = 0 := (D_const_of_germ g _ h).trans (ite_self _)
    rw [quad_zero (i := 0) e, e, mul_zero]
  · simp only [sel, quad]
    rw [D_const_of_germ g _ (h 1 (by decide)), D_const_of_germ g _ (h 2 (by decide)),
      D_const_of_germ g _ (h 3 (by decide))]
    simp +decide only [true_or, false_or, ite_true, one_mul]
    ac_rfl

private lemma quad_X (z q : ℝ) (n : Fin 4 → ℕ) :
    quad (fun i => X z q ^ n i) = X z q ^ (∑ i, n i) := by
  simp only [quad, X, Fin.sum_univ_four, pow_add, map_pow, Complex.conj_ofReal]

private lemma quad_mon {f : Fin 4 → Spec1} (hf : Plateau f)
    (z g : ℝ) (p : Powers) (t : Pack) (q : ℝ) :
    X z q ^ p.2 * quad (fun i => mon z g (child p t i) (f i) q) =
    sel (fun i => (child p t i).2) * mon z g (total p t) (f 0) q := by
  unfold mon
  rw [quad_mul, quad_X, quad_plateau hf]
  simp only [total, pow_add]
  ac_rfl

/-- Scaling between the ideal moment and `D g`. -/
def mu (F : Frame) (g : ℝ) (i : Fin 4) : ℂ :=
  Complex.I * F.hIn / F.HIn i / g

/-- Idealized pulse. (First apply `decode` to make the slots.)
No detuning. -/
def ideal (F : Frame) (g : ℝ) (p : Powers) (f : Fin 4 → Spec1) (q : ℝ) : ℂ :=
  F.X q ^ p.2 * quad fun i => mu F g i ^ p.1 i * D g (p.1 i) (f i) q

def charge (z g : ℝ) (F : Frame) (p : Powers) (t : Pack) : ℂ :=
  ((z : ℂ) / F.span) ^ p.2 *
    quad (fun i => mu F g i ^ p.1 i * entry z g (p.1 i) (t i)) *
    sel (fun i => (child p t i).2)

def score (c : Fin 4 → Key → ℂ) (t : Pack) : ℂ :=
  quad (fun i => c i (t i).1)

def bucket (J : ℕ) (p : Powers) (r : Key) : Finset Pack :=
  (packs J p).filter fun t => total p t = r

/-- The coefficient of a final differential monomial. -/
def weight (J : ℕ) (z g : ℝ) (F : Frame) (c : Fin 4 → Key → ℂ) (p : Powers) (r : Key) : ℂ :=
  ∑ t ∈ bucket J p r, charge z g F p t * score c t

private lemma ideal_decode_aux
    (J : ℕ) {z : ℝ} (hz : z ≠ 0) (g : ℝ) (F : Frame) (c : Fin 4 → Key → ℂ)
    (p : Powers) {f : Fin 4 → Spec1} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hp : Plateau f) (q : ℝ) :
    ideal F g p (fun i => decode J z g (c i) (f i)) q =
    ∑ t ∈ packs J p, charge z g F p t * score c t * mon z g (total p t) (f 0) q := by
  have xx : F.X q = (z : ℂ) / F.span * X z q := by
    unfold X Frame.X
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul, div_mul_eq_mul_div,
      mul_comm z, div_mul_cancel₀ _ hz]
  simp only [ideal, D_decode _ _ _ _ _ (hf _), Finset.mul_sum]
  rw [quad_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [xx, mul_pow, quad_mul, quad_mul, quad_mul]
  have key := quad_mon hp z g p t q
  unfold child at key
  unfold charge score child
  rw [quad_mul]
  -- move selector
  rw [mul_right_comm _ (sel _), mul_assoc _ (sel _), ← key]
  ac_rfl

def keys (J N : ℕ) : Finset Key :=
  insert 0 ((powers N).biUnion fun p => (packs J p).image (total p))

lemma zero_mem_keys (J N : ℕ) : 0 ∈ keys J N :=
  Finset.mem_insert_self ..

lemma ideal_decode
    (J : ℕ) {z : ℝ} (hz : z ≠ 0) (g : ℝ) (F : Frame) (c : Fin 4 → Key → ℂ)
    {N : ℕ} {p : Powers} (hp : p ∈ powers N)
    {f : Fin 4 → Spec1} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hf' : Plateau f) :
    ideal F g p (fun i => decode J z g (c i) (f i)) =
    ∑ r ∈ keys J N, weight J z g F c p r • mon z g r (f 0) := by
  have maps (t) (ht : t ∈ packs J p) : total p t ∈ keys J N :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ ht⟩)
  funext q
  rw [ideal_decode_aux J hz g F c p hf hf', ← Finset.sum_fiberwise_of_maps_to maps,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, weight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_filter.mp ht).2]

/-! ### At leading order -/

/-- Null-powers coefficient. -/
def impulse (u : ℂ) (r : Key) : ℂ := if r = 0 then u else 0

private lemma zero_mem_packs {J : ℕ} (hJ : 0 < J) : 0 ∈ packs J 0 := by
  simp [packs, splits, box, hJ]

lemma charge_zero (z g : ℝ) (F : Frame) : charge z g F 0 0 = 1 := by
  simp [charge, quad, sel, child, nextKey, entry]

lemma weight_zero_impulse {J : ℕ} (hJ : 0 < J) (z g : ℝ) (F : Frame)
    (u : Fin 4 → ℂ) (r : Key) :
    weight J z g F (fun i => impulse (u i)) 0 r = impulse (quad u) r := by
  rw [weight, bucket, Finset.sum_filter, Finset.sum_eq_single_of_mem _ (zero_mem_packs hJ)]
  · have : total 0 0 = 0 := rfl
    rw [this, charge_zero, one_mul]
    simp only [score, impulse, Pi.zero_apply, Prod.fst_zero, ite_true, eq_comm]
  · intro t ht htz
    have : ∃ i, (t i).1 ≠ 0 := by
      by_contra! hall
      refine htz (funext fun i => Prod.ext (hall i) ?_)
      have h : t i ∈ splits J 0 := Fintype.mem_piFinset.mp ht i
      exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_product.mp h).2))
    obtain ⟨i, hi⟩ := this
    have : score (fun i => impulse (u i)) t = 0 :=
      quad_zero (i := i) (show impulse (u i) (t i).1 = 0 from ite_eq_right hi)
    rw [this, mul_zero, ite_self]

/-! ## Regrouped instruction -/

section

open Ultra
variable [UIdx]

abbrev Slots := Input → Fin 4 → Key → ℂ

/-- Stroke table at one output channel (the argument `m` is also only there). -/
def tally (J : ℕ) (z g : ℝ) (F : Frame)
    (m : Input → Powers → Mask) (c : Slots) (r : Key) : Mask :=
  ∑ a ∈ inputs, ∑ p ∈ powers order, weight J z g F (c a) p r • m a p

lemma tally_syn (J : ℕ) {z : ℝ} (hz : z ≠ 0) (g : ℝ) (F : Frame)
    (m : Input → Powers → Mask) (c : Slots)
    {f : Fin 4 → Spec1} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hp : Plateau f) (u : ℝ) :
    ∑ r ∈ keys J order, (tally J z g F m c r).1 (u / F.H) * syn F.h (mon z g r (f 0)) u =
    ∑ a ∈ inputs, ∑ p ∈ powers order, (m a p).1 (u / F.H) *
      syn F.h (ideal F g p (fun i => decode J z g (c a i) (f i))) u := by
  simp only [tally, Prod.fst_sum, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp' => ?_
  rw [ideal_decode J hz g F (c a) hp' hf hp, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_comm ((m a p).1 _) (weight ..)]
  rfl

lemma tally_lead {J : ℕ} (hJ : 0 < J) (z g : ℝ) (F : Frame)
    {u : Input → Fin 4 → ℂ} {v : Input → ℂ}
    (hu : ∑ a ∈ inputs, v a * quad (u a) = 1) (x : ℂ) (b : Mask) (r : Key) :
    tally J z g F (fun a p => if p = 0 then (v a * x) • b else 0)
        (fun a i => impulse (u a i)) r = impulse x r • b := by
  conv_rhs => rw [← one_mul (impulse ..), ← hu, Finset.sum_mul, Finset.sum_smul]
  simp only [tally]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem 0 (mem_powers.mpr (by simp [deg]))]
  · rw [weight_zero_impulse hJ, ite_eq_left rfl, smul_smul]
    congr 1
    unfold impulse
    split
    · ac_rfl
    · rw [zero_mul, mul_zero]
  · intro p _ h
    rw [ite_eq_right h, smul_zero]

end

attribute [irreducible] weight tally

/-! ## Action on temporal waveforms

Now take one final monomial, and synthesize. This amounts to an
operator on the *temporal* waveform.
-/

def step (h z : ℝ) : ℂ :=
  -Complex.I * h / z

def lag (h g u : ℝ) : ℂ :=
  -Complex.I * g / h * u

def demod (h z g : ℝ) (r : Key) (T : Spec1) (u : ℝ) : ℂ :=
  cis (u / h) * D (step h z) r.1
    (fun u => lag h g u ^ r.2 * (cis (-(u/h)) * T u)) u

lemma lag_smooth (h g : ℝ) : ContDiff ℝ ∞ (lag h g) :=
  contDiff_const.mul Complex.ofRealCLM.contDiff

lemma demod_smul (h z g : ℝ) (r : Key) (c : ℂ) (T : Spec1) (u : ℝ) :
    demod h z g r (fun u => c * T u) u = c * demod h z g r T u := by
  unfold demod
  simp only [mul_left_comm _ c]
  rw [D_const_mul, mul_left_comm]

lemma demod_sum (h z g : ℝ) (r : Key) {I : Type*} {s : Finset I} {T : I → Spec1}
    (hT : ∀ i ∈ s, ContDiff ℝ ∞ (T i)) (u : ℝ) :
    demod h z g r (fun u => ∑ i ∈ s, T i u) u = ∑ i ∈ s, demod h z g r (T i) u := by
  simp only [demod, Finset.mul_sum]
  rw [D_sum, Finset.mul_sum]
  exact fun i hi => ((lag_smooth _ _).pow _).mul
    ((Micro.contDiff_cis.comp (contDiff_id.div_const h).neg).mul (hT i hi))

section
open MeasureTheory
variable {f : Spec1}

lemma D_compact (g : ℂ) (n : ℕ) (hc : HasCompactSupport f) :
    HasCompactSupport (D g n f) :=
  (compact_iteratedDeriv hc n).mul_left

lemma syn_D (h g : ℝ) (n : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : ℝ) :
    syn h (D g n f) u = lag h g u ^ n * syn h f u := by
  change syn h ((g : ℂ) ^ n • iteratedDeriv n f) u = _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, syn_iteratedDeriv hf _ le_top, ← mul_assoc,
    ← mul_pow, lag]
  · have e : (g : ℂ) * (-Complex.I * u / h) = -Complex.I * g / h * u := by
      simp only [div_eq_mul_inv]
      ac_rfl
    rw [e]
  · exact fun i _ =>
      (hf.continuous_iteratedDeriv i (WithTop.coe_le_coe.mpr le_top))
        |>.integrable_of_hasCompactSupport (compact_iteratedDeriv hc i)

private lemma shift_syn (h : ℝ) (hf : Integrable f) :
    (fun u => cis (-(u/h)) * syn h f u) = syn h (fun q => f (q+1)) := by
  funext u
  rw [syn_apply h hf, syn_apply h (hf.comp_add_right 1),
    ← integral_add_right_eq_self (fun q => cis (q*u/h) * f q) 1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  beta_reduce
  rw [← mul_assoc, ← Micro.cis_add, add_mul, one_mul, add_div, add_left_comm, neg_add_cancel,
    add_zero]

private lemma step_mul {h : ℝ} (hh : h ≠ 0) (z : ℝ) :
    step h z * (Complex.I / h) = (z : ℂ)⁻¹ := by
  rw [step, div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hh),
    neg_mul, Complex.I_mul_I, neg_neg, one_div]

lemma syn_X {h : ℝ} (hh : h ≠ 0) (z : ℝ) (n : ℕ)
    (hf : Continuous f) (hc : HasCompactSupport f) (u : ℝ) :
    syn h (fun q => X z q ^ n * f q) u =
      cis (u/h) * D (step h z) n (fun u => cis (-(u/h)) * syn h f u) u := by
  have hi := hf.integrable_of_hasCompactSupport hc (μ := volume)
  have hi' : Integrable (fun q => X z q ^ n * f q) :=
    (((X_smooth z).continuous.pow _).mul hf).integrable_of_hasCompactSupport hc.mul_left
  have hr : Rapid (fun q => f (q+1)) :=
    Rapid.compact (hf.comp (continuous_id.add continuous_const))
      (hc.comp_homeomorph (Homeomorph.addRight 1))
  apply mul_left_cancel₀ (Micro.cis_ne_zero (-(u/h)))
  rw [← mul_assoc, Micro.cis_neg_mul, one_mul, congrFun (shift_syn h hi') u,
    shift_syn h hi, D,
    iteratedDeriv_syn (N := ⊤) (fun k _ => (hr.weight k).integrable) h le_top,
    Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow, step_mul hh]
  have e : (fun q => X z (q+1) ^ n * f (q+1)) =
      (z : ℂ)⁻¹ ^ n • (fun q : ℝ => (q : ℂ) ^ n * f (q+1)) := by
    funext q
    rw [X, add_sub_cancel_right, Complex.ofReal_div, div_eq_mul_inv, mul_comm (q : ℂ),
      mul_pow, mul_assoc]
    rfl
  rw [e, map_smul, Pi.smul_apply, smul_eq_mul]

lemma syn_mon {h : ℝ} (hh : h ≠ 0) (z g : ℝ) (r : Key)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    syn h (mon z g r f) = demod h z g r (syn h f) := by
  funext u
  unfold mon demod
  rw [syn_X hh z _ (D_smooth _ _ hf).continuous (D_compact _ _ hc)]
  simp only [syn_D h g _ hf hc, mul_left_comm (cis _) (lag h g _ ^ _)]

end

/-! ## Temporal signatures

A row, after the operator, is still a row, with the scalar temporal
tag acted on linearly by a signature. This is polynomial (in
particular in the frequency detuning). Its dependence on a possibly
huge attenuation power is entirely through falling factorials.
-/

def row (h R : ℝ) (w : ℕ) (t : Spec1) (u : ℝ) : ℂ :=
  cis (R * u / h) * (u : ℂ) ^ w * t u

lemma row_smooth (h R : ℝ) (w : ℕ) {t : Spec1} (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (row h R w t) :=
  ((Micro.contDiff_cis.comp
    ((contDiff_const.mul contDiff_id).div_const h)).mul
    (Complex.ofRealCLM.contDiff.pow _)).mul ht

/-- Signature. Inputs:
* lag value `s`
* lag step `v`
* detuning `θ`
* pole `e` (dummy if attenuation power zero)
* derivative ratio `b`
* scaled tag jet `z`.
-/
def sig (r : Key) (w : ℕ) (s v θ e b : ℂ) (z : ℕ → ℂ) : ℂ :=
  conv (fun k => v ^ k * r.2.descFactorial k * s ^ (r.2-k))
    (conv (fun k => θ ^ k)
      (conv (fun k => e ^ k * w.descFactorial k)
        (fun k => b ^ k * z k))) r.1

lemma conv_zero (a b : ℕ → ℂ) : conv a b 0 = a 0 * b 0 := by simp [conv]

lemma sig_null (w : ℕ) (s v θ e b : ℂ) (z : ℕ → ℂ) :
    sig 0 w s v θ e b z = z 0 := by
  simp [sig, conv_zero]

lemma sig_zero (r : Key) (w : ℕ) (s v θ e b : ℂ) :
    sig r w s v θ e b (fun _ => 0) = 0 := by
  have c (a : ℕ → ℂ) (n) : conv a (fun _ => 0) n = 0 := by simp [conv]
  have c' (a : ℕ → ℂ) := funext (c a)
  simp only [sig, mul_zero, c']

private def HasD (g : ℂ) (x : ℝ) (f : Spec1) (c : ℂ) (b : ℕ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ n, D g n f x = c * b n

private lemma HasD.mul {g : ℂ} {x : ℝ} {f f' : Spec1} {c c' : ℂ} {b b' : ℕ → ℂ}
    (h : HasD g x f c b) (h' : HasD g x f' c' b') :
    HasD g x (fun y => f y * f' y) (c*c') (conv b b') := by
  refine ⟨h.1.mul h'.1, fun n => ?_⟩
  rw [D_mul _ _ h.1 h'.1, conv, conv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [h.2, h'.2]
  ac_rfl

lemma D_cis {φ : ℝ → ℝ} {a : ℝ} (hφ : ∀ x, HasDerivAt φ a x)
    (g : ℂ) (n : ℕ) (x : ℝ) :
    D g n (fun x => cis (φ x)) x = cis (φ x) * (g * (a * Complex.I))^n := by
  have : iteratedDeriv n (fun x => cis (φ x)) =
      fun x => ((a : ℂ) * Complex.I)^n * cis (φ x) := by
    induction n with
    | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext y
      refine (((Micro.hasDerivAt_cis _).scomp y (hφ y)).const_mul _).deriv.trans ?_
      rw [Complex.real_smul, pow_succ, mul_assoc, mul_assoc]
  rw [D, this, ← mul_assoc, ← mul_pow, mul_comm]

section

variable {h : ℝ} (hh : h ≠ 0) (z : ℝ)
include hh

private lemma cis_hasD (R u : ℝ) :
    HasD (step h z) u (fun x => cis ((R-1)*x/h)) (cis ((R-1)*u/h))
      (fun k => X z R ^ k) := by
  refine ⟨Micro.contDiff_cis.comp ((contDiff_const.mul contDiff_id).div_const h),
    fun n => ?_⟩
  rw [D_cis (fun x => ((hasDerivAt_id' x).const_mul (R-1)).div_const h), mul_one]
  suffices step h z * (↑((R-1)/h) * Complex.I) = X z R by rw [this]
  rw [Complex.ofReal_div, mul_comm _ Complex.I, mul_div_assoc', mul_comm Complex.I,
    mul_div_assoc, mul_left_comm, step_mul hh, X, Complex.ofReal_div, div_eq_mul_inv]

private lemma lag_hasD (g u : ℝ) (m : ℕ) :
    HasD (step h z) u (fun x => lag h g x ^ m) 1
      (fun k => (-(g : ℂ)/z)^k * m.descFactorial k * lag h g u ^ (m-k)) := by
  refine ⟨(lag_smooth h g).pow m, fun n => ?_⟩
  have dl (x) : HasDerivAt (lag h g) (-Complex.I * g / h) x := by
    have hx := (hasDerivAt_id' x).ofReal_comp.const_mul (-Complex.I * g / h)
    rw [Complex.ofReal_one, mul_one] at hx
    exact hx
  rw [D_affine_pow _ _ dl, one_mul, mul_comm (-Complex.I) (g : ℂ), mul_neg, neg_div,
    mul_neg, mul_div_assoc, mul_left_comm, step_mul hh, neg_div, div_eq_mul_inv]

end

private lemma pow_hasD (w : ℕ) (g : ℂ) (u : ℝ) (e : ℂ)
    (h : w = 0 ∨ u ≠ 0 ∧ e = g/u) :
    HasD g u (fun x => (x : ℂ)^w) ((u : ℂ)^w) (fun k => e^k * w.descFactorial k) := by
  refine ⟨Complex.ofRealCLM.contDiff.pow w, fun k => ?_⟩
  rw [D_affine_pow _ _ (fun x => (hasDerivAt_id' x).ofReal_comp),
    Complex.ofReal_one, mul_one]
  beta_reduce
  rcases le_or_gt k w with hkw|hkw
  · rcases h with rfl|⟨hu, rfl⟩
    · simp [Nat.eq_zero_of_le_zero hkw]
    · rw [div_pow, div_eq_mul_inv, pow_sub₀ _ (Complex.ofReal_ne_zero.mpr hu) hkw]
      rw [mul_left_comm _ ((u : ℂ)^w), mul_right_comm]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkw, Nat.cast_zero,
      mul_zero, mul_zero, zero_mul, mul_zero]

lemma demod_row {h d : ℝ} (hh : h ≠ 0) (hd : d ≠ 0) (z g : ℝ) (r : Key)
    (R : ℝ) (w : ℕ) {t : Spec1} (ht : ContDiff ℝ ∞ t) (u : ℝ) (e : ℂ)
    (he : (w = 0 ∨ u ≠ 0 ∧ e = step h z / u) ∨ (t =ᶠ[𝓝 u] fun _ => 0)) :
    demod h z g r (row h R w t) u =
    cis (R*u/h) * (u : ℂ)^w *
      sig r w (lag h g u) (-(g : ℂ)/z) (X z R) e (step h z / d)
        (fun k => D d k t u) := by
  rcases he with he|ht0
  · have add_phase (x : ℝ) : cis (-(x/h)) * cis (R*x/h) = cis ((R-1)*x/h) := by
      rw [← Micro.cis_add, sub_mul, one_mul, sub_div, sub_eq_add_neg, add_comm]
    have tag : HasD (step h z) u t 1 (fun k => (step h z / d)^k * D d k t u) := by
      refine ⟨ht, fun n => ?_⟩
      simp only [D, one_mul]
      rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd)]
    have result := (lag_hasD hh z g u r.2).mul
      ((cis_hasD hh z R u).mul ((pow_hasD w _ u e he).mul tag))
    have row_eq (x : ℝ) : cis (-(x/h)) * row h R w t x =
        cis ((R-1)*x/h) * ((x : ℂ)^w * t x) := by
      rw [row, ← add_phase]; simp only [mul_assoc]
    simp only [demod, row_eq]
    rw [result.2, one_mul, mul_one, ← add_phase,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, Micro.cis_mul_neg, one_mul]
    rfl
  · have jet : (fun k => D d k t u) = fun _ => 0 :=
      funext fun _ => (D_const_of_germ _ _ ht0).trans (ite_self _)
    rw [jet, sig_zero, mul_zero, demod]
    have c : (fun x => lag h g x ^ r.2 * (cis (-(x/h)) * row h R w t x)) =ᶠ[𝓝 u] fun _ => 0 :=
      ht0.mono fun x hx => by dsimp [row]; rw [hx, mul_zero, mul_zero, mul_zero]
    rw [D_const_of_germ _ _ c, ite_self, mul_zero]

attribute [irreducible] sig

end

/-!
# Costs through stroke regrouping

Cr3–4. Estimates/reader/execution aspects of the recoding, for
abstract instructions and codec.
-/

open scoped Ultra.UPar

open Spec Ultra Param Feas
open scoped ComplexConjugate

/-! ## Early sets -/

lemma cpStd : Std 1242 cpOrder := by upar

lemma orderStd : Std 1242 order := by upar

lemma channelsStd : Std 1242 channels := by unfold channels; ustd [orderStd]

lemma inputsStd : Std 1242 inputs := by unfold inputs; ustd [channelsStd]

lemma powersStd : Std 1242 (powers order) := orderStd.map powers

lemma keysStd : Std 1242 (keys cpOrder order) :=
  cpStd.map₂ orderStd keys

lemma boxStd : Std 1242 (box cpOrder) := cpStd.map box

lemma bucketStd {p : Hy Powers} {r : Hy Key} (hp : Std 1242 p) (hr : Std 1242 r) :
    Std 1242 (bucket cpOrder p r) := by ustd [cpStd, hp, hr]

lemma fin_std {l : ℕ} {I : Type} {s : Hy (Finset I)} (hs : Std l s)
    {x : Hy I} (hx : Ev (x ∈ s)) : Std l x :=
  (hs.map (fun s => (s : Set I))).of_mem_finite (.of_forall (Finset.finite_toSet _)) hx

lemma bucket_box {p : Hy Powers} {r : Hy Key} {t : Hy Pack}
    (ht : Ev (t ∈ bucket cpOrder p r)) (i : Fin 4) : Ev ((t i).1 ∈ box cpOrder) :=
  ht.mono fun h => (Finset.mem_product.mp
    (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h).1 i)).1

/-! ## Costs -/

section
variable [Scale]

lemma cost_quad {v : Hy (Fin 4 → ℂ)} (hv : ∀ i : Fin 4, Cost 0 (v i)) :
    Cost 0 (quad v) :=
  (((hv 0).mul_right (hv 1)).mul_right (hv 2).conj).mul_right (hv 3).conj

structure Close (b : Hy ℝ) (x y : Hy ℂ) : Prop where
  left : Cost 0 x
  right : Cost 0 y
  gap : Cost b (x-y)

namespace Close

variable {b : Hy ℝ} {x x' y y' : Hy ℂ}

lemma refl (hx : Cost 0 x) : Close b x x :=
  ⟨hx, hx, Cost.diff_of_eq (.of_forall rfl)⟩

lemma mul (hx : Close b x x') (hy : Close b y y') :
    Close b (x*y) (x'*y') :=
  ⟨hx.left.mul_right hy.left, hx.right.mul_right hy.right,
    hx.left.mul_diff hy.right hx.gap hy.gap⟩

lemma «conj» (hx : Close b x x') : Close b (conj x) (conj x') :=
  ⟨hx.left.conj, hx.right.conj, hx.gap.conj.congr (.of_forall (map_sub ..))⟩

lemma quad {v w : Hy (Fin 4 → ℂ)} (h : ∀ i : Fin 4, Close b (v i) (w i)) :
    Close b (quad v) (quad w) :=
  (((h 0).mul (h 1)).mul (h 2).conj).mul (h 3).conj

lemma sum {I : Type} {s : Hy (Finset I)} (hs : Std YY s) {x y : Hy (I → ℂ)}
    (h : ∀ i : Hy I, Ev (i ∈ s) → Close b (x i) (y i)) :
    Close b (∑ i ∈ s, x i) (∑ i ∈ s, y i) :=
  ⟨Cost.sum hs (fun i hi => (h i hi).left),
    Cost.sum hs (fun i hi => (h i hi).right),
    Cost.sum_diff hs (fun i hi => (h i hi).gap)⟩

end Close

structure Ratios (z g : Hy ℝ) (F : Hy Frame) : Prop where
  diff : Cost 0 ((g : ℂ)/z)
  span : Cost 0 ((z : ℂ)/F.span)
  mu (i : Fin 4) : Cost 0 (mu F g i)

namespace Ratios

variable {z g : Hy ℝ} {F : Hy Frame} (h : Ratios z g F) {p : Hy Powers}
include h

lemma charge {t : Hy Pack} (hp : Std YY p) (ht : Std YY t) :
    Cost 0 (charge z g F p t) := by
  refine Cost.mul_right (Cost.mul_right ?_ (cost_quad fun i => ?_)) ?_
  · exact h.span.pow_zero_cost (hp.map Prod.snd)
  · refine ((h.mu i).pow_zero_cost (hp.map fun p => p.1 i)).mul_right ?_
    unfold entry
    refine Cost.mul_right (Cost.mul_right (.std ?_) (h.diff.pow_zero_cost ?_)) (.std ?_)
    · ustd [hp, ht]
    · ustd [ht]
    · ustd [ht]
  · exact .std (by ustd [hp, ht])

lemma weight_close (hp : Std 1242 p) {b : Hy ℝ} {c d : Hy (Fin 4 → Key → ℂ)}
    (hc : ∀ (i : Fin 4) (s : Hy Key), Ev (s ∈ box cpOrder) → Close b (c i s) (d i s))
    {r : Hy Key} (hr : Std 1242 r) :
    Close b (weight cpOrder z g F c p r) (weight cpOrder z g F d p r) := by
  have hs := (bucketStd hp hr).mono (show 1242 ≤ YY by decide)
  unfold weight
  refine Close.sum hs fun t ht => ?_
  exact (Close.refl (h.charge (hp.mono (by decide)) (fin_std hs ht))).mul
    (Close.quad fun i => hc i _ (bucket_box ht i))

omit h in
private lemma shell_sum [Shell.Laws] {I : Type} {s : Hy (Finset I)}
    (hs : Std YY s) {k : Hy ℕ} {a : Hy ℝ} {m : Hy (I → Mask)}
    (hm : ∀ i : Hy I, Ev (i ∈ s) → Shell k a (m i)) :
    Shell k a (∑ i ∈ s, m i) :=
  Shell.sum (Cost.std (hs.map (fun s => (s.card : ℝ)))).real_one hm

lemma shell [Shell.Laws] {k : Hy ℕ} {a : Hy ℝ}
    {m : Hy (Input → Powers → Mask)} {c : Hy Slots}
    (hm : ∀ j : Hy Input, Ev (j ∈ inputs) →
      ∀ p : Hy Powers, Ev (p ∈ powers order) → Shell k a (m j p))
    (hc : ∀ j : Hy Input, Ev (j ∈ inputs) →
      ∀ (i : Fin 4) (s : Hy Key), Ev (s ∈ box cpOrder) → Cost 0 (c j i s))
    {r : Hy Key} (hr : Std 1242 r) :
    Shell k a (tally cpOrder z g F m c r) := by
  unfold tally
  refine shell_sum std_inputs fun j hj => shell_sum std_powers fun p hp => ?_
  refine (hm j hj p hp).smul₀ (Cost.bound_one ?_)
  exact (h.weight_close (b := 0) (fin_std powersStd hp)
    (fun i s hs => Close.refl (hc j hj i s hs)) hr).left

/-- Sensitivity after applying a linear observation of masks.
Reference mask values at cost `a`, perturbed through `a+b`.
Decoder coefficients perturbed through `b`. -/
lemma stable [Fact Scale.Ok] {a b : Hy ℝ} {L : Hy (Mask →ₗ[ℂ] ℂ)}
    {m m₀ : Hy (Input → Powers → Mask)} {c d : Hy Slots}
    (hm : ∀ j : Hy Input, Ev (j ∈ inputs) →
      ∀ p : Hy Powers, Ev (p ∈ powers order) →
        Cost a (L (m₀ j p)) ∧ Cost (a+b) (L (m j p) - L (m₀ j p)))
    (hc : ∀ j : Hy Input, Ev (j ∈ inputs) →
      ∀ (i : Fin 4) (s : Hy Key), Ev (s ∈ box cpOrder) → Close b (c j i s) (d j i s))
    {r : Hy Key} (hr : Std 1242 r) :
    Cost (a+b) (L (tally cpOrder z g F m c r) - L (tally cpOrder z g F m₀ d r)) := by
  simp only [tally, map_sum, map_smul, smul_eq_mul]
  refine Cost.sum_diff std_inputs fun j hj => Cost.sum_diff std_powers fun p hp => ?_
  have t := h.weight_close (fin_std powersStd hp) (hc j hj) hr
  obtain ⟨ref, pert⟩ := hm j hj p hp
  refine ((t.left.mul_left pert).add (ref.mul t.gap)).congr (.of_forall ?_)
  intro
  rw [mul_sub, mul_comm (L _) (_ - _), sub_mul, sub_add_sub_cancel]

end Ratios
end

/-! ## Reader -/

lemma apoly_quad {v : Hy (ℝ → Fin 4 → ℂ)} (hv : ∀ i : Fin 4, APoly (fun t => v t i)) :
    APoly (fun t => quad (v t)) :=
  (((hv 0).mul (hv 1)).mul (hv 2).conj).mul (hv 3).conj

lemma apoly_tally (z g : Hy ℝ) (F : Hy Frame)
    {m : Hy (ℝ → Input → Powers → Mask)} {c : Hy (ℝ → Slots)}
    (hm : ∀ j : Hy Input, Ev (j ∈ inputs) →
      ∀ p : Hy Powers, Ev (p ∈ powers order) → APoly (fun t => m t j p))
    (hc : ∀ j : Hy Input, Ev (j ∈ inputs) →
      ∀ (i : Fin 4) (s : Hy Key), Ev (s ∈ box cpOrder) → APoly (fun t => c t j i s))
    (r : Hy Key) :
    APoly (fun t => tally cpOrder z g F (m t) (c t) r) := by
  unfold tally
  refine APoly.sum fun j hj => APoly.sum fun p hp => APoly.smul ?_ (hm j hj p hp)
  unfold weight
  refine APoly.sum fun t ht => (APoly.const _).mul ?_
  unfold score
  exact apoly_quad fun i => hc j hj i _ (bucket_box ht i)

/-! ## Execution -/

section
variable [Session] {W : Work}

lemma comp_quad {v : Var (Fin 4 → ℂ)}
    (h : ∀ i : Fin 4, Comp (plan .low) W (v i)) : Comp (plan .low) W (quad v) :=
  (((h 0).mul_complex (h 1)).mul_complex (h 2).conj).mul_complex (h 3).conj

lemma comp_sum {I : Type} [Nonempty I] {s : Hy (Finset I)} (hs : Std 1242 s)
    {f : Var (I → ℂ)}
    (h : ∀ i : Hy I, Ev (i ∈ s) → Comp (plan .low) W (f i)) :
    Comp (plan .low) W (∑ i ∈ s, f i) :=
  Comp.sum_std s ((hs.map Finset.card).mono (show 1242 ≤ TicketLvl by decide)) f h

lemma comp_nat {n : Hy ℕ} (hn : Std YY n) :
    Comp (plan .low) W (id (n : ℂ)) := by
  simpa only [Complex.ofReal_natCast, id] using
    (Comp.nat_std (P := plan .low) (W := W) (hn.mono (show YY ≤ TicketLvl by decide))).ofReal

structure RatiosExec (W : Work) (z g : Var ℝ) (F : Var Frame) : Prop where
  diff : Comp (plan .low) W ((g : ℂ)/(z : ℂ))
  span : Comp (plan .low) W ((z : ℂ)/(F.span : ℂ))
  mu (i : Fin 4) : Comp (plan .low) W (mu F g i)

private lemma early : 1242 ≤ (plan .low).k :=
  show 1242 ≤ ReaderLvl from by decide

namespace RatiosExec

variable {z g : Var ℝ} {F : Var Frame} (h : RatiosExec W z g F) {p : Hy Powers}
include h

lemma charge (hp : Std 1242 p) {t : Hy Pack} (ht : Std 1242 t) :
    Comp (plan .low) W (charge z g F p t) := by
  have hp' := hp.mono (show 1242 ≤ YY by decide)
  have ht' := ht.mono (show 1242 ≤ YY by decide)
  unfold Stroke.charge
  refine Comp.mul_complex ((h.span.pow_std ((hp.map Prod.snd).mono early)).mul_complex
    (comp_quad fun i => ?_)) ?_
  · refine ((h.mu i).pow_std ((hp.map fun p => p.1 i).mono early)).mul_complex ?_
    unfold entry
    refine ((comp_nat ?_).mul_complex (h.diff.pow_std ?_)).mul_complex (comp_nat ?_)
    · ustd [hp', ht']
    · exact (ht.map fun t => (t i).2).mono early
    · ustd [ht']
  · refine comp_quad fun i => ?_
    let n : Hy ℕ := if i = 0 ∨ (child p t i).2 = 0 then 1 else 0
    have hn : Std YY n := by unfold n; ustd [hp', ht']
    simpa only [n, id, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_one, Nat.cast_zero]
      using comp_nat (W := W) hn

lemma weight (hp : Std 1242 p) {c : Var (Fin 4 → Key → ℂ)}
    (hc : ∀ (i : Fin 4) (s : Hy Key), Ev (s ∈ box cpOrder) →
      Comp (plan .low) W (c i s))
    {r : Hy Key} (hr : Std 1242 r) :
    Comp (plan .low) W (weight cpOrder z g F c p r) := by
  unfold Stroke.weight
  refine comp_sum (bucketStd hp hr) fun t ht => ?_
  exact (h.charge hp (fin_std (bucketStd hp hr) ht)).mul_complex
    (comp_quad fun i => hc i _ (bucket_box ht i))

omit h in
private lemma mask_sum {I : Type} [Nonempty I] {s : Hy (Finset I)} (hs : Std 1242 s)
    {m : Var (I → Mask)} (hm : ∀ i : Hy I, Ev (i ∈ s) → MaskExec .low W (m i)) :
    MaskExec .low W (∑ i ∈ s, m i) := by
  intro U e v hv hv'
  simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  exact ⟨comp_sum hs fun i hi => (hm i hi e v hv hv').1,
    comp_sum hs fun i hi => (hm i hi e v hv hv').2⟩

lemma tally {m : Var (Input → Powers → Mask)} {c : Var Slots}
    (hm : ∀ j : Hy Input, Ev (j ∈ inputs) →
      ∀ p : Hy Powers, Ev (p ∈ powers order) → MaskExec .low W (m j p))
    (hc : ∀ j : Hy Input, Ev (j ∈ inputs) →
      ∀ (i : Fin 4) (s : Hy Key), Ev (s ∈ box cpOrder) → Comp (plan .low) W (c j i s))
    {r : Hy Key} (hr : Std 1242 r) :
    MaskExec .low W (tally cpOrder z g F m c r) := by
  unfold Stroke.tally
  refine mask_sum inputsStd fun j hj => mask_sum powersStd fun p hp => ?_
  intro U e v hv hv'
  have a := (h.weight (fin_std powersStd hp) (hc j hj) hr).mono e
  have b := hm j hj p hp e v hv hv'
  exact ⟨a.mul_complex b.1, a.mul_complex b.2⟩

end RatiosExec
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Stroke
