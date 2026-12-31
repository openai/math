module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCompat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

-- internal

/-!
# Algebra on distribution coefficients

A toolkit for calculations on periodic distributions. Recall:

* pointwise multiplication of coefficients corresponds to convolution on
  the torus;
* `mulD` is convolution of coefficients, corresponding (when this makes
  sense) to pointwise multiplication on the torus;
* `conjD` and `pair` are complex conjugation and bilinear pairing in physical
  space.

Many operations make sense on bare coefficient families (`D d`). Here we pay
only for absolute convergence of products or triple products when necessary;
the conclusions are coefficient identities. For growth conditions, see
`Sob.Fourier.Dist`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open scoped ComplexConjugate

variable {d : ℕ} {R : Type*} [NormedField R] [NormedAlgebra R ℂ]

/-! ### Involution and first derivative -/

section
variable (u v : D d)

@[simp]
theorem conjD_conjD : conjD (conjD u) = u := by
  funext k; simp [conjD]

@[simp]
theorem conjD_zero : conjD (0 : D d) = 0 := by
  funext k; simp [conjD]

theorem conjD_add : conjD (u + v) = conjD u + conjD v := by
  funext k; simp [conjD]

theorem conjD_sub : conjD (u - v) = conjD u - conjD v := by
  funext k; simp [conjD]

theorem conjD_neg : conjD (-u) = -conjD u := by
  funext k; simp [conjD]

theorem conjD_smul (c : ℂ) (u : D d) : conjD (c • u) = conj c • conjD u := by
  funext k; simp [conjD]

theorem conjD_real_smul (c : ℝ) (u : D d) : conjD (c • u) = c • conjD u := by
  funext k; simp [conjD]

theorem conjD_mul : conjD (u * v) = conjD u * conjD v := by
  funext k; simp [conjD]

theorem conjD_mulD : conjD (mulD u v) = mulD (conjD u) (conjD v) := by
  funext k
  simp only [conjD, mulD, Complex.conj_tsum, map_mul]
  rw [← (Equiv.neg _).tsum_eq]
  apply tsum_congr; intro l
  rw [Equiv.neg_apply]
  rw [show -k - -l = -(k-l) by abel]

end

section
variable (i : Fin d) (u v : D d)

@[simp]
theorem dp_zero : dp i 0 = 0 := by
  funext k; simp [dp]

theorem dp_add : dp i (u+v) = dp i u + dp i v := by
  funext k; simp [dp, mul_add]

theorem dp_sub : dp i (u-v) = dp i u - dp i v := by
  funext k; simp [dp, mul_sub]

theorem dp_neg : dp i (-u) = - dp i u := by
  funext k; simp [dp]

theorem dp_smul (c : R) (u : D d) : dp i (c • u) = c • dp i u := by
  funext k; simp [dp]

theorem conjD_dp : conjD (dp i u) = dp i (conjD u) := by
  funext k; simp [dp, conjD]

theorem dp_mul : dp i (u*v) = dp i u * v := by
  funext k; simp [dp, mul_assoc]

theorem dp_mul' : dp i (u*v) = u * dp i v := by
  funext k; simp [dp, mul_left_comm]

theorem dp_sum {ι : Type*} (t : Finset ι) (w : ι → D d) :
    dp i (∑ j ∈ t, w j) = ∑ j ∈ t, dp i (w j) := by
  funext k; simp [dp, Finset.mul_sum]

end

theorem dp_comm (i j : Fin d) (u : D d) : dp i (dp j u) = dp j (dp i u) := by
  funext k; exact mul_left_comm _ _ _

/-! ### Higher derivatives

Here we have the explicit product formula `dps_apply` so we don't repeat e.g.
the additivity lemmas.
-/

@[simp]
theorem dps_nil (u : D d) : dps [] u = u := by
  rfl

theorem dps_cons (i : Fin d) (w : List (Fin d)) (u : D d) : dps (i::w) u = dp i (dps w u) := by
  rfl

@[simp]
theorem dps_zero (i : List (Fin d)) : dps i 0 = 0 := by
  induction i with
  | nil => rfl
  | cons i w ih => rw [dps_cons, ih, dp_zero]

theorem dps_append (w v : List (Fin d)) (u : D d) : dps (w++v) u = dps w (dps v u) := by
  exact List.foldr_append

theorem dps_apply (w : List (Fin d)) (u : D d) (k : Z d) :
    dps w u k = (w.map fun i => Complex.I * k i).prod * u k := by
  induction w with
  | nil => simp
  | cons i w ih => rw [dps_cons, dp, ih, List.map_cons, List.prod_cons, ← mul_assoc]

theorem dps_perm {w v : List (Fin d)} (h : w.Perm v) (u : D d) : dps w u = dps v u := by
  funext k
  rw [dps_apply, dps_apply, (h.map _).prod_eq]

theorem dps_dp (w : List (Fin d)) (i : Fin d) (u : D d) : dps w (dp i u) = dp i (dps w u) := by
  have h := dps_perm (List.perm_append_comm (l₁ := w) (l₂ := [i])) u
  rw [dps_append] at h
  exact h

theorem norm_dps_le (w : List (Fin d)) (u : D d) (k : Z d) :
    ‖dps w u k‖ ≤ wt k ^ w.length * ‖u k‖ := /-impl-/ by
  rw [dps_apply, norm_mul, ← pdsSymbol_lat]
  exact mul_le_mul_of_nonneg_right (norm_pdsSymbol_br ..) (norm_nonneg _)

theorem norm_dp_le (i : Fin d) (u : D d) (k : Z d) : ‖dp i u k‖ ≤ wt k * ‖u k‖ := by
  simpa only [dps_cons, dps_nil, List.length_singleton, pow_one] using norm_dps_le [i] u k

/-! ### Translations -/

@[simp]
theorem transD_zero (i : X d) : transD i 0 = 0 := by
  funext k; simp [transD]

@[simp]
theorem norm_transD (a : X d) (u : D d) (k : Z d) : ‖transD a u k‖ = ‖u k‖ := by
  simp [transD]

@[simp]
theorem transD_zero_left (u : D d) : transD 0 u = u := by
  funext k; simp [transD]

theorem transD_add_left (a b : X d) (u : D d) : transD (a+b) u = transD a (transD b u) := by
  funext k; simp [transD, wave_add, mul_assoc]

theorem dp_transD (i : Fin d) (a : X d) (u : D d) : dp i (transD a u) = transD a (dp i u) := by
  funext k; exact mul_left_comm _ _ _

variable {u v w : D d}

/-! ### Product compatibility -/

namespace Compat

theorem zero (u : D d) : Compat u 0 := by
  intro k; simp

theorem symm (h : Compat u v) : Compat v u := by
  intro k
  refine ((Equiv.subLeft k).summable_iff.mpr (h k)).congr fun l => ?_
  simp [mul_comm]

theorem pair (h : Compat u v) : Summable fun k => u k * v (-k) := by
  simpa using h 0

theorem mono (h : Compat u v) (hw : ∀ k, ‖w k‖ ≤ ‖v k‖) : Compat u w := by
  intro k
  refine (h k).norm.of_norm_bounded fun l => ?_
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hw _) (norm_nonneg _)

theorem neg (h : Compat u v) : Compat u (-v) := by
  exact h.mono fun _ => by simp

theorem smul (h : Compat u v) (c : R) : Compat u (c • v) := by
  intro k
  simpa using (h k).const_smul c

theorem add (hv : Compat u v) (hw : Compat u w) : Compat u (v+w) := by
  intro k
  simp only [Pi.add_apply, mul_add]
  exact (hv k).add (hw k)

theorem sub (hv : Compat u v) (hw : Compat u w) : Compat u (v-w) := by
  rw [sub_eq_add_neg]
  exact hv.add hw.neg

theorem sum {ι : Type*} (t : Finset ι) {v : ι → D d} (h : ∀ i ∈ t, Compat u (v i)) :
    Compat u (∑ i ∈ t, v i) := by
  exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) h

theorem conjD (h : Compat u v) : Compat (conjD u) (conjD v) := by
  intro k
  refine ((Equiv.neg _).summable_iff.mpr (h (-k))).norm.of_norm_bounded fun l => ?_
  simp only [Torus.conjD, Function.comp_apply, Equiv.neg_apply, norm_mul, Complex.norm_conj]
  rw [show -k - -l = -(k-l) by abel]

theorem trans (h : Compat u v) (a : X d) : Compat u (transD a v) := by
  exact h.mono fun _ => by simp

theorem of_finite (u : D d) (hv : (Function.support v).Finite) : Compat u v := by
  apply Compat.symm
  intro k
  refine summable_of_hasFiniteSupport (hv.subset fun l h => ?_)
  exact left_ne_zero_of_mul h

end Compat

/-! Compatibility of triples lets us rearrange triple sums; in particular
it is independent of the order of factors. -/

theorem Compat₃.swap (h : Compat₃ u v w) : Compat₃ v u w := by
  intro k
  refine ((Equiv.prodComm _ _).summable_iff.mpr (h k)).congr fun (i, j) => ?_
  change u j * v i * w (k-j-i) = _
  rw [show k-j-i = k-i-j by abel, mul_comm (u j)]

private def cycle3 (k : Z d) : Z d × Z d ≃ Z d × Z d where
  toFun p := (k-p.1-p.2, p.1)
  invFun p := (p.2, k-p.1-p.2)
  left_inv p := Prod.ext rfl (show k-(k-p.1-p.2)-p.1 = p.2 by abel)
  right_inv p := Prod.ext (show k-p.2-(k-p.1-p.2) = p.1 by abel) rfl

private def term3 (u v w : D d) (k : Z d) (p : Z d × Z d) : ℂ :=
  u p.1 * v p.2 * w (k-p.1-p.2)

private theorem term3_cycle (u v w : D d) (k : Z d) (p : Z d × Z d) :
    term3 u v w k (cycle3 k p) = term3 v w u k p := by
  simp only [term3, cycle3, Equiv.coe_fn_mk]
  rw [show k-(k-p.1-p.2)-p.1 = p.2 by abel]
  ring

theorem Compat₃.rotate (h : Compat₃ u v w) : Compat₃ v w u := by
  intro k
  exact ((cycle3 k).summable_iff.mpr (h k)).congr (term3_cycle u v w k)

theorem Compat₃.right (h : Compat₃ u v w) : Compat u (mulD v w) := by
  intro k
  simp only [mulD, ← tsum_mul_left, ← mul_assoc]
  exact (h k).prod

theorem Compat₃.left (h : Compat₃ u v w) : Compat (mulD u v) w :=
  h.rotate.rotate.right.symm

/-- To check absolute convergence in a triple product, form the right
product first, with absolute values in its convolution. -/
theorem Compat.compat₃ (h : Compat v w)
    (hu : Compat u (mulD (fun k => (‖v k‖ : ℂ)) (fun k => (‖w k‖ : ℂ)))) :
    Compat₃ u v w := /-impl-/ by
  intro k
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  constructor
  · intro i
    simpa only [mul_assoc] using ((h (k-i)).mul_left (u i)).norm
  · refine (hu k).norm.congr fun i => ?_
    simp only [norm_mul, mulD, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.norm_real,
      mul_assoc, tsum_mul_left]
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ => by positivity)]

/-! ### Multiplication -/

theorem mulD_comm (u v : D d) : mulD u v = mulD v u := by
  funext k
  rw [mulD, mulD, ← (Equiv.subLeft k).tsum_eq]
  simp [mul_comm]

@[simp]
theorem mulD_zero (u : D d) : mulD u 0 = 0 := by
  funext k; simp [mulD]

@[simp]
theorem zero_mulD (u : D d) : mulD 0 u = 0 := by
  funext k; simp [mulD]

theorem mulD_neg (u v : D d) : mulD u (-v) = -mulD u v := by
  funext k; simp [mulD, tsum_neg]

theorem neg_mulD (u v : D d) : mulD (-u) v = -mulD u v := by
  funext k; simp [mulD, tsum_neg]

theorem mulD_smul (u : D d) (c : R) (v : D d) : mulD u (c • v) = c • mulD u v := by
  funext k
  simp only [mulD, Pi.smul_apply, mul_smul_comm]
  simp only [Algebra.smul_def, tsum_mul_left]

theorem smul_mulD (c : R) (u v : D d) : mulD (c • u) v = c • mulD u v := by
  rw [mulD_comm, mulD_smul, mulD_comm]

theorem mulD_add (hv : Compat u v) (hw : Compat u w) :
    mulD u (v+w) = mulD u v + mulD u w := by
  funext k
  simp only [mulD, Pi.add_apply, mul_add]
  exact (hv k).tsum_add (hw k)

theorem add_mulD (hu : Compat u w) (hv : Compat v w) :
    mulD (u+v) w = mulD u w + mulD v w := by
  rw [mulD_comm, mulD_add hu.symm hv.symm, mulD_comm w, mulD_comm w]

theorem mulD_sub (hv : Compat u v) (hw : Compat u w) :
    mulD u (v-w) = mulD u v - mulD u w := by
  rw [sub_eq_add_neg, mulD_add hv hw.neg, mulD_neg, ← sub_eq_add_neg]

theorem sub_mulD (hu : Compat u w) (hv : Compat v w) :
    mulD (u-v) w = mulD u w - mulD v w := by
  rw [sub_eq_add_neg, add_mulD hu hv.symm.neg.symm, neg_mulD, ← sub_eq_add_neg]

theorem mulD_sum {ι : Type*} (t : Finset ι) {v : ι → D d} (h : ∀ i ∈ t, Compat u (v i)) :
    mulD u (∑ i ∈ t, v i) = ∑ i ∈ t, mulD u (v i) := /-impl-/
  map_sum_on (Compat u) _ Compat.add (Compat.zero _) mulD_add h

theorem sum_mulD {ι : Type*} (t : Finset ι) {u : ι → D d} (h : ∀ i ∈ t, Compat (u i) v) :
    mulD (∑ i ∈ t, u i) v = ∑ i ∈ t, mulD (u i) v := by
  rw [mulD_comm, mulD_sum t (fun i hi => (h i hi).symm)]
  exact Finset.sum_congr rfl fun _ _ => mulD_comm ..

theorem mulD_single (u : D d) (k : Z d) (z : ℂ) :
    mulD u (Pi.single k z) = fun l => u (l - k) * z := by
  rw [mulD_comm]
  funext l
  simp [mulD, Pi.single_apply, mul_comm]

private theorem mulD_twice (h : Compat₃ u v w) (k : Z d) :
    mulD u (mulD v w) k = ∑' p, term3 u v w k p := by
  simp only [mulD, ← tsum_mul_left, ← mul_assoc]
  exact (h k).tsum_prod.symm

theorem mulD_assoc (h : Compat₃ u v w) :
    mulD (mulD u v) w = mulD u (mulD v w) := by
  funext k
  rw [mulD_comm, mulD_twice h.rotate.rotate, mulD_twice h, ← (cycle3 k).tsum_eq]
  exact tsum_congr (term3_cycle w u v k)

theorem dp_mulD (i : Fin d) (hu : Compat (dp i u) v) (hv : Compat u (dp i v)) :
    dp i (mulD u v) = mulD (dp i u) v + mulD u (dp i v) := by
  funext k
  rw [dp, Pi.add_apply, mulD, mulD, mulD, ← tsum_mul_left, ← (hu k).tsum_add (hv k)]
  apply tsum_congr; intro l
  rw [dp, dp, Pi.sub_apply, Int.cast_sub]
  ring

theorem transD_mulD (a : X d) (u v : D d) :
    transD a (mulD u v) = mulD (transD a u) (transD a v) := /-impl-/ by
  funext k
  rw [transD, mulD, mulD, ← tsum_mul_left]
  apply tsum_congr; intro l
  have hw : wave (lat k) a = wave (lat l) a * wave (lat (k-l)) a := by
    rw [← wave_add_left, ← lat_add, add_sub_cancel]
  rw [transD, transD, hw]
  ring

/-! ### Pairing as zero-mode of product -/

theorem mulD_apply_zero (u v : D d) : mulD u v 0 = pair u v := by
  simp [mulD, pair]

theorem pair_comm (u v : D d) : pair u v = pair v u := by
  rw [← mulD_apply_zero, mulD_comm, mulD_apply_zero]

@[simp]
theorem pair_zero (u : D d) : pair u 0 = 0 := by
  rw [← mulD_apply_zero, mulD_zero]; simp

@[simp]
theorem zero_pair (u : D d) : pair 0 u = 0 := by
  rw [← mulD_apply_zero, zero_mulD]; simp

theorem pair_neg (u v : D d) : pair u (-v) = -pair u v := by
  rw [← mulD_apply_zero, mulD_neg]; simp [mulD_apply_zero]

theorem neg_pair (u v : D d) : pair (-u) v = -pair u v := by
  rw [← mulD_apply_zero, neg_mulD]; simp [mulD_apply_zero]

theorem pair_smul (u : D d) (c : R) (v : D d) : pair u (c • v) = c • pair u v := by
  rw [← mulD_apply_zero, mulD_smul]; simp [mulD_apply_zero]

theorem smul_pair (c : R) (u v : D d) : pair (c • u) v = c • pair u v := by
  rw [← mulD_apply_zero, smul_mulD]; simp [mulD_apply_zero]

theorem pair_add (hv : Compat u v) (hw : Compat u w) :
    pair u (v+w) = pair u v + pair u w := by
  rw [← mulD_apply_zero, mulD_add hv hw]; simp [mulD_apply_zero]

theorem add_pair (hu : Compat u w) (hv : Compat v w) :
    pair (u+v) w = pair u w + pair v w := by
  rw [← mulD_apply_zero, add_mulD hu hv]; simp [mulD_apply_zero]

theorem pair_sub (hv : Compat u v) (hw : Compat u w) :
    pair u (v-w) = pair u v - pair u w := by
  rw [← mulD_apply_zero, mulD_sub hv hw]; simp [mulD_apply_zero]

theorem sub_pair (hu : Compat u w) (hv : Compat v w) :
    pair (u-v) w = pair u w - pair v w := by
  rw [← mulD_apply_zero, sub_mulD hu hv]; simp [mulD_apply_zero]

theorem pair_sum {ι : Type*} (t : Finset ι) {v : ι → D d} (h : ∀ i ∈ t, Compat u (v i)) :
    pair u (∑ i ∈ t, v i) = ∑ i ∈ t, pair u (v i) := by
  rw [← mulD_apply_zero, mulD_sum t h]; simp [mulD_apply_zero]

theorem sum_pair {ι : Type*} (t : Finset ι) {u : ι → D d} (h : ∀ i ∈ t, Compat (u i) v) :
    pair (∑ i ∈ t, u i) v = ∑ i ∈ t, pair (u i) v := by
  rw [← mulD_apply_zero, sum_mulD t h]; simp [mulD_apply_zero]

theorem pair_single (u : D d) (k : Z d) (z : ℂ) :
    pair u (Pi.single k z) = u (-k) * z := by
  rw [← mulD_apply_zero, mulD_single]; simp

theorem pair_mulD (h : Compat₃ u v w) :
    pair (mulD u v) w = pair u (mulD v w) := by
  rw [← mulD_apply_zero, mulD_assoc h, mulD_apply_zero]

theorem conj_pair (u v : D d) : conj (pair u v) = pair (conjD u) (conjD v) := by
  rw [← mulD_apply_zero (conjD _), ← conjD_mulD]
  simp [conjD, mulD_apply_zero]

/-! Transposition of multipliers (including integration by parts). -/

theorem pair_mul_left (m u v : D d) :
    pair (m*u) v = pair u ((fun k => m (-k)) * v) := by
  simp [pair, mul_assoc, mul_left_comm]

theorem pair_dp (i : Fin d) (u v : D d) : pair (dp i u) v = -pair u (dp i v) := by
  change pair ((fun k => Complex.I * k i) * u) v = _
  rw [pair_mul_left, ← pair_neg]
  refine congrArg _ (funext fun k => ?_)
  simp [dp]

theorem pair_transD (a : X d) (u v : D d) : pair (transD a u) v = pair u (transD (-a) v) := by
  change pair ((fun k => wave (lat k) a) * u) v = _
  rw [pair_mul_left]
  refine congrArg _ (funext fun k => ?_)
  rw [transD, Pi.mul_apply, wave_neg, lat_neg]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
