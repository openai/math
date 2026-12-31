module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Time
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Taylor coefficients for the local calculus

In one variable, also with parameters. Includes:

* The product rule (`coeff_mul`) etc.
* Convenience lemmas for taking coefficients from the positive side.
* Smooth division with parameters, using the `Factor` law.
* Matrix and vector versions; also `dotM` calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal

set_option autoImplicit false

@[expose] public section

open Filter

variable {F E : Type} [Field F] [Field E] [Algebra F E]
  [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [Spots F E] [City F] [Laws F E]
  {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → F}
  {t : F} {α β : Type}

section Scalar
variable {f g : F → E}

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem niceAt.taylor (hf : niceAt f t) (n : ℕ) :
    niceAt (coeff n f) t := by
  unfold coeff
  simp only [div_eq_mul_inv]
  refine niceAt.mul ?_ (niceAt.const ((n.factorial : E)⁻¹))
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.diff

theorem coeff_congr (hf : niceAt f t) (he : f =ᶠ[hoodAt t] g) (n : ℕ) :
    coeff n f t = coeff n g t := by
  induction n generalizing f g with
  | zero => simpa only [coeff_zero] using (hoodAt_self (p := fun s => f s = g s) he)
  | succ n ih =>
    have hh : dot f =ᶠ[hoodAt t] dot g :=
      (hf.eventually.and (hoodAt_hoodAt he)).mono fun _ h => dot_congr h.1 h.2
    rw [coeff_succ, coeff_succ, ih hf.diff hh]

theorem coeff_add (hf : niceAt f t) (hg : niceAt g t) (n : ℕ) :
    coeff n (fun s => f s + g s) t = coeff n f t + coeff n g t := by
  induction n generalizing f g with
  | zero => simp only [coeff_zero]
  | succ n ih =>
    have he : dot (fun s => f s + g s) =ᶠ[hoodAt t] fun s => dot f s + dot g s :=
      (hf.eventually.and hg.eventually).mono fun _ h => dot_add h.1 h.2
    rw [coeff_succ, coeff_succ, coeff_succ,
        coeff_congr (hf.add hg).diff he, ih hf.diff hg.diff, add_div]

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem coeff_succ_const (n : ℕ) (c : E) :
    coeff (n+1) (fun _ => c) t = 0 := by
  induction n generalizing c with
  | zero => rw [coeff_one, dot_const]
  | succ n ih =>
    rw [coeff_succ, show dot (fun _ : F => c) = fun _ => 0 from funext fun _ => dot_const c,
        ih, zero_div]

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem coeff_const_zero (n : ℕ) :
    coeff n (fun _ => 0) t = (0 : E) := by
  cases n
  · rw [coeff_zero]
  · rw [coeff_succ_const]

theorem coeff_neg (hf : niceAt f t) (n : ℕ) :
    coeff n (fun s => -f s) t = -coeff n f t := by
  apply eq_neg_of_add_eq_zero_left
  rw [← coeff_add hf.neg hf]
  simp only [neg_add_cancel, coeff_const_zero]

theorem coeff_sub (hf : niceAt f t) (hg : niceAt g t) (n : ℕ) :
    coeff n (fun s => f s - g s) t = coeff n f t - coeff n g t := by
  simp only [sub_eq_add_neg]
  rw [coeff_add hf hg.neg, coeff_neg hg]

theorem coeff_sum {s : Finset α} {u : F → α → E}
    (h : ∀ i, niceAt (fun s => u s i) t) (n : ℕ) :
    coeff n (fun r => ∑ i ∈ s, u r i) t = ∑ i ∈ s, coeff n (fun r => u r i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, coeff_const_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [coeff_add (h a) (niceAt_sum h), ih]

omit [Streets F] [Spots F F] [City F] [Laws F E] in
theorem coeff_dot (n : ℕ) (f : F → E) (t : F) :
    coeff n (dot f) t = (n + 1 : E) * coeff (n+1) f t := by
  let := Algebra.charZero_of_charZero F E
  rw [coeff_succ, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero _)]

omit [City F] in
theorem dot_coeff (hf : niceAt f t) (n : ℕ) :
    dot (coeff n f) t = (n + 1 : E) * coeff (n+1) f t := by
  rw [← coeff_dot]
  have h : niceAt (dot^[n] f) t := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.diff
  unfold coeff
  simp only [div_eq_mul_inv]
  rw [dot_mul h (niceAt.const _), dot_const, mul_zero, add_zero,
      ← Function.iterate_succ_apply' dot n f, Function.iterate_succ_apply]

private theorem leibniz {R : Type} [CommSemiring R] (n : ℕ) (a : ℕ → ℕ → R) :
    (n + 1 : R) * ∑ p ∈ Finset.antidiagonal (n+1), a p.1 p.2 =
    (∑ p ∈ Finset.antidiagonal n, (p.1 + 1 : R) * a (p.1+1) p.2) +
    (∑ p ∈ Finset.antidiagonal n, (p.2 + 1 : R) * a p.1 (p.2+1)) := by
  calc
    _ = (∑ p ∈ Finset.antidiagonal (n+1), (p.1 : R) * a p.1 p.2) +
        (∑ p ∈ Finset.antidiagonal (n+1), (p.2 : R) * a p.1 p.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← add_mul, ← Nat.cast_add, Finset.mem_antidiagonal.mp hp, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      conv_lhs => rhs; rw [Finset.Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]

theorem coeff_mul (hf : niceAt f t) (hg : niceAt g t) (n : ℕ) :
    coeff n (fun s => f s * g s) t =
    ∑ p ∈ Finset.antidiagonal n, coeff p.1 f t * coeff p.2 g t := by
  let := Algebra.charZero_of_charZero F E
  induction n generalizing f g with
  | zero => simp [coeff_zero]
  | succ n ih =>
    have he : dot (fun s => f s * g s) =ᶠ[hoodAt t]
        fun s => dot f s * g s + f s * dot g s :=
      (hf.eventually.and hg.eventually).mono fun _ h => dot_mul h.1 h.2
    apply mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := E) n)
    rw [← coeff_dot, coeff_congr (hf.mul hg).diff he,
        coeff_add (hf.diff.mul hg) (hf.mul hg.diff),
        ih hf.diff hg, ih hf hg.diff,
        leibniz n (fun i j => coeff i f t * coeff j g t)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun p _ => ?_) (Finset.sum_congr rfl fun p _ => ?_)
    · rw [coeff_dot, mul_assoc]
    · rw [coeff_dot, mul_left_comm]

theorem coeff_const_mul (a : E) (hf : niceAt f t) (n : ℕ) :
    coeff n (fun s => a * f s) t = a * coeff n f t := by
  cases n
  · rw [coeff_zero, coeff_zero]
  · rw [coeff_mul (niceAt.const _) hf, Finset.Nat.sum_antidiagonal_succ]
    simp only [coeff_succ_const, zero_mul, Finset.sum_const_zero, add_zero, coeff_zero]

theorem coeff_mul_const (hf : niceAt f t) (a : E) (n : ℕ) :
    coeff n (fun s => f s * a) t = coeff n f t * a := by
  simpa only [mul_comm a] using coeff_const_mul a hf n

theorem coeff_const_smul (a : F) (hf : niceAt f t) (n : ℕ) :
    coeff n (fun s => a • f s) t = a • coeff n f t := by
  simp only [Algebra.smul_def]
  exact coeff_const_mul _ hf n

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem niceAt.map {f : F → F} (hf : niceAt f t) :
    niceAt (fun s => algebraMap F E (f s)) t :=
  nice_map hf.toNice

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem dot_map {f : F → F} (hf : niceAt f t) :
    dot (fun s => algebraMap F E (f s)) t = algebraMap F E (dot f t) :=
  D_map hf.toNice ()

variable [Laws F F]

theorem coeff_map {f : F → F} (hf : niceAt f t) (n : ℕ) :
    coeff n (fun s => algebraMap F E (f s)) t = algebraMap F E (coeff n f t) := by
  induction n generalizing f with
  | zero => rw [coeff_zero, coeff_zero]
  | succ n ih =>
    have he : dot (fun s => algebraMap F E (f s)) =ᶠ[hoodAt t]
        fun s => algebraMap F E (dot f s) :=
      hf.eventually.mono fun _ h => dot_map h
    rw [coeff_succ, coeff_succ, coeff_congr hf.map.diff he,
        ih hf.diff, map_div₀, map_add, map_natCast, map_one]

theorem coeff_smul {a : F → F} (ha : niceAt a t) (hf : niceAt f t) (n : ℕ) :
    coeff n (fun s => a s • f s) t =
    ∑ p ∈ Finset.antidiagonal n, coeff p.1 a t • coeff p.2 f t := by
  simp only [Algebra.smul_def]
  rw [coeff_mul ha.map hf]
  exact Finset.sum_congr rfl fun p _ => by rw [coeff_map ha]

theorem coeff_id_succ (n : ℕ) :
    coeff (n+1) (fun s => s) t = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [coeff_one, dot_id]
  | succ n =>
    rw [coeff_succ, show dot (fun s : F => s) = fun _ => 1 from funext fun _ => dot_id,
        coeff_succ_const, zero_div, ite_eq_right (Nat.succ_ne_zero _)]

theorem coeff_succ_id_smul (hf : niceAt f t) (n : ℕ) :
    coeff (n+1) (fun s => s • f s) t = t • coeff (n+1) f t + coeff n f t := by
  rw [coeff_smul niceAt.id hf, Finset.Nat.sum_antidiagonal_succ]
  simp only [coeff_zero, coeff_id_succ]
  congr 1
  rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp only [↓reduceIte, one_smul]
  · rintro ⟨a,b⟩ hab hne
    have h : a ≠ 0 := by
      rintro rfl
      simp only [Finset.mem_antidiagonal, zero_add] at hab
      subst b; exact hne rfl
    simp only [ite_eq_right h, zero_smul]

theorem coeff_pow_smul (hf : niceAt f 0) (n m : ℕ) :
    coeff n (fun s => s ^ m • f s) 0 =
    if m ≤ n then coeff (n-m) f 0 else 0 := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, one_smul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  | succ m ih =>
    simp only [pow_succ', mul_smul]
    cases n with
    | zero => rw [coeff_zero, zero_smul, ite_eq_right (Nat.not_succ_le_zero _)]
    | succ n =>
      rw [coeff_succ_id_smul ((niceAt.id.pow m).smul hf), zero_smul, zero_add, ih]
      simp only [add_le_add_iff_right, Nat.succ_sub_succ]

theorem coeff_id_pow (n m : ℕ) :
    coeff n (fun s : F => s ^ m) 0 = if m = n then 1 else 0 := by
  suffices coeff n (fun s : F => s ^ m • (1 : F)) 0 = (if m = n then 1 else 0) by
    simpa using this
  rw [coeff_pow_smul (niceAt.const _)]
  split
  · by_cases h : m = n
    · rw [ite_eq_left h, h, Nat.sub_self, coeff_zero]
    · obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n-m-1, by omega⟩
      rw [ite_eq_right h, hk, coeff_succ_const]
  · rw [ite_eq_right (by omega)]

theorem coeff_affine {a b : F} (hf : niceAt f (a * t + b)) (n : ℕ) :
    coeff n (fun s => f (a * s + b)) t = a ^ n • coeff n f (a * t + b) := by
  induction n generalizing f with
  | zero => rw [coeff_zero, coeff_zero, pow_zero, one_smul]
  | succ n ih =>
    have h {s} : niceAt (fun u => a * u + b) s :=
      ((niceAt.const _).mul niceAt.id).add (niceAt.const _)
    have he : dot (fun s => f (a * s + b)) =ᶠ[hoodAt t]
        fun s => a • dot f (a * s + b) := by
      refine (h.tendsto.eventually hf.eventually).mono fun s hs => ?_
      rw [dot_comp (g := fun u => a * u + b) hs h,
        dot_add ((niceAt.const _).mul niceAt.id) (niceAt.const _),
        dot_mul (niceAt.const _) niceAt.id, dot_id, dot_const, dot_const,
        zero_mul, mul_one, zero_add, add_zero]
    rw [coeff_succ, coeff_succ, coeff_congr (hf.comp (g := fun u => a * u + b) h).diff he,
        coeff_const_smul a (hf.diff.comp (g := fun u => a * u + b) h),
        ih hf.diff, pow_succ', mul_smul]
    simp only [Algebra.smul_def, mul_div_assoc]

theorem coeff_flip (hf : niceAt f (-t)) (n : ℕ) :
    coeff n (fun s => f (-s)) t = (-1 : E)^n * coeff n f (-t) := by
  have h : niceAt f ((-1)*t + 0) := by simpa using hf
  simpa only [add_zero, neg_one_mul, Algebra.smul_def, map_pow, map_neg, map_one] using
    coeff_affine h n

end Scalar

variable [Laws F F]

/-! ## From the positive side -/

theorem frequently_pos : ∃ᶠ s in hoodAt (0 : F), 0 < s := by
  intro h
  have hn : Tendsto (fun s => -s) (hoodAt (0 : F)) (hoodAt 0) := by
    simpa only [neg_zero] using (niceAt.id (t := (0 : F))).neg.tendsto
  have he : (fun s => s) =ᶠ[hoodAt (0 : F)] fun _ => 0 :=
    (h.and (hn.eventually h)).mono fun s hs =>
      le_antisymm (not_lt.mp hs.1) (neg_nonpos.mp (not_lt.mp hs.2))
  exact one_ne_zero (α := F) (by simpa only [dot_id, dot_const] using dot_congr niceAt.id he)

omit [Laws F F] in
theorem niceAt.eventually_pos {f : F → F} (hf : niceAt f t) (h : 0 < f t) :
    ∀ᶠ s in hoodAt t, 0 < f s :=
  hf.toNice.eventually_pos h

section

omit [Laws F F] [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem Spots.nice.eq_of_frequently {f g : (ι → F) → E}
    (hf : nice f x) (hg : nice g x) (h : ∃ᶠ y in hood x, f y = g y) :
    f x = g x := by
  by_contra hn
  apply h
  exact ((hf.sub hg).eventually_ne (sub_ne_zero.mpr hn)).mono fun _ h => sub_ne_zero.mp h

theorem niceAt.eq_of_frequently {f g : F → E}
    (hf : niceAt f t) (hg : niceAt g t) (h : ∃ᶠ s in hoodAt t, f s = g s) :
    f t = g t :=
  hf.toNice.eq_of_frequently hg.toNice (fun hn => h hn)

end

theorem coeff_of_pos {f g : F → E}
    (hf : niceAt f 0) (hg : niceAt g 0)
    (he : ∀ᶠ s in hoodAt 0, 0 < s → f s = g s) (n : ℕ) :
    coeff n f 0 = coeff n g 0 := by
  apply (hf.taylor n).eq_of_frequently (hg.taylor n)
  apply (frequently_pos.and_eventually (hf.eventually.and (hoodAt_hoodAt he))).mono
  rintro s ⟨hs, hfs, hes⟩
  apply coeff_congr hfs
  exact ((niceAt.id.eventually_pos hs).and hes).mono fun _ h => h.2 h.1

/-! ## Parameters -/

section

variable {f : F → (ι → F) → E}

theorem niceJoint.taylor (hf : niceJoint f t x) (n : ℕ) :
    niceJoint (fun s y => coeff n (fun r => f r y) s) t x := by
  induction n generalizing f with
  | zero => simpa only [coeff_zero]
  | succ n ih =>
    simp only [coeff_succ, div_eq_mul_inv]
    exact (ih hf.diffTime).mul (niceJoint.const _)

theorem niceJoint.nice_taylor (hf : niceJoint f t x) (n : ℕ) :
    nice (fun y => coeff n (fun r => f r y) t) x :=
  (hf.taylor n).space

theorem coeff_D (hf : niceJoint f t x) (n : ℕ) (i : ι) :
    coeff n (fun s => D i (f s) x) t = D i (fun y => coeff n (fun s => f s y) t) x := by
  induction n generalizing f with
  | zero => simp only [coeff_zero]
  | succ n ih =>
    have he : dot (fun s => D i (f s) x) =ᶠ[hoodAt t]
        fun s => D i (fun y => dot (fun u => f u y) s) x :=
      (hoodJoint_time.eventually hf.eventually).mono fun _ h => dot_D h i
    simp only [coeff_succ, div_eq_mul_inv]
    rw [coeff_congr (hf.diff i).time.diff he, ih hf.diffTime]
    rw [D_mul (hf.diffTime.nice_taylor n) (nice_const _), D_const, mul_zero, add_zero]

end

/-! ## Smooth division with parameters -/

section

variable {f : F → (ι → F) → E}

theorem coeff_of_joint_factor {n : ℕ} {g : F → (ι → F) → E}
    (hg : niceJoint g 0 x)
    (h : ∀ᶠ v in hoodJoint 0 x, f v.1 v.2 = v.1 ^ n • g v.1 v.2) :
    ∀ᶠ y in hood x, ∀ k, coeff k (fun s => f s y) 0 =
      if n ≤ k then coeff (k - n) (fun s => g s y) 0 else 0 := by
  refine (hoodJoint_space.eventually (hg.eventually.and (hoodJoint_hoodJoint h))).mono ?_
  rintro y ⟨hn, he⟩ k
  have h' : (fun s => f s y) =ᶠ[hoodAt 0] fun s => s ^ n • g s y :=
    hoodJoint_time.eventually he
  rw [← coeff_congr ((niceAt.id.pow n).smul hn.time) h'.symm, coeff_pow_smul hn.time]

variable [Factor F E]

omit [Laws F F] in
/-- Smooth division by the parameter at zero. -/
theorem joint_factor_once (hf : niceJoint f 0 x)
    (h : ∀ᶠ y in hood x, f 0 y = 0) :
    ∃ g : F → (ι → F) → E, niceJoint g 0 x ∧
      ∀ᶠ v in hoodJoint 0 x, f v.1 v.2 = v.1 • g v.1 v.2 := by
  have h' : ∀ᶠ y in hood (stamp 0 x), f 0 (rest y) = 0 :=
    show ∀ᶠ v in hoodJoint 0 x, f 0 v.2 = 0 from hoodJoint_snd.eventually h
  have hh : ∀ᶠ y in hood (stamp 0 x), y none = 0 → joint f y = 0 :=
    h'.mono fun y hy h0 => by simp only [joint, h0, hy]
  obtain ⟨g,hg,he⟩ := Factor.factor (i := none) hf.toNice rfl hh
  refine ⟨fun s y => g (stamp s y), ?_, ?_⟩
  · apply hg.congr
    exact Eventually.of_forall fun y => by simp only [joint, stamp_rest]
  · simp only [hoodJoint, eventually_map, stamp_rest]
    exact he

/-- Smooth division criterion by Taylor coefficients. -/
theorem joint_factor (hf : niceJoint f 0 x) {n : ℕ}
    (h : ∀ᶠ y in hood x, ∀ k < n, coeff k (fun s => f s y) 0 = 0) :
    ∃ g : F → (ι → F) → E, niceJoint g 0 x ∧
      ∀ᶠ v in hoodJoint 0 x, f v.1 v.2 = v.1 ^ n • g v.1 v.2 := by
  induction n generalizing f with
  | zero => exact ⟨f, hf, Eventually.of_forall fun _ => by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨g, hg, he⟩ := joint_factor_once hf
      (h.mono fun _ h => by simpa only [coeff_zero] using h 0 (Nat.zero_lt_succ n))
    have h' := coeff_of_joint_factor (f := f) (n := 1) hg (by simpa only [pow_one] using he)
    obtain ⟨j, hj, hj'⟩ := ih hg ((h.and h').mono fun y he k hk => by
      simpa only [he.2, Nat.succ_sub_one, ite_eq_left (show 1 ≤ k + 1 from Nat.succ_pos k)] using
        he.1 (k+1) (Nat.succ_lt_succ hk))
    exact ⟨j, hj, (he.and hj').mono fun _ h => by rw [h.1, h.2, pow_succ', mul_smul]⟩

theorem factorAt {f : F → E} (hf : niceAt f 0) {n : ℕ}
    (h : ∀ k < n, coeff k f 0 = 0) :
    ∃ g : F → E, niceAt g 0 ∧ (f =ᶠ[hoodAt 0] fun s => s ^ n • g s) := by
  obtain ⟨g, hg, he⟩ := joint_factor (n := n) (x := (0 : Unit → F))
    hf.toJoint (Eventually.of_forall fun _ => h)
  exact ⟨fun s => g s 0, hg.time, hoodJoint_time.eventually he⟩

end

/-! ## Vectors -/

section
variable {f g : F → α → E}

section
omit [Laws F F] [City F] [LinearOrder F] [IsStrictOrderedRing F]

section
omit [Field F] [Algebra F E] [Streets F] [Spots F F] [Laws F E]

omit [Field E] in
theorem niceAtV.toNice (hf : niceAtV f t) :
    niceV (fun s : Unit → F => f (s ())) (fun _ => t) := hf

omit [Field E] in
theorem dotV_apply (f : F → α → E) (t : F) (i : α) :
    dotV f t i = dot (fun s => f s i) t := rfl

theorem coeffV_apply (n : ℕ) (f : F → α → E) (t : F) (i : α) :
    coeffV n f t i = coeff n (fun s => f s i) t := rfl

theorem coeffV_zero (f : F → α → E) (t : F) : coeffV 0 f t = f t := by
  ext i
  exact coeff_zero _ _

theorem coeffV_one (f : F → α → E) (t : F) : coeffV 1 f t = dotV f t := by
  ext i
  exact coeff_one _ _

end

theorem niceAtV.const (c : α → E) :
    niceAtV (fun _ => c) t :=
  fun _ => niceAt.const _

theorem dotV_const (c : α → E) :
    dotV (fun _ => c) t = 0 := by
  ext i
  exact dot_const _

theorem coeffV_succ_const (n : ℕ) (c : α → E) :
    coeffV (n+1) (fun _ => c) t = 0 := by
  ext i
  exact coeff_succ_const _ _

theorem niceAtV.congr (hf : niceAtV f t) (he : f =ᶠ[hoodAt t] g) : niceAtV g t :=
  hf.toNice.congr he

theorem niceAtV.eventually [Finite α] (hf : niceAtV f t) :
    ∀ᶠ s in hoodAt t, niceAtV f s :=
  hf.toNice.eventually

theorem niceAtV.diff (hf : niceAtV f t) :
    niceAtV (dotV f) t :=
  fun i => (hf i).diff

theorem niceAtV.taylor (hf : niceAtV f t) (n : ℕ) :
    niceAtV (coeffV n f) t :=
  fun i => (hf i).taylor n

theorem dotV_congr (hf : niceAtV f t) (he : f =ᶠ[hoodAt t] g) :
    dotV f t = dotV g t := by
  ext i
  exact dot_congr (hf i) (he.mono fun _ h => congrArg (fun m => m i) h)

theorem niceAtV.add (hf : niceAtV f t) (hg : niceAtV g t) :
    niceAtV (fun s => f s + g s) t :=
  hf.toNice.add hg.toNice

theorem dotV_add (hf : niceAtV f t) (hg : niceAtV g t) :
    dotV (fun s => f s + g s) t = dotV f t + dotV g t := by
  ext i
  exact dot_add (hf i) (hg i)

theorem niceAtV.sub (hf : niceAtV f t) (hg : niceAtV g t) :
    niceAtV (fun s => f s - g s) t :=
  hf.toNice.sub hg.toNice

theorem dotV_sub (hf : niceAtV f t) (hg : niceAtV g t) :
    dotV (fun s => f s - g s) t = dotV f t - dotV g t := by
  ext i
  exact dot_sub (hf i) (hg i)

theorem niceAtV.neg (hf : niceAtV f t) :
    niceAtV (fun s => -f s) t :=
  hf.toNice.neg

theorem dotV_neg (hf : niceAtV f t) :
    dotV (fun s => -f s) t = -dotV f t := by
  ext i
  exact dot_neg (hf i)

theorem niceAtV.smul {a : F → E} (hf : niceAtV f t) (ha : niceAt a t) :
    niceAtV (fun s => a s • f s) t :=
  hf.toNice.smul ha.toNice

theorem dotV_smul {a : F → E} (ha : niceAt a t) (hf : niceAtV f t) :
    dotV (fun s => a s • f s) t = dot a t • f t + a t • dotV f t := by
  ext i
  exact dot_mul ha (hf i)

theorem niceAtV.smul_base {a : F → F} (hf : niceAtV f t) (ha : niceAt a t) :
    niceAtV (fun s => a s • f s) t :=
  hf.toNice.smul_base ha.toNice

theorem dotV_smul_base {a : F → F} (ha : niceAt a t) (hf : niceAtV f t) :
    dotV (fun s => a s • f s) t = dot a t • f t + a t • dotV f t := by
  ext i
  exact dot_smul ha (hf i)

theorem niceV.compAt {g : F → ι → F} {k : (ι → F) → α → E}
    (hk : niceV k (g t)) (hg : niceAtV g t) :
    niceAtV (fun s => k (g s)) t :=
  hk.comp (g := fun s => g (s ())) hg

theorem niceAtV.comp {a : F → F} (hf : niceAtV f (a t)) (ha : niceAt a t) :
    niceAtV (fun s => f (a s)) t :=
  fun i => (hf i).comp (g := a) ha

end

section
omit [Laws F F]

theorem coeffV_congr (hf : niceAtV f t) (he : f =ᶠ[hoodAt t] g) (n : ℕ) :
    coeffV n f t = coeffV n g t := by
  ext i
  exact coeff_congr (hf i) (he.mono fun _ h => congrArg (fun m => m i) h) n

theorem coeffV_add (hf : niceAtV f t) (hg : niceAtV g t) (n : ℕ) :
    coeffV n (fun s => f s + g s) t = coeffV n f t + coeffV n g t := by
  ext i
  exact coeff_add (hf i) (hg i) n

theorem coeffV_sub (hf : niceAtV f t) (hg : niceAtV g t) (n : ℕ) :
    coeffV n (fun s => f s - g s) t = coeffV n f t - coeffV n g t := by
  ext i
  exact coeff_sub (hf i) (hg i) n

theorem coeffV_neg (hf : niceAtV f t) (n : ℕ) :
    coeffV n (fun s => -f s) t = -coeffV n f t := by
  ext i
  exact coeff_neg (hf i) n

theorem coeffV_smul {a : F → E} (ha : niceAt a t) (hf : niceAtV f t) (n : ℕ) :
    coeffV n (fun s => a s • f s) t =
    ∑ p ∈ Finset.antidiagonal n, coeff p.1 a t • coeffV p.2 f t := by
  ext i
  rw [Finset.sum_apply]
  exact coeff_mul ha (hf i) n

end

theorem coeffV_smul_base {a : F → F} (ha : niceAt a t) (hf : niceAtV f t) (n : ℕ) :
    coeffV n (fun s => a s • f s) t =
    ∑ p ∈ Finset.antidiagonal n, coeff p.1 a t • coeffV p.2 f t := by
  ext i
  rw [Finset.sum_apply]
  exact coeff_smul ha (hf i) n

theorem coeffV_pow_smul (hf : niceAtV f 0) (n m : ℕ) :
    coeffV n (fun s => s ^ m • f s) 0 =
    if m ≤ n then coeffV (n-m) f 0 else 0 := by
  ext i
  have h := coeff_pow_smul (hf i) n m
  split <;> [rw [ite_eq_left ‹_›] at h; rw [ite_eq_right ‹_›] at h] <;> exact h

theorem coeffV_of_pos (hf : niceAtV f 0) (hg : niceAtV g 0)
    (he : ∀ᶠ s in hoodAt 0, 0 < s → f s = g s) (n : ℕ) :
    coeffV n f 0 = coeffV n g 0 := by
  ext i
  exact coeff_of_pos (hf i) (hg i)
    (he.mono fun _ h h0 => congrArg (fun m => m i) (h h0)) n

theorem niceJointV.taylor {g : F → (ι → F) → α → E} (hg : niceJointV g t x) (n : ℕ) :
    niceJointV (fun s y => coeffV n (fun r => g r y) s) t x :=
  fun i => (hg i).taylor n

end

/-! ## Matrices -/

section
variable {f g : F → Matrix α β E}

section
omit [Laws F F] [City F] [LinearOrder F] [IsStrictOrderedRing F]

section
omit [Field F] [Algebra F E] [Streets F] [Spots F F] [Laws F E]

omit [Field E] in
theorem niceAtM.toNice (hf : niceAtM f t) :
    niceM (fun s : Unit → F => f (s ())) (fun _ => t) := hf

omit [Field E] in
theorem dotM_apply (f : F → Matrix α β E) (t : F) (i : α) (j : β) :
    dotM f t i j = dot (fun s => f s i j) t := rfl

theorem coeffM_apply (n : ℕ) (f : F → Matrix α β E) (t : F) (i : α) (j : β) :
    coeffM n f t i j = coeff n (fun s => f s i j) t := rfl

theorem coeffM_zero (f : F → Matrix α β E) (t : F) : coeffM 0 f t = f t := by
  ext i j
  exact coeff_zero _ _

theorem coeffM_one (f : F → Matrix α β E) (t : F) : coeffM 1 f t = dotM f t := by
  ext i j
  exact coeff_one _ _

end

theorem niceAtM.const (c : Matrix α β E) :
    niceAtM (fun _ => c) t :=
  fun _ _ => niceAt.const _

theorem dotM_const (c : Matrix α β E) :
    dotM (fun _ => c) t = 0 := by
  ext i j
  exact dot_const _

theorem coeffM_succ_const (n : ℕ) (c : Matrix α β E) :
    coeffM (n+1) (fun _ => c) t = 0 := by
  ext i j
  exact coeff_succ_const _ _

theorem niceAtM.congr (hf : niceAtM f t) (he : f =ᶠ[hoodAt t] g) : niceAtM g t :=
  hf.toNice.congr he

theorem niceAtM.eventually [Finite α] [Finite β] (hf : niceAtM f t) :
    ∀ᶠ s in hoodAt t, niceAtM f s :=
  hf.toNice.eventually

theorem niceAtM.diff (hf : niceAtM f t) :
    niceAtM (dotM f) t :=
  fun i j => (hf i j).diff

theorem niceAtM.taylor (hf : niceAtM f t) (n : ℕ) :
    niceAtM (coeffM n f) t :=
  fun i j => (hf i j).taylor n

theorem dotM_congr (hf : niceAtM f t) (he : f =ᶠ[hoodAt t] g) :
    dotM f t = dotM g t := by
  ext i j
  exact dot_congr (hf i j) (he.mono fun _ h => congrArg (fun m => m i j) h)

theorem niceAtM.add (hf : niceAtM f t) (hg : niceAtM g t) :
    niceAtM (fun s => f s + g s) t :=
  hf.toNice.add hg.toNice

theorem dotM_add (hf : niceAtM f t) (hg : niceAtM g t) :
    dotM (fun s => f s + g s) t = dotM f t + dotM g t := by
  ext i j
  exact dot_add (hf i j) (hg i j)

theorem niceAtM.sub (hf : niceAtM f t) (hg : niceAtM g t) :
    niceAtM (fun s => f s - g s) t :=
  hf.toNice.sub hg.toNice

theorem dotM_sub (hf : niceAtM f t) (hg : niceAtM g t) :
    dotM (fun s => f s - g s) t = dotM f t - dotM g t := by
  ext i j
  exact dot_sub (hf i j) (hg i j)

theorem niceAtM.neg (hf : niceAtM f t) :
    niceAtM (fun s => -f s) t :=
  hf.toNice.neg

theorem dotM_neg (hf : niceAtM f t) :
    dotM (fun s => -f s) t = -dotM f t := by
  ext i j
  exact dot_neg (hf i j)

theorem niceAtM.smul {a : F → E} (hf : niceAtM f t) (ha : niceAt a t) :
    niceAtM (fun s => a s • f s) t :=
  hf.toNice.smul ha.toNice

theorem dotM_smul {a : F → E} (ha : niceAt a t) (hf : niceAtM f t) :
    dotM (fun s => a s • f s) t = dot a t • f t + a t • dotM f t := by
  ext i j
  exact dot_mul ha (hf i j)

theorem niceAtM.smul_base {a : F → F} (hf : niceAtM f t) (ha : niceAt a t) :
    niceAtM (fun s => a s • f s) t :=
  hf.toNice.smul_base ha.toNice

theorem dotM_smul_base {a : F → F} (ha : niceAt a t) (hf : niceAtM f t) :
    dotM (fun s => a s • f s) t = dot a t • f t + a t • dotM f t := by
  ext i j
  exact dot_smul ha (hf i j)

theorem niceM.compAt {g : F → ι → F} {k : (ι → F) → Matrix α β E}
    (hk : niceM k (g t)) (hg : niceAtV g t) :
    niceAtM (fun s => k (g s)) t :=
  hk.comp (g := fun s => g (s ())) hg

theorem niceAtM.comp {a : F → F} (hf : niceAtM f (a t)) (ha : niceAt a t) :
    niceAtM (fun s => f (a s)) t :=
  fun i j => (hf i j).comp (g := a) ha

end

section
omit [Laws F F]

theorem coeffM_congr (hf : niceAtM f t) (he : f =ᶠ[hoodAt t] g) (n : ℕ) :
    coeffM n f t = coeffM n g t := by
  ext i j
  exact coeff_congr (hf i j) (he.mono fun _ h => congrArg (fun m => m i j) h) n

theorem coeffM_add (hf : niceAtM f t) (hg : niceAtM g t) (n : ℕ) :
    coeffM n (fun s => f s + g s) t = coeffM n f t + coeffM n g t := by
  ext i j
  exact coeff_add (hf i j) (hg i j) n

theorem coeffM_sub (hf : niceAtM f t) (hg : niceAtM g t) (n : ℕ) :
    coeffM n (fun s => f s - g s) t = coeffM n f t - coeffM n g t := by
  ext i j
  exact coeff_sub (hf i j) (hg i j) n

theorem coeffM_neg (hf : niceAtM f t) (n : ℕ) :
    coeffM n (fun s => -f s) t = -coeffM n f t := by
  ext i j
  exact coeff_neg (hf i j) n

theorem coeffM_smul {a : F → E} (ha : niceAt a t) (hf : niceAtM f t) (n : ℕ) :
    coeffM n (fun s => a s • f s) t =
    ∑ p ∈ Finset.antidiagonal n, coeff p.1 a t • coeffM p.2 f t := by
  ext i j
  rw [Matrix.sum_apply]
  exact coeff_mul ha (hf i j) n

end

theorem coeffM_smul_base {a : F → F} (ha : niceAt a t) (hf : niceAtM f t) (n : ℕ) :
    coeffM n (fun s => a s • f s) t =
    ∑ p ∈ Finset.antidiagonal n, coeff p.1 a t • coeffM p.2 f t := by
  ext i j
  rw [Matrix.sum_apply]
  exact coeff_smul ha (hf i j) n

theorem coeffM_pow_smul (hf : niceAtM f 0) (n m : ℕ) :
    coeffM n (fun s => s ^ m • f s) 0 =
    if m ≤ n then coeffM (n-m) f 0 else 0 := by
  ext i j
  have h := coeff_pow_smul (hf i j) n m
  split <;> [rw [ite_eq_left ‹_›] at h; rw [ite_eq_right ‹_›] at h] <;> exact h

theorem coeffM_of_pos (hf : niceAtM f 0) (hg : niceAtM g 0)
    (he : ∀ᶠ s in hoodAt 0, 0 < s → f s = g s) (n : ℕ) :
    coeffM n f 0 = coeffM n g 0 := by
  ext i j
  exact coeff_of_pos (hf i j) (hg i j)
    (he.mono fun _ h h0 => congrArg (fun m => m i j) (h h0)) n

theorem niceJointM.taylor {g : F → (ι → F) → Matrix α β E} (hg : niceJointM g t x) (n : ℕ) :
    niceJointM (fun s y => coeffM n (fun r => g r y) s) t x :=
  fun i j => (hg i j).taylor n

end

open scoped Matrix

section
omit [Laws F F]
variable [Fintype β]

section
variable {f g : F → β → E}

section
omit [City F] [LinearOrder F] [IsStrictOrderedRing F]

theorem niceAtV.dotProduct (hf : niceAtV f t) (hg : niceAtV g t) :
    niceAt (fun s => f s ⬝ᵥ g s) t :=
  niceAt_sum (u := fun s j => f s j * g s j) (fun j => (hf j).mul (hg j))

theorem dot_dotProduct (hf : niceAtV f t) (hg : niceAtV g t) :
    dot (fun s => f s ⬝ᵥ g s) t = dotV f t ⬝ᵥ g t + f t ⬝ᵥ dotV g t := by
  unfold dotProduct
  rw [dot_sum (u := fun s j => f s j * g s j) (fun j => (hf j).mul (hg j)),
      ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => dot_mul (hf j) (hg j)

end

theorem coeff_dotProduct (hf : niceAtV f t) (hg : niceAtV g t) (n : ℕ) :
    coeff n (fun s => f s ⬝ᵥ g s) t =
    ∑ p ∈ Finset.antidiagonal n, coeffV p.1 f t ⬝ᵥ coeffV p.2 g t := by
  unfold dotProduct
  rw [coeff_sum (u := fun s j => f s j * g s j) (fun j => (hf j).mul (hg j)),
      Finset.sum_comm (s := Finset.antidiagonal n)]
  exact Finset.sum_congr rfl fun j _ => coeff_mul (hf j) (hg j) n

end

section
variable {f : F → Matrix α β E} {g : F → β → E}

section
omit [City F] [LinearOrder F] [IsStrictOrderedRing F]

theorem niceAtM.mulVec (hf : niceAtM f t) (hg : niceAtV g t) :
    niceAtV (fun s => f s *ᵥ g s) t :=
  hf.toNice.mulVec hg.toNice

theorem dotV_mulVec (hf : niceAtM f t) (hg : niceAtV g t) :
    dotV (fun s => f s *ᵥ g s) t = dotM f t *ᵥ g t + f t *ᵥ dotV g t := by
  ext i
  exact dot_dotProduct (f := fun s => f s i) (hf i) hg

end

theorem coeffV_mulVec (hf : niceAtM f t) (hg : niceAtV g t) (n : ℕ) :
    coeffV n (fun s => f s *ᵥ g s) t =
    ∑ p ∈ Finset.antidiagonal n, coeffM p.1 f t *ᵥ coeffV p.2 g t := by
  ext i
  rw [Finset.sum_apply]
  exact coeff_dotProduct (f := fun s => f s i) (hf i) hg n

end

section
variable {γ : Type} {f : F → Matrix α β E} {g : F → Matrix β γ E}

section
omit [City F] [LinearOrder F] [IsStrictOrderedRing F]

theorem niceAtM.mul (hf : niceAtM f t) (hg : niceAtM g t) :
    niceAtM (fun s => f s * g s) t :=
  hf.toNice.mul hg.toNice

theorem dotM_mul (hf : niceAtM f t) (hg : niceAtM g t) :
    dotM (fun s => f s * g s) t = dotM f t * g t + f t * dotM g t := by
  ext i j
  exact dot_dotProduct (f := fun s => f s i) (g := fun s k => g s k j)
    (hf i) (fun _ => hg _ j)

end

theorem coeffM_mul (hf : niceAtM f t) (hg : niceAtM g t) (n : ℕ) :
    coeffM n (fun s => f s * g s) t =
    ∑ p ∈ Finset.antidiagonal n, coeffM p.1 f t * coeffM p.2 g t := by
  ext i j
  rw [Matrix.sum_apply]
  exact coeff_dotProduct (f := fun s => f s i) (g := fun s k => g s k j)
    (hf i) (fun _ => hg _ j) n

end

variable [DecidableEq β] {g : F → Matrix β β E}
omit [City F] [LinearOrder F] [IsStrictOrderedRing F]

theorem niceAtM.det (hg : niceAtM g t) :
    niceAt (fun s => (g s).det) t :=
  hg.toNice.det

theorem niceAtM.inv (hg : niceAtM g t) (h : (g t).det ≠ 0) :
    niceAtM (fun s => (g s)⁻¹) t :=
  hg.toNice.inv h

theorem dotM_inv (hg : niceAtM g t) (h : (g t).det ≠ 0) :
    dotM (fun s => (g s)⁻¹) t = -((g t)⁻¹ * dotM g t * (g t)⁻¹) := by
  have he : (fun s => g s * (g s)⁻¹) =ᶠ[hoodAt t] fun _ => 1 :=
    (hg.det.eventually_ne h).mono fun s hs =>
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)
  have e := dotM_congr (hg.mul (hg.inv h)) he
  rw [dotM_const, dotM_mul hg (hg.inv h)] at e
  have E' := congrArg ((g t)⁻¹ * ·) e
  rw [mul_add, mul_zero, ← mul_assoc _ (g t),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mul,
      ← mul_assoc _ (dotM g t)] at E'
  exact eq_neg_of_add_eq_zero_right E'

end

section
omit [Field F] [Algebra F E]
  [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [City F] [Laws F F] [Laws F E]

omit [Field E] in
theorem niceAtM.transpose {g : F → Matrix α β E} (hg : niceAtM g t) :
    niceAtM (fun s => (g s)ᵀ) t :=
  fun i j => hg j i

omit [Field E] in
theorem dotM_transpose (g : F → Matrix α β E) :
    dotM (fun s => (g s)ᵀ) t = (dotM g t)ᵀ := rfl

theorem coeffM_transpose (g : F → Matrix α β E) (n : ℕ) :
    coeffM n (fun s => (g s)ᵀ) t = (coeffM n g t)ᵀ := rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal
