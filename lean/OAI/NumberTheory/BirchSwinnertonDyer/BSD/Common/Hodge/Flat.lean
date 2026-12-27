module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Integers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs

/-!
# Distinguished elements in the tilt

Compatible cyclotomic and prime powers, normalized by Betti comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable (p : Nat.Primes)

/-- Betti-normalized primitive p^n-th root. -/
def zeta (n : ℕ) : PadicAlgCl p :=
  (ratPlace p).prolong (bettiRoot ((p : ℕ)^n))

lemma zeta_def (n : ℕ) : zeta p n = (ratPlace p).prolong (bettiRoot ((p : ℕ)^n)) := rfl

lemma zeta_primitive (n : ℕ) : IsPrimitiveRoot (zeta p n) ((p : ℕ)^n) :=
  (bettiRoot_primitive (pow_ne_zero _ p.2.ne_zero)).map_of_injective
    (show Function.Injective (ratPlace p).prolong from (ratPlace p).prolong.injective)

lemma zeta_succ_pow (n : ℕ) :
    zeta p (n+1) ^ (p : ℕ) = zeta p n :=
  (map_pow (ratPlace p).prolong (bettiRoot ((p : ℕ)^n * p)) (p : ℕ)).symm.trans
    (congrArg (ratPlace p).prolong (bettiRoot_mul_pow _ _ p.2.ne_zero))

/-- Explicit exponent by a p-adic integer. -/
def zetaPow (n : ℕ) (a : ℤ_[p]) : PadicAlgCl p :=
  zeta p n ^ (PadicInt.toZModPow n a).val

lemma zetaPow_eq (n : ℕ) (a : ℤ_[p]) (k : ℕ)
    (h : PadicInt.toZModPow n a = k) :
    zetaPow p n a = zeta p n ^ k := by
  rw [zetaPow, h, ZMod.val_natCast, ← pow_eq_pow_mod _ (zeta_primitive p n).pow_eq_one]

@[simp] lemma zetaPow_zero (n : ℕ) : zetaPow p n 0 = 1 := by
  simpa using zetaPow_eq p n 0 0 (by simp)

@[simp] lemma zetaPow_one (n : ℕ) : zetaPow p n 1 = zeta p n := by
  simpa using zetaPow_eq p n 1 1 (by simp)

lemma zetaPow_add (n : ℕ) (a b : ℤ_[p]) :
    zetaPow p n (a+b) = zetaPow p n a * zetaPow p n b := by
  conv_rhs => unfold zetaPow
  rw [← pow_add]
  exact zetaPow_eq _ _ _ _ (by simp)

lemma zetaPow_succ_pow (n : ℕ) (a : ℤ_[p]) :
    zetaPow p (n+1) a ^ (p : ℕ) = zetaPow p n a := by
  rw [zetaPow, pow_right_comm, zeta_succ_pow]
  symm
  apply zetaPow_eq
  rw [← PadicInt.cast_toZModPow n (n+1) (Nat.le_succ _)]
  exact ZMod.cast_eq_val _

lemma apply_zetaPow (g : Gp p) (n : ℕ) (a : ℤ_[p]) :
    g (zetaPow p n a) = zetaPow p n (cyc ℚ_[p] p g * a) := by
  rw [zetaPow, map_pow, cycMod_spec _ (zeta_primitive p n).pow_eq_one, ← pow_mul]
  exact (zetaPow_eq _ _ _ _ (by rw [map_mul, cyc_toZModPow]; simp)).symm

@[simp] lemma zeta_zero : zeta p 0 = 1 := by rw [zeta_def, pow_zero, bettiRoot_one, map_one]
@[simp] lemma zetaPow_zero_left (a : ℤ_[p]) : zetaPow p 0 a = 1 := by
  rw [zetaPow, zeta_zero, one_pow]

/-- Betti-normalized rational power of p. -/
def pPower (r : ℚ≥0) : PadicAlgCl p := (ratPlace p).prolong (bettiPosPow p r)

lemma pPower_add (r s : ℚ≥0) : pPower p (r+s) = pPower p r * pPower p s := by
  simp only [pPower, bettiPosPow_add, map_mul]

lemma pPower_natCast (n : ℕ) : pPower p n = ((p : ℕ) : PadicAlgCl p)^n := by
  rw [pPower, bettiPosPow_natCast, map_pow, map_natCast]

@[simp] lemma pPower_zero : pPower p 0 = 1 := by simpa using pPower_natCast p 0

@[simp] lemma pPower_one : pPower p 1 = (p : ℕ) := by simpa using pPower_natCast p 1

lemma pPower_mul_natCast (r : ℚ≥0) (n : ℕ) :
    pPower p (r*n) = pPower p r ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, pPower_add, ih, pow_succ]

instance {α : Type*} [AddMonoid α] [IsAddTorsionFree α] :
    IsAddTorsionFree (WithTop α) := by
  constructor
  intro n hn x y h
  have hh : n • (⊤ : WithTop α) = ⊤ := by
    cases n with
    | zero => contradiction
    | succ => rw [succ_nsmul, WithTop.add_top]
  change n • x = n • y at h
  induction x <;> induction y
  · rfl
  · rw [hh, ← WithTop.coe_nsmul] at h; cases h
  · rw [hh, ← WithTop.coe_nsmul] at h; cases h
  · rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_right_inj hn] at h
    exact congrArg _ h

lemma valp_pPower (r : ℚ≥0) : valp p (pPower p r) = ↑(r : ℝ) := by
  apply (nsmul_right_inj r.den_ne_zero).mp
  rw [← AddValuation.map_pow, ← pPower_mul_natCast, r.mul_den_eq_num,
    pPower_natCast, AddValuation.map_pow, valp_p]
  rw [← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
    WithTop.coe_inj, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
  exact_mod_cast r.mul_den_eq_num.symm

private theorem flat_exists (x : ℕ → PadicAlgCl p)
    (hx : ∀ n, x (n+1)^(p : ℕ) = x n) (h : ‖x 0‖ ≤ 1) :
    ∃ t : TiltInt p, ∀ n, Tilt.coord n t.val = algebraMap _ (Cp p) (x n) := by
  obtain ⟨t, ht⟩ := Tilt.exists_coord (fun n => algebraMap _ (Cp p) (x n))
    (fun n => by rw [← map_pow, hx])
  have hn : ‖t‖ ≤ 1 := by
    rw [← Tilt.norm_sharp, Tilt.sharp, ht, norm_algebraMap']
    exact h
  exact ⟨⟨t, hn⟩, ht⟩

/-- The Betti cyclotomic unit to a p-adic exponent. -/
@[no_expose] def epsPow (a : ℤ_[p]) : TiltInt p :=
  (flat_exists p (fun n => zetaPow p n a) (fun n => zetaPow_succ_pow p n a) (by simp)).choose

lemma epsPow_coord (a : ℤ_[p]) (n : ℕ) :
    Tilt.coord n (epsPow p a).val = algebraMap _ (Cp p) (zetaPow p n a) :=
  (flat_exists p _ (fun n => zetaPow_succ_pow p n a) (by simp)).choose_spec n

lemma epsPow_add (a b : ℤ_[p]) :
    epsPow p (a+b) = epsPow p a * epsPow p b := by
  refine Subtype.ext (Tilt.ext fun n => ?_)
  change _ = Tilt.coord n ((epsPow p a).val * (epsPow p b).val)
  rw [map_mul, epsPow_coord, epsPow_coord, epsPow_coord, zetaPow_add, map_mul]

@[simp] lemma epsPow_zero : epsPow p 0 = 1 :=
  Subtype.ext (Tilt.ext fun n => by simp [epsPow_coord])

lemma smul_epsPow (g : Gp p) (a : ℤ_[p]) :
    g • epsPow p a = epsPow p (cyc ℚ_[p] p g * a) := by
  refine Subtype.ext (Tilt.ext fun n => ?_)
  rw [TiltInt.coe_smul, Tilt.coord_smul, epsPow_coord, epsPow_coord, Cp.smul_algebraMap,
    apply_zetaPow]

lemma sharp_epsPow (a : ℤ_[p]) : TiltInt.sharp (epsPow p a) = 1 := by
  apply Subtype.ext
  rw [TiltInt.coe_sharp, Tilt.sharp, epsPow_coord, zetaPow_zero_left, map_one]
  rfl

/-- Betti cyclotomic unit. -/
def epsilon : TiltInt p := epsPow p 1

lemma epsilon_coord (n : ℕ) :
    Tilt.coord n (epsilon p).val = algebraMap _ (Cp p) (zeta p n) := by
  rw [epsilon, epsPow_coord, zetaPow_one]

lemma epsPow_natCast (n : ℕ) : epsPow p n = epsilon p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, epsPow_add, ih, pow_succ]; rfl

private theorem pFlatPow_exists (r : ℚ≥0) :
    ∃ t : TiltInt p, ∀ n, Tilt.coord n t.val =
      algebraMap _ (Cp p) (pPower p (r / ((p : ℕ) : ℚ≥0)^n)) := by
  apply flat_exists
  · intro n
    have hp : ((p : ℕ) : ℚ≥0) ≠ 0 := by exact_mod_cast p.2.ne_zero
    rw [← pPower_mul_natCast, pow_succ, div_mul_eq_div_div, div_mul_cancel₀ _ hp]
  · rw [← valp_nonneg p, pow_zero, div_one, valp_pPower]
    exact WithTop.coe_nonneg.mpr (by positivity)

/-- Betti-normalized coherent nonnegative rational powers of p-flat. -/
@[no_expose] def pFlatPow (r : ℚ≥0) : TiltInt p := (pFlatPow_exists p r).choose

lemma pFlatPow_coord (r : ℚ≥0) (n : ℕ) :
    Tilt.coord n (pFlatPow p r).val =
      algebraMap _ (Cp p) (pPower p (r / ((p : ℕ) : ℚ≥0)^n)) :=
  (pFlatPow_exists p r).choose_spec n

lemma pFlatPow_add (r s : ℚ≥0) :
    pFlatPow p (r+s) = pFlatPow p r * pFlatPow p s := by
  refine Subtype.ext (Tilt.ext fun n => ?_)
  change _ = Tilt.coord n ((pFlatPow p r).val * (pFlatPow p s).val)
  rw [map_mul, pFlatPow_coord, pFlatPow_coord, pFlatPow_coord, add_div, pPower_add, map_mul]

@[simp] lemma pFlatPow_zero : pFlatPow p 0 = 1 :=
  Subtype.ext (Tilt.ext fun n => by simp [pFlatPow_coord])

lemma pFlatPow_mul_natCast (r : ℚ≥0) (n : ℕ) : pFlatPow p (r * n) = pFlatPow p r ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, pFlatPow_add, ih, pow_succ]

lemma sharp_pFlatPow (r : ℚ≥0) :
    Tilt.sharp (pFlatPow p r).val = algebraMap _ (Cp p) (pPower p r) := by
  rw [Tilt.sharp, pFlatPow_coord, pow_zero, div_one]

lemma v_pFlatPow (r : ℚ≥0) : Tilt.v (pFlatPow p r).val = ↑(r : ℝ) := by
  rw [← valp_pPower p]
  change negLogNorm p _ = negLogNorm p _
  unfold negLogNorm
  rw [← Tilt.norm_sharp, sharp_pFlatPow, norm_algebraMap']

/-- Betti-normalized p-flat. -/
def pFlat : TiltInt p := pFlatPow p 1

lemma sharp_pFlat : TiltInt.sharp (pFlat p) = (p : ℕ) := by
  apply Subtype.ext
  rw [TiltInt.coe_sharp, pFlat, sharp_pFlatPow, pPower_one, map_natCast]
  simp

lemma v_pFlat : Tilt.v (pFlat p).val = 1 := by
  rw [pFlat, v_pFlatPow, NNRat.cast_one]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
