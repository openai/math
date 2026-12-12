module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.RealSection

/-!
# Complex standard part
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open ComplexAPI

variable [M : World] [Arith M] {x y : ★ ℂ}

namespace ComplexAPI

def absVal : AbsoluteValue (★ ℂ) (★ ℝ) where
  toFun := cnorm
  map_mul' := cnorm_mul
  nonneg' := cnorm_nonneg
  eq_zero' _ := cnorm_eq_zero
  add_le' := cnorm_add_le

theorem cnorm_cI : cnorm cI = 1 := by
  have h := cnorm_sq (M := M) cI
  rw [re_cI, im_cI, zero_pow (by decide), zero_add] at h
  exact (sq_eq_sq₀ (cnorm_nonneg _) zero_le_one).mp h

theorem cnorm_real_abs (x : ★ ℝ) : cnorm x = |x| := cnorm_real x

theorem abs_re_le_cnorm (x : ★ ℂ) : |cre x| ≤ cnorm x :=
  max_le (re_le _) (by simpa only [re_neg, cnorm_neg] using re_le (-x))

theorem abs_im_le_cnorm (x : ★ ℂ) : |cim x| ≤ cnorm x :=
  max_le (im_le _) (by simpa only [im_neg, cnorm_neg] using im_le (-x))

theorem cnorm_le_abs_re_add (x : ★ ℂ) : cnorm x ≤ |cre x| + |cim x| := by
  conv_lhs => rw [← re_add_im x]
  refine (cnorm_add_le ..).trans ?_
  rw [cnorm_mul, cnorm_real_abs, cnorm_real_abs, cnorm_cI, mul_one]

end ComplexAPI

def CLimited (x : ★ ℂ) : Prop := Limited (cnorm x)

/-- Complex standard part. -/
def stC (x : ★ ℂ) : ℂ := ⟨st (cre x), st (cim x)⟩

protected theorem CLimited.cnorm (hx : CLimited x) : Limited (cnorm x) := hx

protected theorem CLimited.re (hx : CLimited x) : Limited (cre x) :=
  hx.cnorm.of_abs_le (abs_re_le_cnorm x)

protected theorem CLimited.im (hx : CLimited x) : Limited (cim x) :=
  hx.cnorm.of_abs_le (abs_im_le_cnorm x)

theorem climited_iff : CLimited x ↔ Limited (cre x) ∧ Limited (cim x) :=
  ⟨fun h => ⟨h.re, h.im⟩,
    fun h => (h.1.abs.add h.2.abs).of_le (cnorm_nonneg x) (cnorm_le_abs_re_add x)⟩

@[simp] theorem climited_rcast (x : ★ ℝ) : CLimited x ↔ Limited x := by
  simp [CLimited, cnorm_real_abs]

protected theorem Limited.rcast {x : ★ ℝ} (hx : Limited x) : CLimited x :=
  (climited_rcast x).mpr hx

@[simp] protected theorem CLimited.zero : CLimited 0 := by simp [CLimited, cnorm_zero]

@[simp] protected theorem CLimited.one : CLimited 1 := by simp [CLimited, cnorm_one]

@[simp] protected theorem CLimited.cI : CLimited cI := by simp [CLimited, cnorm_cI]

protected theorem CLimited.neg (hx : CLimited x) : CLimited (-x) := by
  rwa [CLimited, cnorm_neg]

protected theorem CLimited.star (hx : CLimited x) : CLimited (star x) := by
  rwa [CLimited, cnorm_star]

protected theorem CLimited.add (hx : CLimited x) (hy : CLimited y) : CLimited (x + y) :=
  (hx.cnorm.add hy.cnorm).of_le (cnorm_nonneg _) (cnorm_add_le ..)

protected theorem CLimited.sub (hx : CLimited x) (hy : CLimited y) : CLimited (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

protected theorem CLimited.mul (hx : CLimited x) (hy : CLimited y) : CLimited (x * y) := by
  rw [CLimited, cnorm_mul]
  exact hx.cnorm.mul hy.cnorm

theorem climited_inv (hx : ¬ Tiny (cnorm x)) : CLimited x⁻¹ := by
  rw [CLimited, cnorm_inv]
  exact limited_inv hx

def complexLimited : ValuationSubring (★ ℂ) where
  carrier := {x | CLimited x}
  zero_mem' := CLimited.zero
  one_mem' := CLimited.one
  add_mem' := CLimited.add
  mul_mem' := CLimited.mul
  neg_mem' := CLimited.neg
  mem_or_inv_mem' _ := or_iff_not_imp_left.mpr (fun h => climited_inv fun t => h t.limited)

@[simp] theorem stC_re (x : ★ ℂ) : (stC x).re = st (cre x) := rfl

@[simp] theorem stC_im (x : ★ ℂ) : (stC x).im = st (cim x) := rfl

@[simp] theorem stC_real (x : ★ ℝ) : stC x = st x := by
  apply Complex.ext <;> simp [re_real, im_real]

@[simp] theorem stC_zero : stC 0 = 0 := by
  apply Complex.ext <;> simp [re_zero, im_zero]

@[simp] theorem stC_one : stC 1 = 1 := by
  apply Complex.ext <;> simp [re_one, im_one]

@[simp] theorem stC_cI : stC cI = Complex.I := by
  apply Complex.ext <;> simp [re_cI, im_cI]

@[simp] theorem stC_neg (x : ★ ℂ) : stC (-x) = -stC x := by
  apply Complex.ext <;> simp [re_neg, im_neg]

@[simp] theorem stC_star (x : ★ ℂ) : stC (star x) = star (stC x) := by
  apply Complex.ext <;> simp [re_star, im_star]

theorem CLimited.stC_add (hx : CLimited x) (hy : CLimited y) :
    stC (x + y) = stC x + stC y := by
  apply Complex.ext
  · rw [stC_re, re_add, hx.re.st_add hy.re]; rfl
  · rw [stC_im, im_add, hx.im.st_add hy.im]; rfl

theorem CLimited.stC_sub (hx : CLimited x) (hy : CLimited y) :
    stC (x - y) = stC x - stC y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hx.stC_add hy.neg, stC_neg]

theorem CLimited.stC_mul (hx : CLimited x) (hy : CLimited y) :
    stC (x * y) = stC x * stC y := by
  apply Complex.ext
  · rw [stC_re, re_mul, (hx.re.mul hy.re).st_sub (hx.im.mul hy.im),
        hx.re.st_mul hy.re, hx.im.st_mul hy.im]
    simp
  · rw [stC_im, im_mul, (hx.re.mul hy.im).st_add (hx.im.mul hy.re),
        hx.re.st_mul hy.im, hx.im.st_mul hy.re]
    simp

def stCHom : complexLimited →+* ℂ where
  toFun x := stC x
  map_zero' := stC_zero
  map_one' := stC_one
  map_add' x y := CLimited.stC_add x.property y.property
  map_mul' x y := CLimited.stC_mul x.property y.property

theorem CLimited.st_cnorm (hx : CLimited x) : st (cnorm x) = ‖stC x‖ := by
  rw [← sq_eq_sq₀ (st_nonneg (cnorm_nonneg _)) (norm_nonneg _),
      ← hx.cnorm.st_pow, cnorm_sq, (hx.re.pow 2).st_add (hx.im.pow 2),
      hx.re.st_pow, hx.im.st_pow, Complex.sq_norm, Complex.normSq_apply, stC_re, stC_im, sq, sq]

theorem CLimited.stC_zero_iff (hx : CLimited x) : stC x = 0 ↔ Tiny (cnorm x) := by
  rw [← hx.cnorm.st_zero_iff, hx.st_cnorm, norm_eq_zero]

/-- Extend a real section to complex numbers. -/
def extendComplex (f : ℝ →+*o ★ ℝ) : ℂ →+* ★ ℂ :=
  letI : Algebra ℝ (★ ℂ) := ((algebraMap (★ ℝ) (★ ℂ)).comp f.toRingHom).toAlgebra
  (Complex.lift ⟨cI, by rw [← sq, cI_sq]⟩).toRingHom

variable (f : ℝ →+*o ★ ℝ)

theorem extendComplex_apply (z : ℂ) :
    extendComplex f z = (f z.re : ★ ℂ) + (f z.im : ★ ℂ) * cI := rfl

@[simp] theorem re_extendComplex (z : ℂ) : cre (extendComplex f z) = f z.re := by
  simp [extendComplex_apply, re_add, re_mul, re_real, im_real, re_cI]

@[simp] theorem im_extendComplex (z : ℂ) : cim (extendComplex f z) = f z.im := by
  simp [extendComplex_apply, im_add, im_mul, re_real, im_real, im_cI]

@[simp] theorem extendComplex_real (x : ℝ) : extendComplex f x = f x := by
  apply eq_of_re_im <;> simp [re_real, im_real]

@[simp] theorem extendComplex_I : extendComplex f Complex.I = cI := by
  apply eq_of_re_im <;> simp [re_cI, im_cI]

theorem extendComplex_star (z : ℂ) : extendComplex f (star z) = star (extendComplex f z) := by
  apply eq_of_re_im <;> simp [re_star, im_star]

@[simp] theorem cnorm_extendComplex (z : ℂ) : cnorm (extendComplex f z) = f ‖z‖ := by
  have hp : 0 ≤ f ‖z‖ := map_nonneg f (norm_nonneg _)
  rw [← sq_eq_sq₀ (cnorm_nonneg _) hp, cnorm_sq, re_extendComplex, im_extendComplex,
      ← map_pow, ← map_pow, ← map_pow, ← map_add, Complex.sq_norm, Complex.normSq_apply, sq, sq]

@[simp] theorem stC_extendComplex (z : ℂ) : stC (extendComplex f z) = z := by
  apply Complex.ext <;> simp

@[simp] theorem climited_extendComplex (z : ℂ) : CLimited (extendComplex f z) := by
  rw [CLimited, cnorm_extendComplex]
  exact Limited.map_real ..

theorem stCHom_surjective : Function.Surjective stCHom :=
  fun z => ⟨⟨_,climited_extendComplex realEmbed z⟩,stC_extendComplex realEmbed z⟩

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
