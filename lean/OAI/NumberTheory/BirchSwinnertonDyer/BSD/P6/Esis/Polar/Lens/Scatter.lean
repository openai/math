module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Flake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Lens.Heat

/-!
Horizontal Gaussian Poisson summation, exchange symmetry of resulting factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Set Filter MeasureTheory Complex
open scoped Real Topology

namespace Lens

/-- A character of norm one. -/
def phase (r : ℝ) : ℂ := exp (-2 * π * I * r)

@[simp] theorem norm_phase (r : ℝ) : ‖phase r‖ = 1 := by simp [phase, norm_exp]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, ofReal_add, mul_add, exp_add]; rfl

/-- One-dimensional Gaussian with generating parameter. -/
def chirp (t : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  exp (π * (-t * (x:ℂ)^2 + 2 * w * x))

/-- Fourier-Gaussian factor with exchange symmetry (not radial in the strict sense). -/
def radial (p τ t : ℝ) (w : ℂ) (a b : ℤ) : ℂ :=
  exp (π * w^2 / t) * chirp t (I*τ*w) (p*a) * chirp t⁻¹ (I*w/t) (p*b)

variable {p τ t : ℝ}

theorem summable_chirp (hp : 0 < p) (ht : 0 < t) (w : ℂ) :
    Summable (fun a : ℤ => chirp t w (p*a)) := by
  have hn : (↑(-(π*t*p^2)):ℂ).re < 0 := by rw [ofReal_re, neg_neg_iff_pos]; positivity
  have h := (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact hn (π * 2*w*p) (-2)).bound
    zero_lt_one
  refine (Real.summable_abs_int_rpow one_lt_two).of_norm_bounded_eventually ?_
  filter_upwards [Int.tendsto_coe_cofinite.eventually h] with a ha
  rw [one_mul, Real.norm_of_nonneg (by positivity)] at ha
  unfold chirp
  convert! ha using 3
  push_cast
  ring

theorem summable_radial (hp : 0 < p) (ht : 0 < t) (τ : ℝ) (w : ℂ) :
    Summable (fun ab : ℤ × ℤ => radial p τ t w ab.1 ab.2) :=
  ((((summable_chirp hp ht _).mul_left _).norm.mul_norm
      (summable_chirp hp (inv_pos.mpr ht) _).norm)).of_norm

theorem radial_swap (p : ℝ) (hτ : τ^2 = 1) (ht : 0 < t) (w : ℂ) (a b : ℤ) :
    radial p τ (1/t) w a b = radial p τ t ((τ*t:ℂ)*w) b a := by
  have hτ' : (τ:ℂ)^2 = 1 := by exact_mod_cast hτ
  have t' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  unfold radial
  rw [one_div, inv_inv, ofReal_inv]
  rw [show (π:ℂ) * w^2 / (t:ℂ)⁻¹ = π * ((τ*t:ℂ)*w)^2 / t by
        field_simp; simp [hτ'],
      show I*w/(t:ℂ)⁻¹ = I*τ*((τ*t:ℂ)*w) by
        rw [div_inv_eq_mul]
        linear_combination -(I*t*w) * hτ',
      show I*τ*w = I*((τ*t:ℂ)*w)/t by field_simp]
  ring

theorem wave_split (hτ : τ^2 = 1) (t : ℝ) (w : ℂ) (x y : ℝ) :
    Beam.wave t w (x + I*τ*y) = chirp t (I*τ*w) y * chirp t w x := by
  have e : ‖(x:ℂ) + I*τ*y‖^2 = x^2 + y^2 := by
    simp [← normSq_eq_norm_sq, normSq_apply]
    linear_combination (y^2) * hτ
  unfold Beam.wave chirp
  rw [← ofReal_pow, e, ← exp_add]
  congr 1; push_cast; ring

private theorem exponent_dual {T : ℂ} (ht : T ≠ 0) (w r a : ℂ) :
    π * (-T*r^2 + 2*w*r) + (-π / T * (a + I * (T*r - w))^2) =
      -2*π*I*(r*a) + π*w^2/T + π*(-T⁻¹*a^2 + 2*(I*w/T)*a) := by
  linear_combination (norm := (field_simp; ring)) (-π/T * (T*r - w)^2) * I_sq

private theorem shift_dual (ht : 0 < t) (w : ℂ) (r : ℝ) :
    (∑' n : ℤ, chirp t w (r-n)) =
      (1 / Real.sqrt t : ℂ) * ∑' a : ℤ, phase (r*a) *
        exp (π*w^2 / t) * chirp t⁻¹ (I*w/t) a := by
  have e (n : ℤ) :
      chirp t w (r-n) = chirp t w r *
        exp (-π * t * (n:ℂ)^2 + 2 * π * (t*r - w) * n) := by
    unfold chirp; rw [← exp_add]; congr 1; push_cast; ring
  simp_rw [e]
  rw [tsum_mul_left, tsum_exp_neg_quadratic (show 0 < (t:ℂ).re from ht)]
  rw [Real.sqrt_eq_rpow, ofReal_cpow ht.le, ofReal_div, ofReal_one, ofReal_ofNat,
    mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  unfold chirp phase
  simp only [← exp_add, ofReal_mul, ofReal_inv, ofReal_intCast]
  rw [exponent_dual (ofReal_ne_zero.mpr ht.ne')]

theorem scatter (hp : 0 < p) (hτ : τ^2 = 1) (ht : 0 < t)
    (w : ℂ) (r : ℝ) (a : ℤ) :
    (∑' n : ℤ, Beam.wave t w
      ((((r-n)/p:ℝ):ℂ) + I * τ * ((p*a:ℝ):ℂ))) =
     ((p:ℂ) / Real.sqrt t) * ∑' b : ℤ, phase (r*b) * radial p τ t w a b := by
  have e (x : ℝ) : chirp t w (x/p) = chirp (t/p^2) (w/p) x := by
    unfold chirp
    congr 1; push_cast; ring
  simp_rw [wave_split hτ, e]
  rw [tsum_mul_left, shift_dual (by positivity), Real.sqrt_div ht.le,
    Real.sqrt_sq hp.le, ofReal_div, one_div_div, mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun b => ?_
  have p' : (p:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have t' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have ec : chirp (t/p^2)⁻¹ (I*(w/p)/(t/p^2)) b = chirp t⁻¹ (I*w/t) (p*b) := by
    unfold chirp; congr 1; push_cast; field_simp
  rw [ofReal_div, ofReal_pow, ec, radial]
  rw [show π * (w/p)^2 / (t/(p:ℂ)^2) = π * w^2/t by field_simp]
  ring

/-! ### Exchange by finite Fourier transform and swap symmetry -/

variable {D : ℕ} [NeZero D]

/-- Horizontal partial Fourier transform. -/
def stripe (c : Tile D → ℂ) (a b : ZMod D) : ℂ :=
  ∑ q, c ![a,q] * ZMod.stdAddChar (-q*b)

theorem stripe_aurora (c : Tile D → ℂ) (a b : ZMod D) :
    stripe (aurora c) a b = D * stripe c b a := by
  have e (v : Tile D) (q : ZMod D) :
      c v * frost v ![a,q] * ZMod.stdAddChar (-q*b) =
      c v * ZMod.stdAddChar (-(v 1)*a) * ZMod.stdAddChar (q*(v 0 - b)) := by
    rw [mul_assoc, mul_assoc (c v), frost, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    unfold box
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring_nf
  rw [stripe]
  simp only [aurora_def, Finset.sum_mul, e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar D),
    sub_eq_zero, ZMod.card]
  rw [← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply,
    Finset.sum_comm, stripe]
  simp [mul_ite]
  rw [← Finset.sum_mul, mul_comm]

def split (D : ℕ) [NeZero D] : (ZMod D × ℤ) ≃ ℤ where
  toFun x := x.1.val - D*x.2
  invFun b := (b, -(b/D))
  left_inv := by
    rintro ⟨q,n⟩
    have hd : (D:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne D
    have hv : (q.val:ℤ) / D = 0 :=
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast q.val_lt)
    dsimp only
    rw [Int.sub_mul_ediv_left _ _ hd, hv]
    simp
  right_inv b := by
    dsimp only
    rw [ZMod.val_intCast, mul_neg, sub_neg_eq_add, Int.emod_add_mul_ediv]

/-- Rectangular coordinates plus horizontal shear (use x = Re z / D). -/
def latticeBeam (c : Tile D → ℂ) (x p τ : ℝ) : Beam (Row ℤ) where
  c v := c (tile D v)
  point v :=
    (((x * v 0 + (v 1:ℝ) / D) / p : ℝ) : ℂ) + I * τ * ((p * v 0 : ℝ) : ℂ)

theorem phase_shift (z : ℝ) (q : ZMod D) (b : ℤ) :
    phase ((z+(q.val:ℝ)/D)*b) = phase (z*b) * ZMod.stdAddChar (-q*(b:ZMod D)) := by
  rw [add_mul, phase_add]
  congr 1
  rw [show -q*(b:ZMod D) = ((-(q.val:ℤ)*b : ℤ) : ZMod D) from by simp,
    ZMod.stdAddChar_coe, phase]
  congr 1; push_cast; ring

def castSplit (D : ℕ) [NeZero D] : ZMod D × (ℤ × ℤ) ≃ Row ℤ :=
  ((Equiv.prodAssoc ..).symm.trans <|
    ((Equiv.prodComm ..).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc ..)).trans <|
    (Equiv.prodCongr (Equiv.refl ℤ) (split D)).trans (finTwoArrowEquiv ℤ).symm

theorem castSplit_apply (q : ZMod D) (a n : ℤ) :
    castSplit D (q,(a,n)) = ![a, q.val - D*n] := by
  rw [castSplit, Equiv.trans_apply, Equiv.trans_apply, finTwoArrowEquiv_symm_apply]; rfl

theorem split_particle (c : Tile D → ℂ) (x p τ t : ℝ) (w : ℂ)
    (q : ZMod D) (a n : ℤ) :
    (latticeBeam c x p τ).particle 0 t w (castSplit D (q,(a,n))) =
    c ![(a:ZMod D),q] * Beam.wave t w
      ((((x*a+(q.val:ℝ)/D-n)/p:ℝ):ℂ) + I * τ * ((p*a:ℝ):ℂ)) := by
  have e : tile D ![a, q.val - D*n] = ![(a:ZMod D),q] := by
    funext i
    change ((![_ , _] i : ℤ) : ZMod D) = _
    fin_cases i <;> simp
  rw [Beam.particle, castSplit_apply, pow_zero, mul_one]
  simp only [latticeBeam, e, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, sub_div,
    mul_div_cancel_left₀ _ hd, add_sub_assoc]

theorem lattice_sum (hp : 0 < p) (hτ : τ^2 = 1) (ht : 0 < t) {x : ℝ}
    {c : Tile D → ℂ} (h : (latticeBeam c x p τ).Decay) (w : ℂ) :
    HasSum (fun ab : ℤ × ℤ =>
      (p:ℂ) / Real.sqrt t * stripe c ab.1 ab.2 *
        phase (x*ab.1*ab.2) * radial p τ t w ab.1 ab.2)
      ((latticeBeam c x p τ).theta 0 t w) := by
  let C : ℂ := p / Real.sqrt t
  let F := (latticeBeam c x p τ).particle 0 t w ∘ (castSplit D)
  let G (q : ZMod D) (ab : ℤ × ℤ) :=
    c ![(ab.1:ZMod D),q] * (C *
      (phase ((x*ab.1+(q.val:ℝ)/D)*ab.2) * radial p τ t w ab.1 ab.2))
  have hF : Summable F := (castSplit D).summable_iff.mpr (h.particles 0 ht w)
  have hG (q) : Summable (G q) := by
    obtain ⟨K, hK⟩ := (finite_range fun v => ‖c v‖).bddAbove
    refine (((summable_radial hp ht τ w).norm.mul_left ‖C‖).mul_left K).of_norm_bounded ?_
    intro ab
    unfold G
    rw [norm_mul, norm_mul, norm_mul, norm_phase, one_mul]
    gcongr
    exact hK (mem_range_self _)
  have hsum (q) : HasSum (G q) (∑' an, F (q,an)) := by
    have e : (∑' an, F (q,an)) = ∑' ab, G q ab := by
      rw [(hF.prod_factor q).tsum_prod, (hG q).tsum_prod]
      refine tsum_congr fun a => ?_
      dsimp only [F,G,C,Function.comp_apply]
      simp_rw [split_particle, tsum_mul_left, scatter hp hτ ht]
    rw [e]; exact (hG q).hasSum
  rw [Beam.theta, ← (castSplit D).tsum_eq]
  change HasSum _ (∑' i, F i)
  rw [hF.tsum_prod, tsum_fintype]
  refine (hasSum_sum fun q _ => hsum q).congr_fun fun ab => ?_
  rw [stripe, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only [G,C]
  rw [phase_shift]
  ring

theorem lattice_inversion (hp : 0 < p) (hτ : τ^2 = 1) (ht : 0 < t) {x : ℝ}
    {c : Tile D → ℂ}
    (h : (latticeBeam c x p τ).Decay) (h' : (latticeBeam (aurora c) x p τ).Decay) (w : ℂ) :
    (latticeBeam (aurora c) x p τ).theta 0 (1/t) w =
      D * (t:ℂ) * (latticeBeam c x p τ).theta 0 t (((τ:ℂ)*t)*w) := by
  have h₁ := lattice_sum hp hτ (one_div_pos.mpr ht) h' w
  have h₂ := (lattice_sum hp hτ ht h (((τ:ℂ)*t)*w)).mul_left (D * (t:ℂ))
  have e : (p:ℂ) / Real.sqrt (1/t) = t * ((p:ℂ) / Real.sqrt t) := by
    have hs : (Real.sqrt t : ℂ)^2 = t := by exact_mod_cast Real.sq_sqrt ht.le
    have hn : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    rw [one_div, Real.sqrt_inv, ofReal_inv]
    field_simp
    rw [hs]
  refine h₁.unique (((Equiv.prodComm ..).hasSum_iff.mpr h₂).congr_fun ?_)
  rintro ⟨a,b⟩
  dsimp
  rw [stripe_aurora, radial_swap p hτ ht, e,
      show x * (a:ℝ) * b = x * b * a from by ring]
  ring

end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
