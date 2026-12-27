module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Crown.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Globe
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
Anti-Fricke symmetry; each primitive form here gives a Globe.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Crown

open BSD.Modular BSD.Modular.Hecke
open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm MatrixGroups ComplexConjugate
local notation "𝟚" => (2 : ℤ)

open BSD.Modular.Auto

section Star

variable (H : ℕ) [NeZero H]

def antiQ : GL (Fin 2) ℚ :=
  (GL2.mk !![0,1;(H:ℚ),0] (isUnit_iff_ne_zero.mpr (by simp [Matrix.det_fin_two,NeZero.ne H]))).gl

def anti : GL (Fin 2) ℝ := (antiQ H).map (Rat.castHom ℝ)

@[simp] lemma anti_mat : (anti H).val = !![0,1;(H:ℝ),0] := by
  ext i j
  change (((!![0,1;(H:ℚ),0] i j : ℚ) : ℝ)) = _
  fin_cases i <;> fin_cases j <;> simp

lemma anti_det : ((anti H).det : ℝ) = -H := by
  change (anti H).val.det = _
  simp

lemma anti_sigma (z : ℂ) : σ (anti H) z = conj z := by
  rw [σ, _root_.ite_eq_right (by rw [anti_det]; exact not_lt.mpr (neg_nonpos.mpr (by positivity)))]
  rfl

variable (f : ℍ → ℂ)

lemma anti_smul (z : ℂ) :
    (z • f) ∣[𝟚] (anti H) = conj z • (f ∣[𝟚] (anti H)) := by
  rw [ModularForm.smul_slash, anti_sigma]

lemma anti_invol :
    (f ∣[𝟚] (anti H)) ∣[𝟚] (anti H) = f := by
  let c : ℚˣ := Units.mk0 H (by simp [NeZero.ne H])
  have e : anti H * anti H = (GQ.scalar c).real := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two,c]
  rw [← SlashAction.slash_mul,e,← GQ.slash_def,GQ.slash_scalar]
  simp

variable {H f}

lemma anti_cusp (hf : IsCuspForm (Gamma1 H) 2 f) :
    IsCuspForm (Gamma1 H) 2 (f ∣[𝟚] (anti H)) := by
  refine ⟨⟨hf.controlled.slash _ _,fun γ hg => ?_⟩,hf.vanishing.slash_rat (antiQ H)⟩
  obtain ⟨a,d,c⟩ := (Gamma1_mem _ _).mp hg
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp c
  let δ : SL(2,ℤ) := ⟨!![γ 1 1,k;H*γ 0 1,γ 0 0],by
    have e := γ.property
    rw [Matrix.det_fin_two,hk] at e
    simp
    linear_combination e⟩
  have eq : anti H * (GQ.int γ).real = (GQ.int δ).real * anti H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hk,δ,mul_comm]
  rw [← GQ.slash_int,GQ.slash_def,← SlashAction.slash_mul,eq,SlashAction.slash_mul,
    ← GQ.slash_def,GQ.slash_int,hf.invariant _ ((Gamma1_mem _ _).mpr ⟨d,a,by simp [δ]⟩)]

end Star

lemma char_conj {M : ℕ} (χ : DirichletCharacter ℂ M) {a : ZMod M} (h : IsUnit a) :
    χ a * conj (χ a) = 1 := by
  have e : ‖χ a‖ = 1 := χ.unit_norm_eq_one h.unit
  rw [Complex.mul_conj', e, Complex.ofReal_one, one_pow]

namespace Targets

variable {T : Targets} {f : ℍ → ℂ} {H : ℕ} [NeZero H] {p : Nat.Primes}

private lemma neighbor (hf : T.Fits H f) (good : ¬ p.val ∣ T.L)
    {x y : ℤ} (hxy : (H : ZMod p) * x * y = 1) :
    ((f ∣[𝟚] (anti H)) ∣[𝟚] (uMat p x)) =
    T.ε p.val • ((f ∣[𝟚] (uMat p y)) ∣[𝟚] (anti H)) := by
  obtain ⟨d,ed⟩ : (p.val : ℤ) ∣ 1 - H*x*y :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa)
  let γ : SL(2,ℤ) := ⟨!![d,y; -(H*x), p.val], by
    simp
    linear_combination -ed⟩
  have slash : f ∣[𝟚] γ = T.ε p.val • f := by
    simpa using hf.diamond (γ:=γ) (by simp [γ]) (r:=p.val)
      (by simpa using (ZMod.isUnit_iff_coprime ..).mpr (good_coprime good)) rfl
  have ed' : 1-(H : ℝ)*x*y = p.val*d := by exact_mod_cast ed
  have eq : (GQ.int γ).real * anti H * (uMat p x).real = (uMat p y).real * anti H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two,γ]
    all_goals first | ring1 | linear_combination -ed'
  rw [GQ.slash_def _ f (uMat p y), ← SlashAction.slash_mul, ← eq,
      SlashAction.slash_mul, SlashAction.slash_mul,
      ← GQ.slash_def, ← GQ.slash_def, GQ.slash_int, slash, anti_smul, GQ.smul_slash,
      smul_smul,char_conj T.ε (good_unit good),one_smul]

private lemma sum_neighbors (hf : T.Fits H f) (good : ¬ p.val ∣ T.L) :
    (∑ x : {x : ZMod p // x ≠ 0},
      (f ∣[𝟚] (anti H)) ∣[𝟚] (uMat p x.val.val)) =
    T.ε p.val • ∑ x : {x : ZMod p // x ≠ 0},
      (f ∣[𝟚] (uMat p x.val.val)) ∣[𝟚] (anti H) := by
  have ne : (H : ZMod p) ≠ 0 := fun z =>
    good (bad_of_level hf.level ((ZMod.natCast_eq_zero_iff ..).mp z))
  let g (x : {x : ZMod p // x ≠ 0}) : {x : ZMod p // x ≠ 0} :=
    ⟨(H*x.val)⁻¹,inv_ne_zero (mul_ne_zero ne x.2)⟩
  have i : Function.Involutive g := by
    intro x
    apply Subtype.ext
    change ((H:ZMod p) * ((H:ZMod p) * x.val)⁻¹)⁻¹ = _
    rw [mul_inv_rev,inv_inv,mul_right_comm, mul_inv_cancel₀ ne, one_mul]
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv i.toPerm _ _ fun x => ?_
  have eq : (H : ZMod p) * ((x.val.val : ℤ) : ZMod p) *
      (((g x).val.val : ℤ) : ZMod p) = 1 := by
    rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ (mul_ne_zero ne x.2)
  rw [show (Function.Involutive.toPerm g i) x = g x by rfl]
  simpa only [Int.cast_natCast] using neighbor hf good eq

private lemma split_u (p : Nat.Primes) (f) :
    U p f = f ∣[𝟚] (uMat p 0) +
      ∑ x : {x : ZMod p // x ≠ 0}, f ∣[𝟚] (uMat p x.val.val) := by
  rw [U_apply,Fintype.sum_eq_add_sum_subtype_ne _ 0,ZMod.val_zero,Nat.cast_zero]

lemma Fits.twilight (hf : T.Fits H f) (good : ¬ p.val ∣ T.L) :
    Op p (T.ε p.val) (f ∣[𝟚] (anti H)) =
    T.ε p.val • ((Op p (T.ε p.val) f) ∣[𝟚] (anti H)) := by
  have swap (a b : GQ) (eq : anti H * a.real = b.real * anti H) :
      (f ∣[𝟚] (anti H)) ∣[𝟚] a = (f ∣[𝟚] b) ∣[𝟚] (anti H) := by
    rw [GQ.slash_def,GQ.slash_def,← SlashAction.slash_mul,eq,SlashAction.slash_mul]
  rw [op_apply,split_u,V_apply,op_apply,split_u,V_apply,
    sum_neighbors hf good,SlashAction.add_slash,SlashAction.add_slash,
    SlashAction.sum_slash,anti_smul,smul_add,smul_add,smul_smul,
    char_conj T.ε (good_unit good), one_smul,
    swap (vMat p) (uMat p 0), swap (uMat p 0) (vMat p)]
  · abel
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

lemma Fits.star (hf : T.Fits H f) : T.Fits H (f ∣[𝟚] (anti H)) :=
  ⟨hf.level, anti_cusp hf.cusp, fun p good => by
    rw [hf.twilight good, hf.eigen _ good,anti_smul,smul_smul,T.real p good]⟩

namespace Point
variable (x : T.Point)
instance : NeZero x.H := ⟨x.fits.pos.ne'⟩

def factor := qcoef 1 (x.f ∣[𝟚] (anti x.H)) 1

lemma star : x.f ∣[𝟚] (anti x.H) = x.factor • x.f :=
  x.span x.fits.star rfl

lemma norm_factor : ‖x.factor‖ = 1 := by
  have h := anti_invol x.H x.f
  rw [x.star,anti_smul,x.star,smul_smul] at h
  have e : conj x.factor * x.factor = 1 := by
    rw [← sub_eq_zero]
    have z : (conj x.factor * x.factor - 1) • x.f = 0 := by rw [sub_smul,h,one_smul,sub_self]
    exact (smul_eq_zero.mp z).resolve_right x.ne
  have sq := congrArg norm e
  rw [norm_mul,Complex.norm_conj,norm_one] at sq
  nlinarith [norm_nonneg x.factor]

open scoped Complex Real

def axis (y : ℝ) := x.f (ofComplex (Complex.I * y))

lemma axis_of {y : ℝ} (z : ℍ) (hz : (z : ℂ) = Complex.I * y) : x.axis y = x.f z := by
  rw [axis, ← hz, ofComplex_apply]

lemma fricke {y : ℝ} (hy : 0 < y) :
    x.axis (1/(x.H*y)) = -(conj x.factor) * x.H * y^2 * conj (x.axis y) := by
  let z : ℍ := ⟨Complex.I*y,by simp [hy]⟩
  let g := anti x.H
  have den : denom g z = x.H * (Complex.I * y) := by simp [g,z,denom]
  have act : ((g • z : ℍ):ℂ) = Complex.I * (↑(1/(x.H*y):ℝ)) := by
    rw [coe_smul,anti_sigma,den]
    simp [num,g]
    field_simp
  have e : (x.f ∣[𝟚] g) z = x.factor * x.axis y := by
    rw [x.axis_of z rfl,x.star]
    rfl
  rw [ModularForm.slash_apply,anti_sigma,den,anti_det,← x.axis_of _ act] at e
  rw [abs_neg, abs_of_nonneg (by positivity), zpow_neg,zpow_ofNat,mul_pow,mul_pow,Complex.I_sq] at e
  generalize 1 / ((x.H:ℝ)*y) = r at e ⊢
  have pn : (x.H:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne x.H
  have ye : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  norm_num at e
  field_simp at e
  apply (starRingEnd ℂ).injective
  simp
  linear_combination - e

def a (n : ℕ+) := x.coeff n * cexp (-ht n / 2)

lemma growth : ∃ C, ∀ n, Tab (x.a n) (C + ht n / 2) := by
  obtain ⟨C,c⟩ := (x.fits.cusp.mono (gamma_le_gamma1 _)).bound_two
  refine ⟨2*π + C, fun n => ?_⟩
  have pos : (0 : ℝ) < n := by positivity
  have raw : Tab (x.coeff n) (2*π + C + ht n) := by
    refine (x.fits.cusp.controlled.qcoef_le zero_lt_one x.fits.cusp.invariant.period_one'
      n (B:=C*n) (inv_pos.mpr pos) ?_).trans ?_
    · intro z hz
      apply (div_le_iff₀ pos).mp
      rw [div_eq_mul_inv,← hz]
      exact c z
    · rw [Real.exp_add,Real.exp_add,exp_ht,mul_inv_cancel₀ pos.ne',mul_one,div_one,mul_assoc]
      gcongr
      exact le_fee C
  refine (raw.mul (tab_exp _)).mono ?_
  rw [Complex.div_ofNat_re,Complex.neg_re,Complex.ofReal_re]
  linarith

lemma qexp {y : ℝ} (hy : 0 < y) :
    HasSum (fun n => x.a n * cexp (ht n/2) * cexp (-2*π*n*y)) (x.axis y) := by
  let z : ℍ := ⟨Complex.I*y,by simp [hy]⟩
  rw [x.axis_of z rfl]
  refine listFrom (x.fits.q z) PNat.val Subtype.val_injective ?_ ?_
  · intro n nz
    rcases n.eq_zero_or_pos with rfl | pos
    · simp [x.fits.const] at nz
    · exact ⟨⟨n,pos⟩,rfl⟩
  · intro n
    rw [a,mul_assoc (x.coeff _),← Complex.exp_add,neg_div,neg_add_cancel,
      Complex.exp_zero,mul_one]
    rw [coeff,Function.Periodic.qParam,← Complex.exp_nat_mul]
    congr 2
    simp [z]
    linear_combination -(2*π*n*y : ℂ) * Complex.I_sq

lemma hecke (p : Nat.Primes) (n : ℕ+) :
    x.a (pp p * (pp p * n)) =
      x.a (pp p) * x.a (pp p * n) - x.det p * x.a n := by
  have e :
      (p.val : ℂ) * cexp (-ht (pp p * (pp p * n))/2) = cexp (-ht n / 2) := by
    rw [show (p.val : ℂ) = cexp (ht (pp p)) from (cexp_ht (pp p)).symm,
      ← Complex.exp_add,ht_mul,ht_mul]
    push_cast
    congr 1; ring
  have raw := (x.action p).rule (p*n.val)
  rw [_root_.ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ p.prop.pos] at raw
  simp only [a,PNat.mul_coe]
  rw [mul_mul_mul_comm (x.coeff _) _ (x.coeff _), ← Complex.exp_add,
    show -(ht (pp p):ℂ) / 2 + -(ht (pp p*n):ℂ) / 2 =
      -ht (pp p * (pp p*n))/2 by rw [ht_mul (pp p) (pp p*n)]; push_cast; ring, ← e]
  rw [show (pp p).val = p.val from rfl, eq_sub_of_add_eq raw]
  ring

def globe : Globe where
  N := ⟨x.H,x.fits.pos⟩
  a := x.a
  det := x.det
  one := by simp [a,coeff,x.one]
  mult {m n} cp := by
    simp only [a,ht_mul,Complex.ofReal_add,PNat.mul_coe]
    rw [x.mult _ _ n.pos ((PNat.coprime_coe ..).mpr cp.symm),
      mul_mul_mul_comm (x.coeff _) (cexp _) (x.coeff _), ← Complex.exp_add]
    congr 2
    ring
  hecke p k := by
    rw [pow_succ',pow_succ',x.hecke]
  growth := x.growth
  root := -(conj x.factor)
  root_norm := by simp [x.norm_factor]
  f := x.axis
  qexp := x.qexp
  fricke := x.fricke

end Point
end Targets
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Crown
