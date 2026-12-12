module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SignCharacter
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FullMonodromy
import OAI.NumberTheory.Transcendence.IteratedPeriods.BlockUnitaryFrames
import OAI.Analysis.GradedUnitaryMatrices

/-!
# Sign twist
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open KaehlerDifferential

local notation "ml" => GeneralLinearGroup.map

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

namespace Sign

variable (a : H.Aˣ)

def epsUnit (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) : ℤˣ :=
  (show IsUnit (eps a s t r) by rcases eps_cases a s t r with h|h <;> simp [h]).unit

lemma map_eps (s t r) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : GL n A) :
    ml f (epsUnit a s t r • M) = epsUnit a s t r • ml f M :=
  Units.ext (Matrix.map_smul f (eps a s t r) (map_zsmul f _) _)

def arithmeticSystem (V : ArithmeticSystem 2 H n) : ArithmeticSystem 2 H n where
  tr s t r := epsUnit a s t r • V.tr s t r
  shift s t e := epsUnit a s t (H.dock e) • V.shift s t e
  continuous_tr s t := by
    let F (k : ℤ) : GL n ℚ_[2] := if k = 1 then 1 else -1
    refine (((locallyConstant_eps a s t).comp F).continuous.mul (V.continuous_tr s t)).congr ?_
    intro r
    apply Units.ext
    change (F (eps a s t r) * _).val = eps a s t r • (V.tr s t r).val
    rw [Units.val_mul]
    rcases eps_cases a s t r with e|e <;> simp [F,e]
  tr_trans s t v r p := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_smul, V.tr_trans s t]
    rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
    exact congrArg (· • _) (Units.ext (eps_trans a s t r v p))
  tr_sail s t p := by
    rw [show epsUnit a s t _ = 1 from Units.ext (eps_sail a s t p), one_smul, V.tr_sail]
  tr_dock s t e := by rw [map_eps, V.tr_dock]

/-- dlog(sqrt a). -/
def form : Ω[H.A⁄ℚ] :=
  (algebraMap ℚ H.A (1/2) * (a⁻¹).val) • D ℚ H.A a.val

lemma root_der (g : Plot H) :
    HasDerivAt (fun z => root a (g.pt z)) (root a (g.pt 0) * g.hit (form a)) 0 := by
  let c := root a (g.pt 0)
  let φ := H.eval (g.pt 0)
  have n : c ≠ 0 := root_ne a _
  have d : HasDerivAt (fun z : ℂ => z ^ 2) (2 * c) c := by
    simpa using hasDerivAt_pow 2 c
  have rat : φ (algebraMap ℚ H.A (1/2)) = 1/2 :=
    (DFunLike.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℚ H.A))
      (algebraMap ℚ ℂ)) _).trans (by simp)
  have ei : φ (a⁻¹).val = (c^2)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    unfold c; rw [root_sq, ← map_mul, Units.inv_mul, map_one]
  have cont : ContinuousAt (fun z => root a (g.pt z)) 0 :=
    (continuous_root a).continuousAt.comp g.cont
  refine (HasDerivAt.of_comp_left cont d (g.der a.val) (mul_ne_zero (by norm_num) n)
    (Filter.Eventually.of_forall fun z => root_sq a _)).congr_deriv ?_
  rw [form, LinearMap.map_smulₛₗ, map_mul, rat, ei, smul_eq_mul]
  change _ = c * _
  field_simp

end Sign

namespace Coeff

open Sign

variable (V : Coeff H n) (a : H.Aˣ)

def twist : Coeff H n :=
  { V with
    toArithmeticSystem := arithmeticSystem a V.toArithmeticSystem
    P := fun s => Units.mk0 _ (root_ne a s) • V.P s
    J := a • V.J
    omega := V.omega + diagonal (fun _ => form a) }

lemma twist_toArithmeticSystem : (V.twist a).toArithmeticSystem = arithmeticSystem a V.toArithmeticSystem := rfl
lemma twist_tr (s t r) :
    ((V.twist a).tr s t r).val = eps a s t r • (V.tr s t r).val := rfl
lemma twist_shift (s t e) :
    ((V.twist a).shift s t e).val = eps a s t (H.dock e) • (V.shift s t e).val := rfl

lemma twist_w : (V.twist a).w = V.w := rfl
lemma twist_grade : (V.twist a).grade = V.grade := rfl
lemma twist_B : (V.twist a).B = V.B := rfl
lemma twist_c : (V.twist a).c = V.c := rfl

lemma twist_P (s) : ((V.twist a).P s).val = root a s • (V.P s).val := rfl
lemma twist_P_inv (s) : (((V.twist a).P s)⁻¹).val = (root a s)⁻¹ • ((V.P s)⁻¹).val := rfl
lemma twist_J : (V.twist a).J.val = a.val • V.J.val := rfl

lemma twist_omega : (V.twist a).omega = V.omega + diagonal (fun _ => form a) := rfl

lemma twist_conn {R : Type} [CommRing R] {x : H.A →+* R} (v : Ω[H.A⁄ℚ] →ₛₗ[x] R) :
    (V.twist a).omega.map v = V.omega.map v + v (form a) • 1 := by
  ext i j
  by_cases e : i = j <;> simp [twist_omega, e]

lemma twist_flag (s) : (V.twist a).flag s = V.flag s := by
  have u : IsUnit (root a s • (1 : Matrix n n ℂ)) :=
    (Units.mk0 _ (root_ne a s) • (1 : GL n ℂ)).isUnit
  rw [flag, flag, twist_grade, twist_P, show root a s • (V.P s).val =
    (V.P s).val * (root a s • 1) by rw [Matrix.mul_smul, mul_one], push_mul,
    OAI.NumberTheory.Transcendence.IteratedPeriods.push_standardFiltration_of_shiftGE u (ShiftGE.one.smul _)]

variable {V}

lemma Good.twist (h : V.Good) (a : H.Aˣ) : (V.twist a).Good where
  P_eq s t e := by
    apply Units.ext
    rw [Units.val_mul, twist_P, twist_P, root_dock a s t e, h.P_eq s t e,
      Units.val_mul, mul_smul, Int.cast_smul_eq_zsmul]
    change _ = (ml (algebraMap ℚ ℂ) (epsUnit a s t (H.dock e) • V.shift s t e)).val * _
    rw [map_eps, Units.val_smul, Matrix.smul_mul, Matrix.mul_smul]
    rfl
  anti s := by rw [twist_flag]; exact h.anti s
  sign := h.sign
  pol s := by
    rw [twist_P, twist_J, twist_B, twist_c, transpose_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, h.pol, smul_smul, ← sq,
      root_sq, Matrix.map_smul' _ _ _ (map_mul _), smul_comm]
  integral s t r := by
    obtain ⟨M,he⟩ := h.integral s t r
    exact ⟨epsUnit a s t r • M, (map_eps ..).trans (congrArg (_ • ·) he)⟩
  bettiIntegral s t e := by
    obtain ⟨M,he⟩ := h.bettiIntegral s t e
    exact ⟨epsUnit a s t (H.dock e) • M, (map_eps ..).trans (congrArg (_ • ·) he)⟩
  fits g i j := by
    refine ((root_der a g).mul (h.fits g i j)).congr_deriv ?_
    rw [twist_P, twist_conn, Matrix.smul_mul, mul_add, Matrix.mul_smul, mul_one]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  griff i j w := by
    rw [twist_grade] at w
    have e : i ≠ j := by rintro rfl; omega
    simp [twist_omega, h.griff i j w, e]
  moderate := by
    intro X _ _ _ x hc hs g hg
    obtain ⟨p,q⟩ := h.moderate x hc hs g hg
    have r : g.Bound (fun t => root a (x t)) :=
      .of_sq ((hg a.val).congr (fun _ => (root_sq ..).symm))
    have ir : g.Bound (fun t => (root a (x t))⁻¹) := by
      apply Growth.Bound.of_sq
      refine (hg (a⁻¹).val).congr (fun t => ?_)
      rw [inv_pow, root_sq]
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, Units.inv_mul, map_one]
    exact ⟨fun i j => r.mul (p i j), fun i j => ir.mul (q i j)⟩

open FlagGeneration.CurveDetection

lemma twist_rich (h : Rich V.toArithmeticSystem) : Rich (V.twist a).toArithmeticSystem := by
  unfold Rich at *
  apply top_unique
  rw [← h]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s,t,e,rfl⟩
  have hf : ((V.twist a).shift s t e).val.map (algebraMap ℚ ℂ) ∈
      Submodule.span ℂ {M | ∃ s t e,
        ((V.twist a).shift s t e).val.map (algebraMap ℚ ℂ) = M} :=
    Submodule.subset_span ⟨s,t,e,rfl⟩
  rw [twist_shift, Matrix.map_smul _ _ (map_zsmul (algebraMap ℚ ℂ) _)] at hf
  rcases eps_cases a s t (H.dock e) with u|u
  · simpa only [u, one_smul] using! hf
  · simpa only [u, neg_smul, one_smul, neg_neg] using! Submodule.neg_mem _ hf

end Coeff

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
