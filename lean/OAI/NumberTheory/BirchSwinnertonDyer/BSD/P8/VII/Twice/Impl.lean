module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Boundary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Parabola.Parabola

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII.Twice


open BSDSpec.P8.VII Polynomial Parabola

variable {F : Type} [Field F] [CharZero F]

private def cubic : Polynomial F :=
  C ((27704766 : F)⁻¹) * (2396968 * X^3 - 3645237 * X^2 - 6647279 * X - 4467402)

private def q0 : Polynomial F :=
  C ((124333584 : F)⁻¹) * (377783 * X + 904139)

private def q1 : Polynomial F :=
  -(C ((5097676944 : F)⁻¹) * (325675 * X + 5214833))

private theorem contact {t : F} (ht : t^2 = 41) :
    cut t ∣ C t * cubic - parabola F := by
  refine ⟨q0 + C t * q1, ?_⟩
  apply Polynomial.funext
  intro x
  simp [cubic, cut, parabola, q0, q1]
  linear_combination ((29*x^2-118*x-15) * (325675*x+5214833) / 5097676944) * ht

private def sumX : F := -696017487 / 678810916
private def prodX : F := 186722512 / 169702729
private def slope : F := -79225006416163 / 725115323824024
private def intercept : F := 7353414842071 / 90639415478003
private def factor : F := 169702729 / 18720830710116

open PairPt

private theorem residual {t : F} (ht : t^2 = 41) :
    quintic F - (C t * cubic)^2 =
      C factor * (cut t * cut (-t) * quad sumX prodX) := by
  apply Polynomial.funext
  intro x
  simp [quintic, cubic, cut, factor, quad, sumX, prodX]
  rw [mul_pow, ht]
  rw [← sub_eq_add_neg, ← sq_sub_sq, mul_pow t, ht]
  ring

private theorem residue (t : F) :
    quad sumX prodX ∣ C t * cubic - lin (t * slope) (t * intercept) := by
  refine ⟨C t * lin (1198484 / 13852383) (-26501102267 / 120303328894), ?_⟩
  apply Polynomial.funext
  intro x
  simp [quad, sumX, prodX, cubic, lin, slope, intercept]
  ring

private def rest (t : F) (ht : t^2 = 41) : PairPt F where
  s := sumX
  t := prodX
  a := t * slope
  b := t * intercept
  dvd := by
    rw [← sub_add_sub_cancel (quintic F) ((C t * cubic)^2), residual ht]
    refine dvd_add (dvd_mul_of_dvd_right (dvd_mul_left ..) _) ?_
    rw [sq_sub_sq]
    exact dvd_mul_of_dvd_right (residue t) _

private theorem contact_rep {t : F} (ht : t^2 = 41) :
    J.α.rep (algebraMap ℚ F) (cut t) (C t * cubic) = R t :=
  J.α.rep_congr _ (contact ht)

private theorem rest_rep {t : F} (ht : t^2 = 41) :
    R t - R (-t) = -rep (rest t ht) := by
  let v := C t * cubic
  have nz := quintic_sub_ne v
  have eq := J.isJac.rep_graph (algebraMap ℚ F) v
  rw [residual ht] at eq nz
  have neg := contact_rep (t := -t) (by rwa [neg_sq])
  rw [map_neg, neg_mul, J.isJac.rep_neg, neg_eq_iff_eq_neg] at neg
  rw [J.α.rep_mul _ nz, J.α.rep_C, zero_add] at eq
  replace nz := right_ne_zero_of_mul nz
  rw [J.α.rep_mul _ nz, J.α.rep_mul _ (left_ne_zero_of_mul nz),
    contact_rep ht, neg, J.α.rep_congr _ (residue t)] at eq
  rw [sub_eq_add_neg]
  exact add_eq_zero_iff_eq_neg.mp eq

def plus : Fin 4 → ℤ := ![0,1,0,0]
def minus : Fin 4 → ℤ := ![27831247556,-28536716967,30622491968,12930073892]

theorem model_P : Model (P : J.pts F) plus := by
  refine ⟨1,one_ne_zero, ?_⟩
  rw [show (P : J.pts F) = onePt (Cpt.seed F) from rfl, κ_onePt]
  funext i
  fin_cases i <;> simp [plus, rim]

theorem P_ne : (P : J.pts F) ≠ 0 := by
  intro h
  obtain ⟨c,-,e⟩ := (model_P (F := F))
  rw [h, κ_zero] at e
  simpa [ori, plus] using congrFun e 1

theorem model_U {t : F} (ht : t^2 = 41) : Model (R t - R (-t)) minus := by
  refine ⟨27831247556, by norm_num, ?_⟩
  rw [rest_rep ht, κ_neg, κ_rep]
  funext i
  fin_cases i <;>
    norm_num [mainVec, rest, minus, fourth, sumX, prodX, slope, mul_pow, ht]

theorem U_ne {t : F} (ht : t^2 = 41) : R t - R (-t) ≠ 0 := by
  intro h
  obtain ⟨c,-,e⟩ := model_U ht
  rw [h, κ_zero] at e
  have := congrFun e 0
  norm_num [ori, minus] at this

theorem prim_plus : Prim plus := by
  intro p hp
  exact ⟨1, fun h => hp.not_dvd_one (by exact_mod_cast (show (p:ℤ) ∣ 1 from h))⟩

theorem prim_minus : Prim minus := by
  intro p hp
  by_contra! h
  apply hp.not_dvd_one
  have e : (p : ℤ) ∣ 1 := by
    rw [show (1 : ℤ) = minus 1 * (-2703369943) + minus 3 * (-5966346640) by decide]
    exact dvd_add ((h 1).mul_right _) ((h 3).mul_right _)
  exact_mod_cast e

theorem size_plus : size plus ≤ 1 := by
  rw [size, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> norm_num [plus]

theorem size_minus : size minus ≤ 30622491968 := by
  rw [size, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> norm_num [minus]

end BSD.P8.VII.Twice

namespace BSD.P8.VII.Twice.Layer

open Parabola Real

private theorem gap_plus : log 352 / 3 < 9 * ((log 4 - log 2 / 3) / 4) := by
  have h : log (352^4 * 2^9) < log (4^27) :=
    log_lt_log (by positivity) (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  push_cast at h
  linarith

private theorem gap_minus : log 30622491968 + log 352 / 3 < 9 * (log 41 - log 2 / 3) := by
  have h : log (30622491968^3 * 352 * 2^9) < log (41^27) :=
    log_lt_log (by positivity) (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow] at h
  push_cast at h
  linarith

variable {F : Type} [Field F] [NumberField F] (w : Layer F) (H : Canonical F)

private theorem gap_apply {n : ℕ} (hn : 3 ≤ n) {x : J.pts F}
    (h₀ : 0 ≤ H.h x) (h : H.h (n • x) < 9 * H.h x) : False := by
  apply not_le.mpr h
  rw [H.nsmul]
  refine mul_le_mul_of_nonneg_right ?_ h₀
  rw [show (9 : ℝ) = 3^2 by norm_num]
  exact_mod_cast Nat.pow_le_pow_left hn 2

variable [IsGalois ℚ F]

theorem anti_lower {x : J.pts F} (hx : x ≠ 0) (e : w.τ • x = -x) :
    log 41 - log 2 / 3 ≤ H.h x := by
  obtain ⟨k,m,p⟩ := w.exists_model (.inr e)
  refine le_trans ?_ (sharpen H w.stable m p).1
  refine sub_le_sub_right (log_le_log (by norm_num) ?_) _
  exact_mod_cast m.size_lower hx 41 (w.boundary m p e)

variable [IsAddTorsionFree (J.pts F)]

theorem inv_lower {x : J.pts F} (hx : x ≠ 0) (e : w.τ • x = x) :
    (log 4 - log 2 / 3) / 4 ≤ H.h x := by
  obtain ⟨k,m,p⟩ := w.exists_model (.inl e)
  have hx' : (2 : ℕ) • x ≠ 0 := fun hz =>
    hx ((nsmul_right_inj (by decide)).mp (hz.trans (smul_zero (2 : ℕ)).symm))
  have hk : 4 ≤ size (δ k) := by
    exact_mod_cast m.doubled.size_lower hx' 4 (four_dvd_δ k)
  have h := (sharpen H w.stable m.doubled (w.stable _ _ m p)).1
  rw [H.nsmul] at h
  push_cast at h
  linarith [log_le_log (by norm_num) hk]

theorem no_division {n : ℕ} (hn : 3 ≤ n) (x : J.pts F) :
    n • x ≠ P ∧ n • x ≠ R w.t - R (-w.t) := by
  obtain ⟨H⟩ := exists_canonical F
  have hp : 0 ≤ log 352 := log_nonneg (by norm_num)
  have hn' : n ≠ 0 := by omega
  constructor <;> intro e
  · have hx : x ≠ 0 := fun hz => P_ne (by rw [← e, hz, smul_zero])
    have fixed : w.τ • x = x := (nsmul_right_inj hn').mp (by
      rw [smul_comm, e]
      exact P_map w.τ.toAlgHom)
    have g := w.inv_lower H hx fixed
    refine gap_apply H hn (x := x) (by linarith [gap_plus]) ?_
    rw [e]
    apply lt_of_le_of_lt (sharpen H w.stable model_P prim_plus).2
    have : log (size plus) ≤ 0 := log_nonpos (size_nonneg _) size_plus
    linarith [gap_plus]
  · have hx : x ≠ 0 := fun hz => U_ne w.sq (by rw [← e, hz, smul_zero])
    have galois (a : F) : w.τ • R a = R (w.τ a) := R_map _ w.τ.toAlgHom
    have anti : w.τ • x = -x := (nsmul_right_inj hn').mp (by
      rw [smul_comm, smul_neg, e, smul_sub, galois, galois, map_neg, w.conj, neg_neg, neg_sub])
    have g := w.anti_lower H hx anti
    have hm : 0 ≤ log 30622491968 := log_nonneg (by norm_num)
    refine gap_apply H hn (x := x) (by linarith [gap_minus]) ?_
    rw [e]
    apply lt_of_le_of_lt (sharpen H w.stable (model_U w.sq) prim_minus).2
    linarith [gap_minus, log_le_log (model_U w.sq).size_pos size_minus]

end BSD.P8.VII.Twice.Layer

end OAI.NumberTheory.BirchSwinnertonDyer
