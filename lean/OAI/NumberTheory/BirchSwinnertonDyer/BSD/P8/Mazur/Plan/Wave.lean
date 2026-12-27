module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Deck
import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# A row times the logarithm matrices: uniqueness and lifting

The logarithm matrices send a pair of Iwasawa coordinates to two waves related by a cyclotomic recurrence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)
open Common P6
open scoped PowerSeries.WithPiTopology _root_.Matrix

variable {p : Primes}
variable (s : Plan p)

section
variable {R : Type} [CommRing R]

def v (t : R) (n : ℕ) : (Fin 2 → R) →ₗ[R] R :=
  (LinearMap.proj 0).comp (H p s.a t n).vecMulLinear

def w (t : R) (n : ℕ) : (Fin 2 → R) →ₗ[R] R :=
  (LinearMap.proj 1).comp (H p s.a t n).vecMulLinear

variable (t : R) (n : ℕ) (u : Fin 2 → R)

lemma v_zero : s.v t 0 u = -u 1 := by
  change (u ᵥ* H p s.a t _) 0 = _
  simp [H, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma w_zero : s.w t 0 u = u 0 - s.a * u 1 := by
  change (u ᵥ* H p s.a t _) 1 = _
  simp [H, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm, sub_eq_add_neg]

lemma v_step : s.v t (n+1) u = s.a * s.v t n u - s.w t n u := by
  change (u ᵥ* H p s.a t _) 0 = _
  rw [H, ← Matrix.vecMul_vecMul, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two]
  change s.v t n u * _ + s.w t n u * (-1) = _
  simp [mul_comm, sub_eq_add_neg]

lemma w_step : s.w t (n+1) u = phi p t n * s.v t n u := by
  change (u ᵥ* H p s.a t _) 1 = _
  rw [H, ← Matrix.vecMul_vecMul, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two]
  change s.v t n u * phi p t n + s.w t n u * 0 = _
  rw [mul_zero, add_zero, mul_comm]

lemma begin_pair (x y : R) : ∃ u, s.v t 0 u = x ∧ s.w t 0 u = y := by
  refine ⟨![y + s.a * (-x), -x], ?_, ?_⟩ <;> simp [v_zero, w_zero]

lemma poly_step : idealPoly p t (n+1) = idealPoly p t n * phi p t n := by
  rw [idealPoly, idealPoly, phi, mul_geom_sum, pow_succ p.val, pow_mul]

lemma place (x y : R) :
    ∃ u, s.v t n u = idealPoly p t n * x ∧ s.w t n u = idealPoly p t n * y := by
  induction n generalizing x y with
  | zero => exact s.begin_pair ..
  | succ n ih =>
    obtain ⟨u, h, h'⟩ := ih y (s.a * y - phi p t n * x)
    exact ⟨u, by rw [v_step, h, h', poly_step]; ring,
      by rw [w_step, h, poly_step]; ring⟩

lemma parity (ha : s.a = 0) (i : Fin 2) (hi : u i = 0) :
    ((n+1)%2 = i.val → s.v t n u = 0) ∧ (n%2 = i.val → s.w t n u = 0) := by
  induction n with
  | zero =>
    fin_cases i <;> simp [v_zero, w_zero, ha] <;> exact hi
  | succ n ih =>
    exact ⟨fun h => by rw [v_step, ih.2 (by omega), ha]; simp,
      fun h => by rw [w_step, ih.1 h, mul_zero]⟩

lemma vw_cont [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (s.v t n) ∧ Continuous (s.w t n) := by
  induction n with
  | zero =>
    rw [show ⇑(s.v t 0) = _ from funext (s.v_zero t), show ⇑(s.w t 0) = _ from funext (s.w_zero t)]
    constructor <;> fun_prop
  | succ n ih =>
    rw [show ⇑(s.v t (n+1)) = _ from funext (s.v_step t n),
      show ⇑(s.w t (n+1)) = _ from funext (s.w_step t n)]
    exact ⟨(continuous_const.mul ih.1).sub ih.2, continuous_const.mul ih.1⟩

end

abbrev Lines (p : Primes) := Fin 2 → Ω p

def crop (k : ℕ) (u : Lines p) : Row p := fun i => cut k (u i)

lemma crop_vw (k n : ℕ) (u : Lines p) :
    cut k (s.v (lab s.g) n u) = s.v (eta p k s.g) n (crop k u) ∧
    cut k (s.w (lab s.g) n u) = s.w (eta p k s.g) n (crop k u) := by
  induction n with
  | zero => simp [v_zero, w_zero, crop]
  | succ n ih => simp [v_step, w_step, phi, cut_lab, ih]

/-! Branch uniqueness. -/

open PowerSeries

lemma const_phi (k n : ℕ) :
    constantCoeff (phi p (eta p k s.g) n) = p.val := by
  simp [phi, s.const_label]

lemma poly_ne (k n : ℕ) :
    idealPoly p (eta p k s.g) n ≠ 0 := by
  induction n with
  | zero => simpa [idealPoly] using s.y_ne k
  | succ n h =>
    rw [poly_step]
    refine mul_ne_zero h fun hz => p_ne (p := p) ?_
    rw [← s.const_phi k n, hz, map_zero]

/-- Even the first wave column at all levels determines the pair. -/
lemma eq_zero_of_v (k : ℕ) (u : Row p)
    (h : ∀ n, idealPoly p (eta p k s.g) n ∣ s.v (eta p k s.g) n u) :
    u = 0 := by
  let t := eta p k s.g
  choose x hx using h
  have recu (n) : x n = s.a * x (n+1) - phi p t (n+1) * x (n+2) := by
    have e := s.v_step t (n+1) u
    rw [w_step, hx, hx, hx, poly_step (n := n+1), poly_step (n := n)] at e
    apply mul_left_cancel₀ (s.poly_ne k (n+1))
    rw [poly_step (n := n)]
    linear_combination e
  let m : Ideal (Λ p) := RingHom.ker (PadicInt.toZMod.comp constantCoeff)
  have van (n) : x n = 0 := by
    rw [← Ideal.mem_bot, ← m.iInf_pow_eq_bot_of_isDomain (RingHom.ker_ne_top _),
      Ideal.mem_iInf]
    intro j
    induction j generalizing n with
    | zero => simp
    | succ j ih =>
      rw [recu, pow_succ']
      refine sub_mem (Ideal.mul_mem_mul ?_ (ih _)) (Ideal.mul_mem_mul ?_ (ih _))
      · rw [RingHom.mem_ker, map_intCast, residue_a]
      · rw [RingHom.mem_ker, RingHom.comp_apply, const_phi, map_natCast, ZMod.natCast_self]
  have zero (n) : s.v t n u = 0 := by rw [hx, van, mul_zero]
  have z := zero 1
  rw [v_step, zero, w_zero] at z
  have z' := zero 0
  rw [v_zero, neg_eq_zero] at z'
  rw [z', mul_zero, sub_zero, zero_sub, neg_eq_zero] at z
  funext i
  fin_cases i
  · exact z
  · exact z'

abbrev RHS (p : Primes) := (n : ℕ) → Chars p n → Sky p → ℂ

abbrev Dn := D (dial p) s.a

abbrev Pass (k : ℕ) (r : RHS p) :=
  Matches (dial p) (j p) (eta p) s.a s.g k r

lemma pass_iff (k : ℕ) (r : RHS p) (u : Row p) :
    s.Pass k r u ↔ ∀ n (χ : Chars p (n+1)) ev, Tests (j p) (eta p k) χ ev →
      ev (s.v (eta p k s.g) n u) = r _ χ (s.Dn (n+1)) ∧
      ev (s.w (eta p k s.g) n u) = r _ χ (s.Dn n) := Iff.rfl

lemma pass_unique {k : ℕ} {r : RHS p} {u y : Row p}
    (hu : s.Pass k r u) (hy : s.Pass k r y) : u = y := by
  rw [pass_iff] at hu hy
  refine sub_eq_zero.mp (s.eq_zero_of_v k _ (fun n => s.tests_dvd _ _ _ ?_))
  intro χ ev he
  rw [map_sub, map_sub, (hu _ χ ev he).1, (hy _ χ ev he).1, sub_self]

lemma cut_ext {x y : Ω p} (h : ∀ k, cut k x = cut k y) : x = y := by
  apply (split p).cut_inj
  intro τ
  rw [← ZMod.natCast_zmod_val τ]
  exact h τ.val

lemma lines_ext {u y : Lines p}
    (h : ∀ n b, mass (n+1) b (s.v (lab s.g) n u) = mass (n+1) b (s.v (lab s.g) n y)) :
    u = y := by
  funext i
  refine cut_ext fun k => ?_
  have : crop k (u - y) = 0 := by
    refine s.eq_zero_of_v k _ fun n => ?_
    have d : idealPoly p (lab s.g) n ∣ s.v (lab s.g) n (u-y) := by
      rw [mass_ker]
      intro b
      rw [map_sub, map_sub, h, sub_self]
    have eq := map_dvd (cut k) d
    rwa [idealPoly, map_sub, map_pow, cut_lab, map_one, (s.crop_vw ..).1] at eq
  rw [← sub_eq_zero, ← map_sub]
  exact congrFun this i

/-- Bottom trace relation on both columns. -/
def Links (u : Lines p) : Prop :=
  lab s.g - 1 ∣ ((s.a : Ω p) - 2) * s.w (lab s.g) 0 u - tame p * s.v (lab s.g) 0 u

lemma links_iff (u : Lines p) :
    s.Links u ↔
    ∀ b : Deck p 1,
      (s.a - 2) * mass 1 b (s.w (lab s.g) 0 u) =
        ∑ c, mass 1 c (s.v (lab s.g) 0 u) := by
  rw [Links, zero_mass]
  refine forall_congr' fun b => ?_
  rw [map_sub, sub_eq_zero, mass_tame s.odd]
  have eq (x : Ω p) : (s.a - 2) * x = ((s.a : Z p) - 2) • x := by
    rw [Algebra.smul_def, map_sub, map_intCast, map_ofNat]
  rw [eq, map_smul, smul_eq_mul]

abbrev Test (k : ℕ) (u : Row p) := ImageTest s.a k u

lemma test_iff (k : ℕ) (u : Row p) :
    s.Test k u ↔
    eta p k s.g - 1 ∣
      (cut k ((s.a : Ω p) - 2)) * (u 0 - cut k s.a * u 1) -
        cut k (tame p) * (-u 1) := by
  change (s.a - 2) * constantCoeff (u 0) =
    ((s.a - 2) * s.a - bonus p k) * constantCoeff (u 1) ↔ _
  rw [y_dvd, cut_tame s.odd]
  simp only [map_neg, map_sub, map_mul, constantCoeff_C, map_intCast, map_ofNat]
  constructor <;> intro h <;> linear_combination h

lemma test_crop (k : ℕ) (u : Lines p) (h : s.Links u) :
    s.Test k (crop k u) := by
  rw [Links, w_zero, v_zero] at h
  rw [test_iff]
  simpa only [map_neg, map_sub, map_mul, map_one, cut_lab, crop] using map_dvd (cut k) h

lemma crop_exists (k : ℕ) (y : Row p) (h : s.Test k y) :
    ∃ u : Lines p, s.Links u ∧ crop k u = y := by
  obtain ⟨half, eq⟩ := s.unit_two.exists_right_inv
  let f : Λ p →ₗ[Λ p] Ω p :=
    (fold k).comp (LinearMap.mulLeft _ half)
  have left (a : Ω p) (x : Λ p) : f (cut k a * x) = a * f x := by
    change fold k (half * _) = _
    rw [mul_left_comm]
    exact (split p).fold_mul k a _
  refine ⟨fun i => f (y i), ?_, ?_⟩
  · rw [Links, w_zero, v_zero]
    rw [test_iff, ← cut_lab, ← map_one (cut k), ← map_sub] at h
    obtain ⟨z, hz⟩ := h
    refine ⟨f z, ?_⟩
    have h' := congrArg f hz
    rwa [map_sub, left, left, left, map_sub, left, map_neg] at h'
  · funext i
    calc
      _ = 2 * (half * y i) := (split p).cut_fold k _
      _ = _ := by rw [← mul_assoc, eq, one_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan
