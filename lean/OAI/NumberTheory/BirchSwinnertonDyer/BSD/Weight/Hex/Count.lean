module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Count estimate

Finite-field estimate in the Hex argument. The cut has a nearest-neighbour
quadratic part on blocks of `d` coordinates, with perturbation separate in
factors. We work directly with complex-valued transfer, with real
energy. This supports complex weights; for pure point counting the transfer
itself can stay real. The step that supplies the Fourier-type norm isometry is direct
orthogonality of shifted kernels in `corr_zero`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex

open Finset
open scoped ComplexConjugate

variable {d : ℕ}

section Poly

variable {R S : Type} [CommRing R] [CommRing S]

/-- Nearest-neighbour sum on vectors `v`, with initial point `z`:
`z⋅v₀ + v₀⋅v₁ + ...`. -/
@[expose] public def cross : {r : ℕ} → (Fin d → R) → (Fin r → Fin d → R) → R
  | 0, _, _ => 0
  | _+1, z, v => (z ⬝ᵥ v 0) + cross (v 0) (fun i => v i.succ)

public lemma map_cross (f : R →+* S) {r : ℕ} (z : Fin d → R)
    (v : Fin r → Fin d → R) :
    f (cross z v) = cross (f ∘ z) (fun i => f ∘ v i) := by
  induction r generalizing z with
  | zero => simp [cross]
  | succ r ih => rw [cross, map_add, ih, cross, f.map_dotProduct]

end Poly

section

variable {F : Type} [Field F] [Fintype F]

local notation "V" => (Fin d → F)

private lemma translate {G : Type} [AddGroup G] [Fintype G] {M : Type} [AddCommMonoid M]
    (a : G) (f : G → M) :
    ∑ x, f (x + a) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight a) f

private lemma ortho (f : F → ℂ) (hf : ∑ x, f x = 0) (a : F)
    {v : V} (hv : v ≠ 0) :
    ∑ z, f ((z ⬝ᵥ v) + a) = 0 := by
  obtain ⟨i, hi : v _ ≠ 0⟩ := Function.ne_iff.mp hv
  have ht (x : F) : ∑ z, f ((z ⬝ᵥ v) + a) = ∑ z, f (x + ((z ⬝ᵥ v) + a)) := by
    rw [← translate (Pi.single i (x / v i))]
    simp_rw [add_dotProduct, single_dotProduct, div_mul_cancel₀ _ hi]
    refine sum_congr rfl fun z _ => ?_
    rw [add_comm (z ⬝ᵥ v), add_assoc]
  suffices ∑ _x : F, ∑ z, f ((z ⬝ᵥ v) + a) = 0 by simpa using this
  rw [sum_congr rfl (fun x _ => ht x), sum_comm]
  simp_rw [translate, hf]
  rw [sum_const_zero]

private def corr (g : (Fin d → F) → F → ℂ) (v w : Fin d → F) :=
  ∑ (z : Fin d → F), ∑ e, g v (e + z ⬝ᵥ v) * conj (g w (e + z ⬝ᵥ w))

private lemma corr_zero (g : V → F → ℂ) (hg : ∀ v, ∑ e, g v e = 0)
    {v w} (h : v ≠ w) :
    corr g v w = 0 := by
  calc
    _ = ∑ z, ∑ e, g v ((z ⬝ᵥ (v-w)) + e) * conj (g w e) := by
      refine sum_congr rfl fun z _ => ?_
      rw [← translate (-(z ⬝ᵥ w))]
      refine sum_congr rfl fun e _ => ?_
      rw [dotProduct_sub, show e + -(z ⬝ᵥ w) + z ⬝ᵥ v = (z ⬝ᵥ v) - (z ⬝ᵥ w) + e by ring,
        add_assoc, neg_add_cancel, add_zero]
    _ = 0 := by
      rw [sum_comm]
      simp_rw [← sum_mul, ortho _ (hg _) _ (sub_ne_zero.mpr h), zero_mul, sum_const_zero]

/-- Real energy of a complex wave. -/
@[expose] public def energy (g : V → F → ℂ) : ℝ := ∑ z, ∑ e, ‖g z e‖ ^ 2

private def beam (g : V → F → ℂ) (z : V) (e : F) : ℂ :=
  ∑ v, g v (e + z ⬝ᵥ v)

private lemma energy_beam (g : V → F → ℂ) (hg : ∀ v, ∑ e, g v e = 0) :
    energy (beam g) = (Fintype.card F : ℝ)^d * energy g := by
  apply Complex.ofReal_injective
  calc
    _ = ∑ v, ∑ w, corr g v w := by
      unfold energy beam corr
      simp_rw [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        map_sum, sum_mul_sum]
      conv_lhs =>
        arg 2; ext; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      conv_lhs =>
        arg 2; ext; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      rw [Complex.ofReal_mul, energy, Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_eq_single v (fun w h => corr_zero g hg h.symm)]
      simp_rw [corr, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        translate _ (fun e => ((‖g v e‖ ^ 2:ℝ):ℂ))]
      simp

variable {S : Type*} [Fintype S] (t : S → Fin d → F)

open scoped Classical in
private def shade (l : S → F) (w : S → ℂ) (g : V → F → ℂ) (v : V) (e : F) : ℂ :=
  ∑ x : {x // t x = v}, w x * g v (e + l x)

private lemma shade_zero (l : S → F) (w : S → ℂ) (g : V → F → ℂ) (hg : ∀ v, ∑ e, g v e = 0)
    (v : V) :
    ∑ e, shade t l w g v e = 0 := by
  unfold shade
  rw [sum_comm]
  simp_rw [← mul_sum, translate, hg, mul_zero, sum_const_zero]

private lemma energy_shade (C : ℕ) (ht : ∀ v, Nat.card {x // t x = v} ≤ C)
    (l : S → F) (w : S → ℂ) (g : V → F → ℂ) :
    ∀ (D : ℝ), 0 ≤ D → (∀ x, ‖w x‖ ≤ D) →
    energy (shade t l w g) ≤ ((C : ℝ)*D)^2 * energy g := by
  classical
  intro D hD hw
  unfold energy shade
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  let A := {x // t x = v}
  have hC : (Fintype.card A : ℝ) ≤ C := by
    exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using ht v : Fintype.card A ≤ C)
  calc
    _ ≤ ∑ e, ((Fintype.card A : ℝ)*D^2) * ∑ x : A, ‖g v (e + l x)‖^2 := by
      refine sum_le_sum fun e _ => ?_
      calc
        _ ≤ (∑ x : A, D * ‖g v (e + l x)‖)^2 := by
          gcongr
          refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
          rw [norm_mul]
          gcongr
          exact hw _
        _ ≤ _ := by
          simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => D) (fun x : A => ‖g v (e + l x)‖)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      simp_rw [translate _ (fun e => ‖g v e‖^2)]
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
      rw [show (Fintype.card A:ℝ) * D^2 * Fintype.card A = ((Fintype.card A:ℝ)*D)^2 by ring]
      gcongr

private lemma beam_shade (l : S → F) (w : S → ℂ) (g : V → F → ℂ) (z : V) (e : F) :
    beam (shade t l w g) z e =
    ∑ x, w x * g (t x) (e + z ⬝ᵥ t x + l x) := by
  classical
  unfold beam shade
  rw [← Fintype.sum_fiberwise t (fun x => w x * g (t x) _)]
  refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => ?_
  rw [x.2]

omit [Field F] in
public lemma sq_le_energy (g : V → F → ℂ) (v : V) (b : F) :
    ‖g v b‖^2 ≤ energy g :=
  calc
    _ ≤ ∑ e, ‖g v e‖^2 := single_le_sum (f := fun e => ‖g v e‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ b)
    _ ≤ _ := single_le_sum (f := fun z => ∑ e, ‖g z e‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ v)

/-- One energy step for a complex wave: transport through bounded fibers,
multiply by bounded coefficients, shift (by dot· + offset), then sum. -/
public lemma energy_step (C : ℕ) (ht : ∀ v, Nat.card {x // t x = v} ≤ C)
    (l : S → F) (w : S → ℂ) (D : ℝ) (hD : 0 ≤ D) (hw : ∀ x, ‖w x‖ ≤ D)
    (g : V → F → ℂ) (hg : ∀ v, ∑ e, g v e = 0) :
    energy (fun z e => ∑ x, w x * g (t x) (e + z ⬝ᵥ t x + l x)) ≤
      (Fintype.card F : ℝ)^d * (((C:ℝ)*D)^2 * energy g) := by
  simp_rw [← beam_shade]
  rw [energy_beam _ (shade_zero _ _ _ _ hg)]
  exact mul_le_mul_of_nonneg_left (energy_shade _ _ ht _ _ _ _ hD hw) (by positivity)

open scoped Classical in
/-- The mean-zero count mask; keeps the wave real in the unweighted case. -/
@[expose] public def mask (e : F) : ℝ :=
  1 - if e = 0 then (Fintype.card F : ℝ) else 0

public theorem mask_zero : ∑ e : F, mask e = 0 := by
  classical
  simp [mask, sum_sub_distrib]

public theorem mask_bound : ∑ e : F, mask e ^ 2 ≤ (Fintype.card F : ℝ)^2 := by
  classical
  let q : ℝ := Fintype.card F
  have h (e : F) : mask e ^ 2 = 1 + if e = 0 then q^2 - 2*q else 0 := by
    unfold mask q; split <;> ring
  simp_rw [h]
  simpa [sum_add_distrib, q] using
    (by nlinarith [show 0 ≤ q by unfold q; positivity] : q + (q^2 - 2*q) ≤ q^2)

private def wave {r : ℕ} (l : Fin r → S → F) (z : V) (e : F) : ℂ :=
  ∑ x : Fin r → S, (mask (e + (cross z (t ∘ x) + ∑ i, l i (x i))) : ℂ)

private lemma wave_zero {r : ℕ} (l : Fin r → S → F) (z : V) :
    ∑ e, wave t l z e = 0 := by
  unfold wave
  rw [sum_comm]
  simp_rw [← Complex.ofReal_sum, translate, mask_zero, sum_const_zero, Complex.ofReal_zero]

private lemma wave_nil (l : Fin 0 → S → F) (z : V) (e : F) :
    wave t l z e = mask e := by simp [wave, cross]

private lemma wave_cons {r : ℕ} (l : Fin (r+1) → S → F) :
    wave t l = fun z e => ∑ x, 1 * wave t (fun i => l i.succ) (t x) (e + z ⬝ᵥ t x + l 0 x) := by
  funext z e
  rw [wave, ← Equiv.sum_comp (Fin.consEquiv (fun _ => S)), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [one_mul, wave]
  refine sum_congr rfl fun y _ => ?_
  rw [cross, Fin.sum_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
    Function.comp_def]
  congr 2
  ring

private lemma wave_bound (C : ℕ) (ht : ∀ v, Nat.card {x // t x = v} ≤ C)
    {r : ℕ} (l : Fin r → S → F) :
    energy (wave t l) ≤ (C : ℝ)^(2*r) * (Fintype.card F : ℝ)^(d*(r+1)+2) := by
  induction r with
  | zero =>
    simp_rw [energy, wave_nil, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.mul_zero,
      pow_zero, one_mul, Nat.zero_add, Nat.mul_one]
    rw [pow_add]
    gcongr
    apply mask_bound
  | succ r ih =>
    rw [wave_cons]
    apply le_trans (energy_step t C ht _ (fun _ => 1) 1 zero_le_one (by simp) _ (wave_zero _ _))
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ih _) (by positivity)) (by positivity))
    apply le_of_eq
    ring

end

/-- Hex count discrepancy estimate. -/
public theorem count_bound {F : Type} [Field F] [Finite F] {S : Type} [Finite S]
    (t : S → Fin d → F)
    (C : ℕ) (ht : ∀ v, Nat.card {x // t x = v} ≤ C)
    {r : ℕ} (l : Fin r → S → F) (b : F) :
    ((Nat.card (Fin r → S) : ℝ) - Nat.card F * (Nat.card
        {x : Fin r → S // b + (cross 0 (t ∘ x) + ∑ i, l i (x i)) = 0} : ℝ)) ^ 2 ≤
      (C : ℝ)^(2*r) * (Nat.card F : ℝ)^(d*(r+1)+2) := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite S
  have h := sq_le_energy (wave t l) 0 b
  simp_rw [Nat.card_eq_fintype_card]
  apply le_trans _ (h.trans (wave_bound t C ht l))
  apply le_of_eq
  rw [wave, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  simp_rw [mask]
  rw [sum_sub_distrib, ← sum_filter, Fintype.card_subtype]
  simp [mul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex
