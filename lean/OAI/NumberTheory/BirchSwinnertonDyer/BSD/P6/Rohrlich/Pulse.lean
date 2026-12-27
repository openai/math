module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Cardinal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Series
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! Pulse and unit translation formula. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

open BSD.Modular Finset
open scoped UpperHalfPlane
open scoped Classical

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℕ)

def pulse (F : ℍ → ℂ) : ℍ → ℂ :=
  ∑ t : band χ B, χ t.val.val • slice 1 t.val.val F

def sweep (t : ZMod q) (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  (q:ℂ)⁻¹ * ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (a.val * -t) *
    F ((a.val.val / (q:ℝ)) +ᵥ z)

lemma pulse_sweep (h : ∀ a : ZMod q, ¬ IsUnit a → ∃ u ∈ band χ B, χ u.val ≠ 1 ∧ u.val*a = a)
    (F : ℍ → ℂ) (z : ℍ) :
    pulse χ B F z = ∑ t : band χ B, χ t.val.val * sweep t.val.val F z := by
  simp only [pulse, slice, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, sweep, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  symm
  refine Fintype.sum_of_injective _ Units.val_injective _ _ ?_ (fun _ => rfl)
  intro a ha
  obtain ⟨u, hu, hn, e⟩ := h a ha
  suffices ∀ c : ℂ, c * 1 = c * χ u.val → c = 0 by
    refine this _ ?_
    rw [mul_one, sum_mul]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight (⟨u, hu⟩ : band χ B)) _ _ ?_
    intro t
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, Units.val_mul, map_mul]
    rw [show a * -(t.val.val * u.val) = a * -t.val.val by linear_combination -t.val.val*e]
    ring
  intro c he
  exact (mul_eq_zero.mp (by rw [mul_sub, he, sub_self] : c * (χ u.val - 1) = 0)).resolve_right
    (sub_ne_zero.mpr hn)

lemma char_power (u : (ZMod q)ˣ) : χ u ^ q.totient = 1 := by
  rw [← ZMod.card_units_eq_totient, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
    Units.val_one, map_one]

private lemma pulse_coeff (n : ZMod q) (x : ℂ) :
    ∑ t : band χ B, χ t.val.val * (if n = t.val.val then x else 0) =
      (q.totient : ℂ)⁻¹ * ∑ i ∈ range q.totient, (χ n)^(1+B*i) * x := by
  simp only [pow_add, pow_one, pow_mul, ← sum_mul, ← mul_sum]
  by_cases h : IsUnit n
  · obtain ⟨u,rfl⟩ := h
    by_cases hu : u ∈ band χ B
    · rw [sum_eq_single (⟨u, hu⟩ : band χ B)]
      · simp only [ite_true, (mem_band ..).mp hu, one_pow, sum_const, card_range, nsmul_eq_mul]
        have : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
        field_simp
      · intro t _ hn
        rw [_root_.ite_eq_right (fun e => hn (Subtype.ext (Units.ext e.symm))), mul_zero]
      · exact fun hn => (hn (mem_univ _)).elim
    rw [sum_eq_zero]
    · rw [geom_sum_eq ((mem_band ..).not.mp hu), pow_right_comm, char_power]
      simp
    · intro t _
      rw [_root_.ite_eq_right (fun e => hu ((Units.ext e : u = t.val).symm ▸ t.property)), mul_zero]
  rw [sum_eq_zero, χ.map_nonunit h]
  · simp
  · intro t _
    rw [_root_.ite_eq_right (fun e => h ⟨_, e.symm⟩), mul_zero]

open Filter Topology

lemma pulse_limit (F : ℍ → ℂ) (a : ℕ → ℂ) (hF : QSeries 1 F a)
    (l : Filter ℍ)
    (h : ∀ i : ℕ, ∃ G,
      QSeries 1 G (fun n => (χ n)^(1+B*i) * a n) ∧ Tendsto G l (𝓝 0)) :
    Tendsto (pulse χ B F) l (𝓝 0) := by
  choose G hG t using h
  have e : pulse χ B F = (q.totient : ℂ)⁻¹ • ∑ i ∈ range q.totient, G i := by
    unfold pulse
    apply (QSeries.sum (fun (t : band χ B) (_ : t ∈ univ) =>
      (hF.slice one_ne_zero t.val.val).smul (χ t.val.val))).ext
    convert (QSeries.sum (s:=range q.totient) (fun i _ => hG i)).smul (q.totient:ℂ)⁻¹ using 1
    ext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact pulse_coeff ..
  rw [e]
  simpa [Pi.smul_def, Finset.sum_apply] using
    (tendsto_finsetSum (range q.totient) (fun i _ => t i)).const_smul ((q.totient:ℂ)⁻¹)

/-- Truncation height. -/
def cut (q : ℕ) : ℝ := (q:ℝ)^(-15/8:ℝ)

lemma cut_pos (q : ℕ) [NeZero q] : 0 < cut q := Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos q) _

def point (y : ℝ) (hy : 0 < y) : ℍ := ⟨y*Complex.I, by simpa⟩

def seat (q : ℕ) [NeZero q] := point (cut q) (cut_pos _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich
