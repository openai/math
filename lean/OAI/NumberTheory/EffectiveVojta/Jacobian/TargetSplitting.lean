module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.TargetDigits
import OAI.NumberTheory.EffectiveVojta.Jacobian.BasePowers
import OAI.NumberTheory.ABC.Witt.AxisPowers
import OAI.NumberTheory.ABC.Witt.Bounds

/-!
# Degree and energy bounds for division by a base power

Divide by the `L`-th power of `basePower` in the digit base coordinate.
The degree away from the base ignores this coordinate. Together with the
energy bound, it controls the degree of the remainder because high powers
in the base slot have been removed.

We adjust the term at the threshold to make the remainder vanish at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {s p : ℕ} {ι : Type} {D E D' E' : ℝ}

/-- Joint degree and energy bounds in units of `lastWeight`. -/
public structure DegreeEnergyBounds (D E : ℝ) (f : WP ι s (ZMod p)) : Prop where
  deg : Deg (wt p) (D * lastWeight p s) f
  en : Deg (energy p) (E * lastWeight p s) f

namespace DegreeEnergyBounds

public section

variable {f g : WP ι s (ZMod p)}

lemma mono (h : DegreeEnergyBounds D E f) (hd : D ≤ D') (he : E ≤ E') : DegreeEnergyBounds D' E' f :=
  ⟨h.deg.mono (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)),
    h.en.mono (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))⟩

lemma add (h : DegreeEnergyBounds D E f) (k : DegreeEnergyBounds D E g) : DegreeEnergyBounds D E (f + g) :=
  ⟨h.deg.add k.deg, h.en.add k.en⟩

lemma sub (h : DegreeEnergyBounds D E f) (k : DegreeEnergyBounds D E g) : DegreeEnergyBounds D E (f - g) :=
  ⟨h.deg.sub k.deg, h.en.sub k.en⟩

lemma mul (h : DegreeEnergyBounds D E f) (k : DegreeEnergyBounds D' E' g) : DegreeEnergyBounds (D + D') (E + E') (f * g) :=
  ⟨by rw [add_mul]; exact h.deg.mul k.deg,
    by rw [add_mul]; exact h.en.mul k.en⟩

lemma sum {α : Type} [Fintype α] {F : α → WP ι s (ZMod p)}
    (h : ∀ i, DegreeEnergyBounds D E (F i)) : DegreeEnergyBounds D E (∑ i, F i) :=
  ⟨Deg.sum fun i _ => (h i).deg, Deg.sum fun i _ => (h i).en⟩

end

/-! ## Splitting -/

private lemma support_rem {σ : Type} {f : MvPolynomial σ (ZMod p)} {v : σ} {n : ℕ}
    {m : σ →₀ ℕ} (hm : m ∈ (modMonomial f (Finsupp.single v n)).support) :
    m ∈ f.support ∧ m v ≤ n := by
  rw [mem_support_iff] at hm
  have h : ¬ Finsupp.single v n ≤ m := fun h => hm (coeff_modMonomial_of_le f h)
  rw [coeff_modMonomial_of_not_le f h] at hm
  rw [Finsupp.single_le_iff] at h
  exact ⟨mem_support_iff.mpr hm, le_of_not_ge h⟩

variable [NeZero s]

private lemma compare (p : ℕ) (m : Option ι × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m ≤ m (none, 0) +
      (Finsupp.weight (scaledWt p away) m + Finsupp.weight (energy p) m) := by
  classical
  have h : (m (none, 0) : ℝ) = Finsupp.weight (Pi.single (none, 0) 1) m := by
    rw [Finsupp.weight_single_index, nsmul_eq_mul, mul_one]
  rw [h, ← weight_add, ← weight_add]
  apply weight_mono
  rintro ⟨_ | i, k⟩
  · by_cases h : k = 0
    · simp [h, wt, energy, scaledWt, away]
    · have hk : k.val ≠ 0 := by simpa
      simpa [h, energy, scaledWt, away] using
        le_mul_of_one_le_left (wt_nonneg p ((none : Option ι), k))
          (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk))
  · simp [scaledWt, away, energy_nonneg]

local notation "R" => WP (Option ι) s (ZMod p)
local notation "θ" => basePower p s (ι := Option ι) none

private lemma divide {f : R} (h : DegreeEnergyBounds D E f)
    (ha : Deg (scaledWt p away) (E * lastWeight p s) f) (L : ℕ) :
    ∃ r q : R, DegreeEnergyBounds (L + (E + E)) E r ∧ DegreeEnergyBounds D E q ∧ f = r + θ ^ L * q := by
  let v := Finsupp.single ((none : Option ι), (0 : Fin s)) (lastWeight p s * L)
  refine ⟨modMonomial f v, divMonomial f v, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro m hm
    obtain ⟨hm', low⟩ := support_rem hm
    rw [add_mul, add_mul, mul_comm (L : ℝ)]
    exact (compare p m).trans
      (add_le_add (by exact_mod_cast low) (add_le_add (ha m hm') (h.en m hm')))
  · exact fun m hm => h.en m (support_rem hm).1
  · exact (h.deg.divMonomial _).mono (sub_le_self _
      (weight_nonneg (wt_nonneg p) _))
  · exact (h.en.divMonomial _).mono (sub_le_self _
      (weight_nonneg (energy_nonneg p) _))
  · rw [basePower, ← pow_mul, X_pow_eq_monomial]
    exact (modMonomial_add_divMonomial f v).symm

/-- Split at threshold `L` with remainder zero at the target. -/
public lemma split [Fact p.Prime] {f : R} (h : DegreeEnergyBounds D E f)
    (ha : Deg (scaledWt p away) (E * lastWeight p s) f) (hd : 0 ≤ D) (he : 0 ≤ E) (L : ℕ)
    {x : Option ι → ℤ} (hx : (x none : ZMod p) ≠ 0) :
    ∃ r q : R, DegreeEnergyBounds (L + (E + E)) E r ∧ DegreeEnergyBounds D E q ∧
      waeval (center p s x) r = 0 ∧ f = r + θ ^ L * q := by
  obtain ⟨r, q, hr, hq, eq⟩ := divide h ha L
  let c := waeval (center p s x) r / (x none : ZMod p) ^ L
  refine ⟨r - C c * θ ^ L, q + C c, hr.sub ?_, hq.add ?_, ?_, ?_⟩
  · have cost : DegreeEnergyBounds L 0 (C c * θ ^ L) := by
      refine ⟨((deg_basePower _ _ _).pow L).C_mul _, ?_⟩
      simpa [energy] using ((deg_basePower_of_weight p s (energy p) (ι := Option ι) none).pow L).C_mul c
    exact cost.mono (le_add_of_nonneg_right (add_nonneg he he)) he
  · exact ⟨Deg.C (by positivity), Deg.C (by positivity)⟩
  · rw [map_sub, map_mul, map_pow, eval_basePower]
    simp [c, pow_ne_zero L hx]
  · rw [eq, mul_add, mul_comm _ (C c)]
    abel

end DegreeEnergyBounds
end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
