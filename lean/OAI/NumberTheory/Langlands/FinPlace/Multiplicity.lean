module

public import OAI.NumberTheory.Langlands.FinPlace.Valuation
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox

/-! Testing inverse ideal membership on valuations. -/

public section

open NumberField FractionalIdeal
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)}

lemma multiplicity_le_ord (v : FinPlace K) (hI : I ≠ ⊥) {x : 𝓞 K} (hx : x ∈ I) :
    ↑(multiplicity v.asIdeal I) ≤ ord v.Comp (algebraMap K v.Comp x) :=
  (v.mem_pow_iff_ord x _).mp
    (Ideal.le_of_dvd ((v.finiteMultiplicity hI).pow_dvd_iff_le_multiplicity.mpr le_rfl) hx)

lemma exists_ord_multiplicity (v : FinPlace K) (hI : I ≠ ⊥) :
    ∃ x ∈ I, ord v.Comp (algebraMap K v.Comp x) = ↑(multiplicity v.asIdeal I) := by
  let m := multiplicity v.asIdeal I
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ I, x ∉ v.asIdeal ^ (m+1) := by
    by_contra! h
    exact (Nat.lt_succ_self m).not_ge
      ((v.finiteMultiplicity hI).pow_dvd_iff_le_multiplicity.mp (Ideal.dvd_iff_le.mpr h))
  refine ⟨x, hx, le_antisymm ?_ (v.multiplicity_le_ord hI hx)⟩
  rw [v.mem_pow_iff_ord, not_le] at hx'
  revert hx'
  cases ord v.Comp (algebraMap K v.Comp x) with
  | top => simp
  | coe n => norm_cast; omega

lemma integral_iff (x : K) :
    (∃ y : 𝓞 K, (y : K) = x) ↔
      ∀ v : FinPlace K, algebraMap K v.Comp x ∈ integers v.Comp := by
  simp only [mem_integers, Place.norm_algebraMap]
  refine ⟨?_, integral_of_forall _⟩
  rintro ⟨y, rfl⟩ v
  exact v.abv_int_le_one y

lemma mem_inverse_iff (hI : I ≠ ⊥) (x : K) :
    x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ ↔ ∀ v : FinPlace K,
      ↑(-(multiplicity v.asIdeal I : ℤ)) ≤ ord v.Comp (algebraMap K v.Comp x) := by
  rw [mem_inv_iff (by simpa using hI)]
  simp only [mem_coeIdeal, mem_one_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, integral_iff, mem_integers_iff, map_mul, AddValuation.map_mul]
  have hz (m : ℕ) : (↑(-(m : ℤ)) : WithTop ℤ) + ↑m = 0 := by norm_cast; simp
  constructor
  · intro h v
    obtain ⟨y, hy, hy'⟩ := v.exists_ord_multiplicity hI
    have := h y hy v
    rw [← WithTop.add_le_add_iff_right (z := ↑(multiplicity v.asIdeal I))
      (by norm_cast; exact WithTop.coe_ne_top), hz, ← hy']
    exact this
  · intro h y hy v
    exact (hz _).ge.trans (add_le_add (h v) (v.multiplicity_le_ord hI hy))

lemma exists_ord_strong (v : FinPlace K) (z : ℤ) :
    ∃ x : K, ord v.Comp (algebraMap K v.Comp x) = z ∧
      ∀ w : FinPlace K, w ≠ v → algebraMap K w.Comp x ∈ integers w.Comp := by
  let y := (uniformizer v.Comp : v.Comp) ^ z
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr (zpow_ne_zero _ (Units.ne_zero _))
  obtain ⟨x, hx, he⟩ := exists_strong (fun _ : Unit => v) (fun _ _ _ => rfl)
    (fun _ => Metric.ball y ‖y‖) (fun _ => Metric.isOpen_ball)
    (fun _ => ⟨y, Metric.mem_ball_self hy⟩)
  refine ⟨x, ?_, fun w hw => ?_⟩
  · have h : ‖algebraMap K v.Comp x - y‖ < ‖y‖ := by rw [← dist_eq_norm]; exact hx ()
    rw [← (isUnif_uniformizer v.Comp).ord_zpow z, ord_eq_ord]
    rw [sub_eq_add_neg, ← norm_neg y] at h
    simpa only [norm_neg, y] using IsUltrametricDist.norm_eq_of_add_norm_lt_max (h.trans_le (le_max_right ..))
  · rw [mem_integers, Place.norm_algebraMap]
    exact he w (by simpa using hw)

/-- Equality of two systems of nonpositive valuation bounds follows from equality
of the corresponding sets. -/
lemma ord_bounds_unique (f g : FinPlace K → ℕ) (he : ∀ x,
    (∀ v : FinPlace K, ↑(-(f v : ℤ)) ≤ ord v.Comp (algebraMap K v.Comp x)) ↔
    (∀ v : FinPlace K, ↑(-(g v : ℤ)) ≤ ord v.Comp (algebraMap K v.Comp x)))
    (v : FinPlace K) : f v = g v := by
  let P (f : FinPlace K → ℕ) (x : K) :=
    ∀ w : FinPlace K, ↑(-(f w : ℤ)) ≤ ord w.Comp (algebraMap K w.Comp x)
  have H (a b) (h : ∀ x, P a x ↔ P b x) : a v ≤ b v := by
    obtain ⟨x, hx, hx'⟩ := v.exists_ord_strong (-(a v : ℤ))
    have ha : P a x := by
      intro w
      by_cases e : w = v
      · subst w; exact hx.ge
      · refine le_trans ?_ (mem_integers_iff.mp (hx' w e))
        norm_cast; omega
    have := (h x).mp ha v
    rw [hx, WithTop.coe_le_coe] at this
    omega
  exact le_antisymm (H f g he) (H g f fun x => (he x).symm)

end OAI.NumberTheory.Langlands.FinPlace
