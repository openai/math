module

public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
import OAI.NumberTheory.Langlands.PlacesFrobenius

/-!
# Unit determinant of conjugate matrix at unramified places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant

open _root_.NumberField

private lemma nonsingular {R k : Type} [CommRing R] [Field k]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ R)
    (f : ι → R →+* k) (inj : Function.Injective f) :
    (Matrix.of fun i j => f i (b j)).det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have ind : LinearIndependent k (fun i x => f i x) :=
    (linearIndependent_monoidHom R k).comp (fun i => (f i).toMonoidHom)
      (fun i j eq => inj (RingHom.ext (by have h := DFunLike.congr_fun eq; exact h)))
  apply Fintype.linearIndependent_iff.mp ind
  let g : R →+ k :=
    { toFun := fun x => ∑ i, c i * f i x
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_zero' := by simp }
  have z : g.toIntLinearMap = 0 := by
    refine b.ext fun j => ?_
    have := congrFun h j
    rw [Finset.sum_apply] at this
    exact this
  ext x
  rw [Finset.sum_apply]
  exact LinearMap.congr_fun z x

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

private lemma spans :
    Nonempty (Module.Basis Gal(E/ℚ) ℤ (𝓞 E)) := by
  let := Fintype.ofFinite Gal(E/ℚ)
  refine ⟨(Module.finBasis ℤ (𝓞 E)).reindex (Fintype.equivOfCardEq ?_)⟩
  rw [Fintype.card_fin, RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

private lemma separate {v : FinPlace E} (hv : v.absRamIdx = 1) {σ τ : Gal(E/ℚ)}
    (e : ∀ x : 𝓞 E, σ • x - τ • x ∈ v.asIdeal) :
    σ = τ := by
  have r : v.ramIdx ℚ = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hv, ← FinPlace.absRamIdx_mul (K := ℚ) rfl]
    apply dvd_mul_left
  have bot : v.inertia ℚ = ⊥ := Subgroup.card_eq_one.mp ((v.card_inertia ℚ).trans r)
  have m : σ * τ⁻¹ ∈ v.inertia ℚ := by
    intro x
    have h := e (τ⁻¹ • x)
    rwa [← mul_smul, smul_inv_smul] at h
  rw [bot, Subgroup.mem_bot] at m
  exact mul_inv_eq_one.mp m

lemma table [Fintype Gal(E/ℚ)] [DecidableEq Gal(E/ℚ)] :
    ∃ c : Gal(E/ℚ) → E, ∀ v : FinPlace E,
      (∀ σ i : Gal(E/ℚ), v.toPlace.abv (σ (c i)) ≤ 1) ∧
      (v.absRamIdx = 1 →
        v.toPlace.abv (Matrix.of fun σ i : Gal(E/ℚ) => σ (c i)).det = 1) := by
  obtain ⟨b⟩ := spans (E := E)
  refine ⟨fun i => b i, fun v => ⟨fun σ i => v.abv_int_le_one (σ • b i), ?_⟩⟩
  intro hv
  let g := algebraMap (𝓞 E) E
  let D := Matrix.of fun σ i : Gal(E/ℚ) => σ • b i
  have e := g.map_det D
  change (D.det : E) = (Matrix.of fun σ i : Gal(E/ℚ) => σ (b i)).det at e
  rw [← e]
  refine le_antisymm (v.abv_int_le_one _) (le_of_not_gt ?_)
  rw [v.abv_int_lt_one_iff, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
  let q := Ideal.Quotient.mk v.asIdeal
  let := Ideal.Quotient.field v.asIdeal
  let f := fun σ : Gal(E/ℚ) => q.comp (MulSemiringAction.toRingHom _ _ σ)
  refine nonsingular b f (fun σ τ eq => separate hv fun x => ?_)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun eq x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant
