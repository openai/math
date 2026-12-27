module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Knot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayTheta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Transfer

/-!
# The unit for the full orbit
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common NumberField Orbit Sieve
open scoped West

variable {p : Nat.Primes} {u : Gauss ℤ}

theorem conjugate_spin (hp : p.val ≠ 2) (σ : GalAbs ℚ) (a : GLabel p) (x : rayField p) :
    rayGal p σ ((spin hp).symm a x) = (spin hp).symm (skewU σ a) (rayGal p σ x) := by
  obtain ⟨g, hg, rfl⟩ := ref_onto hp a
  have h : σ * g * σ⁻¹ ∈ gSub := by
    rw [← gChar_eq_one, map_mul, map_mul, map_inv, (gChar_eq_one g).mpr hg, mul_one,
      mul_inv_cancel]
  apply Subtype.ext
  rw [val_rayGal, val_spin_symm _ hg, ← betaMod_conjugate _ _ hg,
    val_spin_symm _ h, val_rayGal, AlgEquiv.mul_apply,
    AlgEquiv.mul_apply, show σ⁻¹ = σ.symm from rfl, AlgEquiv.symm_apply_apply]

private lemma mem_unit {L : Type} [Field L] [NumberField L] [Places L]
    (x : Lˣ) (h : ∀ v : FPlace L, v.abs x = 1) : x ∈ (Rill.rise L).range := by
  have int (y : L) (hy : ∀ v : FPlace L, v.abs y = 1) : IsIntegral ℤ y := by
    have hh : y ∈ (algebraMap (𝓞 L) L).range := by
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      intro v
      obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
      exact (v.norm_le_one_iff _).mp (hy v).le
    obtain ⟨a, rfl⟩ := hh
    exact a.property
  exact ⟨⟨⟨_, int x h⟩, ⟨_, int (x⁻¹).val (by simp [h])⟩,
    Subtype.ext x.val_inv, Subtype.ext x.inv_val⟩, Units.ext rfl⟩

variable (hu : Quarter p u) (hp : p.val ≠ 2)

/-- Unit with additive description
`(2 Nu + 2 + [i] + [i]⁻¹) rayTheta`.
Use divided by the p-unit `knot u`. -/
@[expose] def rayOrigin : (rayField p)ˣ :=
  (rayTheta hu)^(2*gNorm u+2) *
    un ((spin hp).symm gIU).toRingHom (rayTheta hu) *
    un ((spin hp).symm gIU⁻¹).toRingHom (rayTheta hu)

lemma rayOrigin_unit : rayOrigin hu hp ∈ (Rill.rise _).range := by
  have h : rayTheta hu ∈ (Rill.rise _).range :=
    mem_unit _ (rayTheta_unit hu hp)
  exact mul_mem (mul_mem (pow_mem h _) (rise_un _ h)) (rise_un _ h)

lemma rayOrigin_real : rayGal p qbarConj (rayOrigin hu hp) = rayOrigin hu hp := by
  have hr : rayGal p qbarConj (rayTheta hu) = rayTheta hu :=
    Subtype.ext ((val_rayGal ..).trans (rayTheta_real hu))
  have he (a : GLabel p) (x) : ((spin hp).symm a).toRingHom x = (spin hp).symm a x := rfl
  simp only [rayOrigin, Units.val_mul, Units.val_pow_eq_pow_val, un_val,
    he, map_mul, map_pow, conjugate_spin, hr]
  rw [map_inv (skewU qbarConj) (gIU : GLabel p), skewU_conj,
    show star (gIU : GLabel p) = gIU⁻¹ by simp, inv_inv]
  exact mul_right_comm ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
