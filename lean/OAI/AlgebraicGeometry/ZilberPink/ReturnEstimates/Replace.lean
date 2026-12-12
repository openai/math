module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Rank
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization

/-!
# Uniqueness of irreducible equation

With fixed parameter coordinates, any equation vanishing on the
hull must have zero resultant with our equation. Inspired also by
OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Slice.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Set

open Polynomial in
private theorem dvd_of_resultant {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f g : Polynomial R}
    (hf : Irreducible f) (hd : 0 < f.natDegree) (h : f.resultant g = 0) :
    f ∣ g := by
  let := UniqueFactorizationMonoid.toGCDMonoid R
  have p := hf.isPrimitive hd.ne'
  let i := algebraMap R (FractionRing R)
  have hi : Function.Injective i := IsFractionRing.injective ..
  have hq : Irreducible (f.map i) :=
    p.irreducible_iff_irreducible_map_fraction_map.mp hf
  rw [p.dvd_iff_fraction_map_dvd_fraction_map (FractionRing R)]
  by_contra hn
  apply resultant_ne_zero _ _ (hq.coprime_iff_not_dvd.mpr hn)
  rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi,
    resultant_map_map, h, map_zero]

open AG MvPolynomial OAI.NumberTheory.Transcendence PeriodBounds ReturnBounds

namespace Root
variable {ι : Type} [Fintype ι] (r : Root ι) {x : ι → ℂ}

private theorem param_poly (hx : x ∈ r.base) {p : MvPolynomial r.σ ℤ}
    (hz : ∀ y ∈ r.hull x, aeval (r.param y) p = 0) : p = 0 := by
  have all : (univ : Set (r.σ → ℂ)) ⊆ {t | aeval t p = 0} := by
    rw [← r.zcl_param hx]
    exact zcl_minimal (image_subset_iff.mpr hz)
      (zc_singleton.preimage (Morph.aeval Morph.id.apply p))
  refine MvPolynomial.funext fun a => ?_
  rw [map_zero]
  apply (Int.cast_injective (α := ℂ))
  rw [Int.cast_zero]
  exact (map_int_aeval (algebraMap ℤ ℂ) a p).trans (all trivial)

private def atPoly (y : ι → ℂ) (i : ι) :
    Polynomial (MvPolynomial r.σ ℤ) →+* ℂ :=
  Polynomial.eval₂RingHom (aeval (r.param y)).toRingHom (y i)

omit [Fintype ι] in
private theorem atPoly_univar (e : Equations r.idx) (y : ι → ℂ) (i : ι) :
    atPoly r y i (e.univar i) = e.value i (r.param y) (y i) :=
  (Polynomial.eval_map ..).symm.trans (e.eval_poly ..)

def replace (e : Equations r.idx) (hf : e.Fresh) : Root ι :=
  ⟨r.σ,r.idx,r.inj,e,hf⟩

theorem zeros_of_replace (hx : x ∈ r.base) (e : Equations r.idx) (hf : e.Fresh)
    (h : r.hull x ⊆ (r.replace e hf).zeros) :
    (r.replace e hf).zeros ⊆ r.zeros := by
  let r' := r.replace e hf
  intro y hy i
  have eq z : atPoly r z i (r.e.univar i) = aeval z (r.raw i) := by
    rw [atPoly_univar, aeval_raw]; rfl
  have eq' z : atPoly r z i (e.univar i) = aeval z (r'.raw i) := by
    rw [atPoly_univar, aeval_raw]; rfl
  suffices dvd : e.univar i ∣ r.e.univar i by
    obtain ⟨q,hq⟩ := dvd
    rw [← eq, hq, map_mul, eq', hy i, zero_mul]
  have irr : Irreducible (e.univar i) :=
    (MulEquiv.irreducible_iff (f := optionEquivLeft ℤ r.σ)).mpr (hf i).1
  refine dvd_of_resultant irr (hf i).2 (r.param_poly hx fun z hz => ?_)
  obtain ⟨a,b,-,-,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (e.univar i) (r.e.univar i) le_rfl le_rfl (.inl (hf i).2.ne')
  rw [← show ∀ p, atPoly r z i (Polynomial.C p) = aeval (r.param z) p from
    fun p => Polynomial.eval₂_C ..,
    ← he, map_add, map_mul, map_mul, eq, eq', h hz i, r.hull_zeros hx hz i,
    zero_mul, zero_mul, add_zero]

end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
