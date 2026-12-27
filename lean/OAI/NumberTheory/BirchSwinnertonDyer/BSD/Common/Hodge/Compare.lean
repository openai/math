module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Air.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Charpoly.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Average
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex

/-!
# Local compatibility via traces

If Weil traces on `Air` match those on a subrepresentation (the
part smooth along inertia) of a second realization, compare Euler
polynomials of the two realizations.
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open CategoryTheory Function Module Filter Topology

variable (p : Nat.Primes) (V : CRep ℚ_[p] (Gp p)) [Module.Finite ℚ_[p] V]

private def Air.broadcast : Broadcast (localInertia ℚ_[p]) (Air p V)
    ((Cris.phi (base p) V).baseChange (Snow p)) where
  act := (Air.weil p V).comp (WeilP.inertia p)
  smooth := Air.smooth_weil p V
  F := Air.weil p V (WeilP.frob p)⁻¹
  i := Air.includeCris p V
  injective := Air.injective_includeCris p V
  image y := by
    rw [Air.range_includeCris, Air.mem_inertia]
    simp only [MonoidHom.comp_apply, Air.weil_inertia]
    exact ⟨fun h g => h g g.property, fun h g hg => h ⟨g,hg⟩⟩
  intertwines := Air.weil_geo_includeCris p V

variable {ℓ : Nat.Primes}
  {U W : CRep ℚ_[ℓ] (Gp p)}

private lemma exists_broadcast (i : W ⟶ U) (hi : Injective i.hom)
    (hr : ∀ x, (∀ g : localInertia ℚ_[p], U.ρ g x = x) → x ∈ LinearMap.range i.hom)
    (hs : ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, W.ρ g = 1) :
    ∃ B : Broadcast (localInertia ℚ_[p]) W
        (U.ρ.toInvariants (localInertia ℚ_[p]) (localFrob ℚ_[p])⁻¹),
      B.F = W.ρ (localFrob ℚ_[p])⁻¹ ∧
      B.act = W.ρ.comp (localInertia ℚ_[p]).subtype := by
  let X := Representation.invariants (U.ρ.comp (localInertia ℚ_[p]).subtype)
  obtain ⟨r,e⟩ := i.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let j := r.comp X.subtype
  have hj (x : X) : i.hom (j x) = x.val := by
    obtain ⟨y,hy⟩ := hr x x.property
    change i.hom (r x.val) = _
    rw [← hy, ← LinearMap.comp_apply r, e, LinearMap.id_apply]
  refine ⟨⟨W.ρ.comp (localInertia ℚ_[p]).subtype,hs,_,j,?_,?_,?_⟩,rfl,rfl⟩
  · intro x y hxy
    exact Subtype.ext (by rw [← hj, ← hj, hxy])
  · intro y
    change _ ↔ ∀ g : localInertia ℚ_[p], W.ρ g y = y
    constructor
    · rintro ⟨x,rfl⟩ g
      apply hi
      rw [i.comm, hj]
      exact x.property g
    · intro h
      have hx : i.hom y ∈ X := by
        intro g
        change U.ρ g (i.hom y) = _
        rw [← i.comm, h]
      exact ⟨⟨_,hx⟩,hi (hj _)⟩
  · intro x
    apply hi
    rw [i.comm, hj, hj]
    rfl

variable [Module.Finite ℚ_[ℓ] U] [Module.Finite ℚ_[ℓ] W]

/-- Compatibility criterion. -/
theorem Air.compare (i : W ⟶ U) (hi : Injective i.hom)
    (hr : ∀ x, (∀ g : localInertia ℚ_[p], U.ρ g x = x) → x ∈ LinearMap.range i.hom)
    (hs : ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, W.ρ g = 1)
    (htr : ∀ w : WeilP p, ∃ a : ℚ,
      LinearMap.trace _ _ (weil p V w) = (a : Snow p) ∧
      LinearMap.trace _ _ (W.ρ w.gal) = (a : ℚ_[ℓ]))
    (P : Polynomial ℚ)
    (hP : (U.ρ.toInvariants (localInertia ℚ_[p]) (localFrob ℚ_[p])⁻¹).charpoly =
      P.map (algebraMap ℚ ℚ_[ℓ])) :
    (Cris.phi (base p) V).charpoly = P.map (algebraMap ℚ ℚ_[p]) := by
  let := padicComplex ℓ
  let := padicComplex p
  let j : Snow p →ₐ[ℚ_[p]] ℂ := IsAlgClosed.lift
  let := j.toAlgebra
  obtain ⟨B,hF,ha⟩ := exists_broadcast p i hi hr hs
  have h (n : ℕ) (g : localInertia ℚ_[p]) :
      algebraMap (Snow p) ℂ
        (LinearMap.trace _ _ ((broadcast p V).F ^ n * (broadcast p V).act g)) =
      algebraMap ℚ_[ℓ] ℂ (LinearMap.trace _ _ (B.F ^ n * B.act g)) := by
    rw [hF, ha]
    obtain ⟨a,h1,h2⟩ := htr ((WeilP.frob p)⁻¹ ^ n * WeilP.inertia p g)
    rw [map_mul, map_pow] at h1
    rw [WeilP.gal_mul, WeilP.gal_pow, WeilP.gal_inv, WeilP.gal_frob,
      WeilP.gal_inertia, map_mul, map_pow] at h2
    simp only [broadcast, MonoidHom.comp_apply, Subgroup.coe_subtype, h1, h2, map_ratCast]
  have e := (broadcast p V).charpoly B h
  rw [LinearMap.charpoly_baseChange, hP, Polynomial.map_map, Polynomial.map_map] at e
  apply Polynomial.map_injective ((algebraMap (Snow p) ℂ).comp (algebraMap ℚ_[p] (Snow p)))
    (RingHom.injective _)
  rw [e, Polynomial.map_map]
  exact congrArg P.map (Subsingleton.elim _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
