module

public import Mathlib
import OAI.NumberTheory.Langlands.WeightMonodromy.HodgeBounds
import OAI.NumberTheory.Langlands.FRep.GeoGlobal
import OAI.NumberTheory.Langlands.InertiaAction
import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import OAI.NumberTheory.Langlands.PlacesLocal

/-! # The unramified Fontaine–Mazur conjecture -/

public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.WeightMonodromy

/-- A continuous p-adic representation of the absolute Galois group of a number field
has finite image if it is unramified outside finitely many primes and everywhere over p.
At a place above ℓ, inertia acts trivially on the residue field of the valuation ring. -/
theorem finiteImageOfUnramifiedAtP
    {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L] [IsAlgClosure F L]
    {p : ℕ} [Fact p.Prime] {k : Type} [NormedField k] [NormedAlgebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k Gal(L/F) V)
    (hc : ∀ (x : V) (f : V →ₗ[k] k), Continuous (fun g => f (ρ g x)))
    (S : Finset Nat.Primes) (hp : ∀ ℓ ∈ S, ℓ.val ≠ p)
    (hu : ∀ ℓ : Nat.Primes, ℓ ∉ S → ∀ w : AbsoluteValue L ℝ, w ℓ.val < 1 →
      ∀ g : Gal(L/F), (∀ x : L, w x ≤ 1 → w (g x - x) < 1) → ρ g = 1) :
    (Set.range ρ).Finite := by
  let e := IsAlgClosure.equiv F (AlgClosure F) L
  let φ : AbsGal F →* Gal(L/F) :=
    MonoidHom.mk' (fun g => (e.symm.trans g).trans e) (by
      intro g h
      ext x
      simp [AlgEquiv.mul_apply])
  have hφ : Continuous φ := by
    apply continuous_gal_of_eventually
    intro x
    have h : ∀ᶠ g in 𝓝 (1 : AbsGal F), g (e.symm x) = e.symm x :=
      (stabilizer_isOpen_of_isIntegral (K := F) (e.symm x)).mem_nhds (Subgroup.one_mem _)
    exact h.mono fun g hg => (congrArg e hg).trans (e.apply_symm_apply x)
  let X := FRep.of (ρ.comp φ)
  have unram (v : FinPlace F) (hv : v.p ∉ S) : X.UnramifiedAt v := by
    let j := v.loc.bar.comp e.symm.toRingHom
    let w := (NormedField.toAbsoluteValue (AlgClosure v.Comp)).comp j.injective
    have hw : w v.p.val < 1 := by
      change ‖j v.p.val‖ < 1
      rw [map_natCast, ← map_natCast (algebraMap v.Comp (AlgClosure v.Comp)),
        norm_algebraMap'', v.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)
    intro g hg
    apply hu v.p hv w hw (φ (v.loc.galMap g))
    intro x hx
    change ‖j (φ (v.loc.galMap g) x - x)‖ < 1
    have he : j (φ (v.loc.galMap g) x) = g (j x) := by
      change v.loc.bar (e.symm (e (v.loc.galMap g (e.symm x)))) = _
      rw [e.symm_apply_apply, v.loc.bar_galMap]
      rfl
    rw [map_sub, he]
    exact (AbsGal.mem_inertia_iff v.Comp g).mp hg ⟨j x, hx⟩
  have hf : X.FinitelyRamified := by
    apply Filter.eventually_cofinite.mpr
    exact (S.finite_toSet.preimage' (f := FinPlace.p)
      (fun ℓ _ => FinPlace.finite_over F ℓ)).subset fun v h =>
        Classical.byContradiction fun hv => h (unram v hv)
  have h := unramifiedFontaineMazur_finite X (fun x f => (hc x f).comp hφ)
    hf (fun v hv => unram v (fun h => hp v.p h hv))
  apply h.subset
  rintro _ ⟨g, rfl⟩
  refine ⟨(e.trans g).trans e.symm, ?_⟩
  change ρ (φ _) = ρ g
  congr 1
  ext x
  simp [φ]

end OAI.NumberTheory.Langlands.WeightMonodromy
