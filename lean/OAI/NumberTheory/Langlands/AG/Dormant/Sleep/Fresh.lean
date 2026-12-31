module

public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import OAI.NumberTheory.Langlands.AG.SpaceNear
public import OAI.NumberTheory.Langlands.AG.SpaceResidue
public import OAI.NumberTheory.Langlands.Fresh

/-!
# Pulling pd-1 across a dense intersection
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Dormant.Sleep

open Space

variable {k : Type} [CommRing k]
variable {X : Space k} {M : QC X} {U : Set X.Pt}
variable {A B : CommAlgCat.{0} k} {x : X A}

lemma zero_of_residue {s : Set (PrimeSpectrum B)} (d : Dense s) (r : IsReduced B)
    (b : B) (h : ∀ p ∈ s, toResidue p b = 0) : b = 0 := by
  have detect (p : PrimeSpectrum B) (hp : p ∈ s) : b ∈ p.asIdeal := by
    rw [← primeMap_toResidue p ⊥]
    exact h p hp
  apply IsReduced.eq_zero
  have e : Set.univ ⊆ PrimeSpectrum.zeroLocus {b} := by
    rw [← d.closure_eq]
    exact closure_minimal (fun p h =>
      Set.singleton_subset_iff.mpr (detect p h)) (PrimeSpectrum.isClosed_zeroLocus _)
  rw [← mem_nilradical,nilradical_eq_sInf]
  exact Ideal.mem_sInf.mpr fun p hp =>
    Set.singleton_subset_iff.mp (e (a := ⟨p,hp⟩) trivial)


lemma zero_of_residue_map {s : Set (PrimeSpectrum A)} (d : Dense s) (r : IsReduced A)
    (f : FiniteProjective A (M.obj x)) (b : M.obj x)
    (h : ∀ p ∈ s, M.mapL (toResidue p) rfl b = 0) : b = 0 := by
  apply Fresh.dual f
  intro a
  refine zero_of_residue d r (a b) (fun p hp => ?_)
  exact ((M.isBC (toResidue p) rfl).lift_apply
    ((toResidue p).hom.toRingHom.toSemilinearMap.comp a) b).symm.trans
      (by rw [h p hp,map_zero])

/-- No Tor when the inverse image of the bundle locus is dense and source reduced. -/
lemma fresh_of_dense (u : IsOpen U)
    (free : ∀ ⦃A⦄ (y : X A), (∀ p, point y p ∈ U) → FiniteProjective A (M.obj y))
    (h : PerfLength A 1 (M.obj x)) (φ : A ⟶ B) (r : IsReduced B)
    (d : Dense ((point (X.map φ x)) ⁻¹' U)) :
    Fresh φ.hom.toRingHom (M.obj x) := by
  apply Fresh.detect h
  intro b hb
  refine zero_of_residue d r b (fun p hp => ?_)
  · have h : Near (primeMap φ p) (fun {R} f => FiniteProjective R (M.obj (X.map f x))) :=
      Near.of_open (u.preimage (continuous_point x)) (by simpa using hp)
        fun f hf => free _ fun q => by rw [point_map]; exact hf q
    obtain ⟨a,ha,f⟩ := h.exists_away
    obtain ⟨ψ,e⟩ := exists_liftAway a (φ ≫ toResidue p) (by
      rw [isUnit_iff_primeMap]
      intro q
      rw [primeMap_comp, primeMap_toResidue]
      exact ha)

    refine hb _ (toResidue p).hom.toRingHom ?_
    change Fresh (φ ≫ toResidue p).hom.toRingHom _
    rw [← e]
    have flat : (toAway a).hom.toRingHom.Flat :=
      RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat A (Localization.Away a)))
    exact (Fresh.flat _ flat).comp (M.isBC (toAway a) (x := x) rfl)
      (Fresh.proj ψ.hom.toRingHom f)

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep
