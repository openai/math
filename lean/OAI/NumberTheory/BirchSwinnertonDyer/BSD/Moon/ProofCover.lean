module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.OrbitChart
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.OrbitAlgebra

/-!
# Realizing unramified finite G-sets by finite étale covers
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon

/-- The finite étale cover of an unramified G-set. -/
theorem normal_cover_aux (R : Type) {K S : Type}
    [CommRing R] [Countable R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Finite S]
    (ρ : Gabs K →* Equiv.Perm S)
    (lc : ∀ i, IsLocallyConstant (fun σ => ρ σ i))
    (h : ∀ σ, Inertial R σ → ∀ i, ρ σ i = i) :
    ∃ (Y : Land) (f : Y ⟶ spec R), Nonempty (OrbitChart ρ f) := by
  let := Fintype.ofFinite S
  obtain ⟨C, _, _, e, act, _, _, point⟩ := exists_orbit_algebra R ρ lc h
  have : Countable C := by
    obtain ⟨_, _, p⟩ := Module.Finite.exists_fin' R C
    exact p.countable
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing R C
  let f := specMap (algebraMap R C)
  have fin : FinMap f := by
    unfold f FinMap
    rw [specMap_scm]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr ‹_›)
  have et : Et f := by
    unfold f Et
    rw [specMap_scm]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr ‹_›)
  -- Label points, first in the inverse direction.
  let lift {x} (u : Branch K x) (i : S) : {y // f y = x} :=
    ⟨⟨x.color, specMap (u.ring.comp (e i).toRingHom)⟩, by
      refine congrArg (Land.Pt.mk x.color) ?_
      change specMap _ ≫ specMap _ = x.asArrow
      rw [← specMap_comp, RingHom.comp_assoc, show (e i).toRingHom.comp _ = _ from
        RingHom.ext ((e i).commutes), u.over]
      exact specMap_of_ring _⟩
  have graph (y) (u : Branch K (f y)) (i) :
      lift u i = ⟨y, rfl⟩ ↔ u.ring.comp (e i).toRingHom = y.ring := by
    rw [Subtype.ext_iff]
    cases y
    change Land.Pt.mk _ (specMap _) = Land.Pt.mk _ _ ↔ _
    rw [Land.Pt.mk.injEq, heq_eq_eq]
    refine (and_iff_right rfl).trans ?_
    constructor
    · intro eq
      rw [← specMap_ring (u.ring.comp _), eq]
      rfl
    · intro eq
      rw [eq]
      exact specMap_of_ring _
  have bij (x) (u : Branch K x) : Function.Bijective (lift u) := by
    rw [Function.bijective_iff_existsUnique]
    rintro ⟨y, rfl⟩
    simp only [graph]
    apply point
    rw [u.over, pt_ring_map, specMap_ring]
  let label {x} (u : Branch K x) := (Equiv.ofBijective _ (bij x u)).symm
  have rel y (u : Branch K (f y)) i :
      label u ⟨y, rfl⟩ = i ↔ u.ring.comp (e i).toRingHom = y.ring := by
    rw [← Equiv.eq_symm_apply, eq_comm]
    exact graph y u i
  refine ⟨_, f, ⟨fin, et, label, ?_, ?_⟩⟩
  · rintro _ u σ ⟨y, rfl⟩
    symm
    apply (rel ..).mpr
    refine RingHom.ext fun c => ?_
    change u.ring (e (ρ σ _) c) = _
    rw [← act]
    exact DFunLike.congr_fun ((rel y (u.act σ) _).mp rfl) c
  · intro y z s v
    obtain ⟨i, hi, -⟩ := point v.ring s.ring (by rw [v.over, Jet.ring_map, specMap_ring])
    trans i
    · apply (rel ..).mpr
      rw [← s.left_ring, ← hi]
      rfl
    · symm
      apply (rel ..).mpr
      rw [← s.right_ring, ← hi]
      rfl

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
