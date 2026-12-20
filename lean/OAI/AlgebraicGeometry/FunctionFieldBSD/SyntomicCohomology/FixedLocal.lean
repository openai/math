module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Dlog
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.DerPower
import OAI.RingTheory.AbsoluteDerivation.Localization

/-! Fixed points along a derivation are local and remain
fixed along its restricted power. -/

public section
noncomputable section

open DualNumber _root_.AlgebraicGeometry

namespace Derivation

variable {X : Scheme.{0}} {R : Type} [CommRing R]

lemma exists_extension_localization (D : Derivation ℤ R R)
    (S : Type) [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] :
    ∃ E : Derivation ℤ S S, ∀ x, E (algebraMap R S x) = algebraMap R S (D x) := by
  exact ⟨equivDer.symm ((equivDer D).localization M S),
    fun x => OAI.RingTheory.AbsoluteDerivation.localization_algebraMap M S (equivDer D) x⟩

instance isLocalHom_edge (D : Derivation ℤ R R) : IsLocalHom D.edge :=
  ⟨fun _ h => h.map (red R)⟩

lemma fixed_iff_eval [IsLocalRing R] (D : Derivation ℤ R R) (x : X.pt R) :
    D.Fixed x ↔ ∀ a, D (x.eval a) = 0 := by
  unfold Fixed OAI.NumberTheory.Transcendence.AGp.thick
  rw [← Derivation.edge_zero]
  constructor
  · intro h a
    apply_fun (·.eval a) at h
    rw [Scheme.pt.eval_map, Scheme.pt.eval_map] at h
    exact congrArg TrivSqZeroExt.snd h
  · intro h
    apply Scheme.pt.eq_of_eval
    · rw [x.support_map, x.support_map]
    · intro a; rw [x.eval_map, x.eval_map]; exact TrivSqZeroExt.ext rfl (h a)

lemma dual_local_ext {x y : X.pt R[ε]}
    (h : ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra R A] (M : Submonoid R)
      [IsLocalization M A],
      x.map (mapCoeff (algebraMap R A)) = y.map (mapCoeff (algebraMap R A))) :
    x = y := by
  apply Scheme.pt.ext_local
  intro S _ _ ψ
  let f := ψ.comp (algebraMap R _)
  let P := Ideal.comap f (IsLocalRing.maximalIdeal S)
  have hf (m : P.primeCompl) : IsUnit (f m) :=
    IsLocalRing.notMem_maximalIdeal.mp m.2
  suffices ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra R A]
      [IsLocalization P.primeCompl A], x.map ψ = y.map ψ from this (Localization.AtPrime P)
  intro A _ _ _ _
  let g : A →+* S := IsLocalization.lift hf
  have hε : ψ ε * ψ ε = 0 := by rw [← map_mul]; simp
  let j := (DualNumber.lift ⟨(g.toIntAlgHom, ψ ε), hε, fun _ => Commute.all ..⟩).toRingHom
  have hj : j.comp (mapCoeff (algebraMap R A)) = ψ := by
    apply RingHom.ext
    intro z
    change g (algebraMap R _ z.fst) + g (algebraMap R _ z.snd) * ψ ε = ψ z
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq, RingHom.comp_apply, RingHom.comp_apply,
      ← ψ.map_mul, ← ψ.map_add]
    exact congrArg ψ (by ext <;> simp)
  rw [← hj, ← x.map_map, ← y.map_map, h A P.primeCompl]

open OAI.NumberTheory.Transcendence.AGp

lemma Fixed.frobIter {D : Derivation ℤ R R} {x : X.pt R} (h : D.Fixed x)
    (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) : (D.frobIter p hp).Fixed x := by
  apply dual_local_ext
  intro A _ _ _ M _
  obtain ⟨E, comm⟩ := D.exists_extension_localization A M
  have hpa : (p : A) = 0 := by rw [← _root_.map_natCast (algebraMap R A), hp, map_zero]
  rw [thick_map _ rfl, x.map_map, ← edge_map _ (D.frobIter_map hp E hpa _ comm), ← x.map_map]
  apply (fixed_iff_eval ..).mpr
  exact fun a => E.frobIter_of_zero hpa ((fixed_iff_eval ..).mp (h.map _ comm) a)

end Derivation
