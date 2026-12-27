module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight.Multiplication
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ValLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight.FiberFlat

/-!
# Division with trivial reduction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

namespace BowModel

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

variable {R : Type} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

private lemma through_field {L : Type} [Field L] (f : R →+* L) :
    (∃ i : K →+* L, f = i.comp (algebraMap R K)) ∨
      (∃ i : ResidueField R →+* L, f = i.comp (residue R)) := by
  by_cases h : RingHom.ker f = ⊥
  · left
    have := (RingHom.injective_iff_ker_eq_bot f).mpr h
    exact ⟨IsFractionRing.lift this, RingHom.ext fun _ => (IsFractionRing.lift_algebraMap this _).symm⟩
  · right
    have h' := eq_maximalIdeal ((RingHom.ker_isPrime f).isMaximal h)
    exact ⟨Ideal.Quotient.lift _ f fun _ hx => h'.symm.le hx, rfl⟩

variable (G : GS R) [G.IsSmooth] [IsProper G.scheme.hom]
    (hg : (G.bc (algebraMap R K)).FiniteHeight)
    (hs : (G.bc (residue R)).FiniteHeight)
    {n : ℕ} (hn : 0 < n)

open FiniteHeight

set_option backward.isDefEq.respectTransparency false

omit [G.IsSmooth] in
include hg hs hn in
private lemma quasi : LocallyQuasiFinite (n • 𝟙 G).scheme.left := by
  let f := n • (𝟙 G : G ⟶ G)
  have : QuasiCompact (f.scheme.left ≫ G.scheme.hom) := by rw [Over.w]; infer_instance
  have : QuasiCompact f.scheme.left := .of_comp _ G.scheme.hom
  change LocallyQuasiFinite f.scheme.left
  refine locallyQuasiFinite_iff_isFinite_fiber.mpr fun y => ?_
  let xy : R →+* G.scheme.left.residueField y :=
    spPreimage (G.scheme.left.fromSpecResidueField y ≫ G.scheme.hom)
  suffices ∃ (L : Type) (_ : Field L) (a : R →+* L) (i : L →+* _), xy = i.comp a ∧
      IsFinite (f.bc a).scheme.left by
    obtain ⟨L,_,a,i,hi,hf⟩ := this
    have h : Along @IsFinite f.scheme.left G.scheme.hom (spMap a) :=
      along_of_isPullback _ (Sch.isPullback_bcProj f.space a).flip
        (G.space.isPullback_bc a) hf
    exact h (.of_hasPullback _ _) (spMap i)
      (by rw [← spMap_comp, ← hi]; exact (spMap_spPreimage _).symm)
  rcases through_field K xy with ⟨i,hi⟩|⟨i,hi⟩
  · exact ⟨_,_,_,i,hi,(hg n hn).1⟩
  · exact ⟨_,_,_,i,hi,(hs n hn).1⟩

variable {A : Type} [CommRing A] [IsDomain A] [ValuationRing A]
    (L : Type) [Field L] [IsAlgClosed L] [Algebra A L] [IsFractionRing A L]

include L in
private lemma through_point {X : Scheme.{0}} (f : X ⟶ Spec (.of A))
    [Flat f] [IsSeparated f] [LocallyQuasiFinite f]
    (y : Spec (.of (ResidueField A)) ⟶ X) (hy : y ≫ f = spMap (residue A)) :
    ∃ s, s ≫ f = 𝟙 _ ∧ spMap (residue A) ≫ s = y := by
  obtain ⟨s,hs,hs'⟩ := val_lift_scheme L f (y (closedPoint _)) (by
    rw [← Scheme.Hom.comp_apply, hy]
    exact comap_closedPoint (residue A))
  refine ⟨s,hs,?_⟩
  have : IsClosedImmersion (s ≫ f) := hs.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  have : IsClosedImmersion s := .of_comp _ f
  have : Surjective (pullback.snd s y) := by
    obtain ⟨a,-,ha⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hs'
    exact ⟨fun x => ⟨a,Subsingleton.elim ..⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd s y)
  rw [← cancel_epi (pullback.snd s y), ← hy, ← Category.assoc,
    ← Category.assoc, ← pullback.condition, Category.assoc _ s f,
    hs, Category.comp_id]

include L hg hs hn in
lemma lift {a : R →+* A} (y : G.pt a) (hy : G.map (residue A) rfl y = 0) :
    ∃ x, n • x = y ∧ G.map (residue A) rfl x = 0 := by
  let f := (n • 𝟙 G).space
  let g := G.space.probe y
  let z := (0 : G.pt ((residue A).comp a))
  have : Flat f.scheme.left := flat_multiplication K G hg hs hn
  have : IsSeparated (f.scheme.left ≫ G.scheme.hom) := by rw [Over.w]; infer_instance
  have : IsSeparated f.scheme.left := .of_comp _ G.scheme.hom
  have : LocallyQuasiFinite f.scheme.left := quasi K G hg hs hn
  have sq : G.space.probe z ≫ f.scheme.left = spMap (residue A) ≫ g := by
    rw [← G.space.probe_map (x := y) _ rfl, show G.space.map (residue A) rfl y = z from hy, ← Sch.probe_app]
    exact congrArg _ (smul_zero n : n • z = z)
  obtain ⟨s,hs1,hs2⟩ := through_point L (pullback.snd f.scheme.left g)
    (pullback.lift _ _ sq) (pullback.lift_snd ..)
  have e : (s ≫ pullback.fst ..) ≫ f.scheme.left = g := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs1, Category.id_comp]
  obtain ⟨x,hx⟩ := Sch.exists_probe_of_over (f := a) (X := G.space) (s ≫ pullback.fst ..)
    (by rw [← Over.w f.scheme, ← Category.assoc, e]; exact G.space.probe_over y)
  change ∃ x, f.app a x = y ∧ G.space.map (residue A) rfl x = z
  exact ⟨x, G.space.probe_injective (by
    rw [Sch.probe_app f, hx, e]), G.space.probe_injective (by
    rw [Sch.probe_map, hx, ← Category.assoc, hs2, pullback.lift_fst])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel
