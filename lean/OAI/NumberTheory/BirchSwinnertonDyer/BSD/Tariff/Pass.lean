module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadPulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NF.Trait
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame

/-! Translate good reduction data from mathlib's completion. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff

open CategoryTheory AlgebraicGeometry Limits IsLocalRing
open BSDSpec.Moon

variable {K : Type} [Field K] [NumberField K] [Places K]

private theorem residue_inverse {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (i : R →+* S)
    (hs : Function.Surjective ((residue S).comp i)) :
    ∃ e : ResidueField S ≃+* ResidueField R,
      (e.toRingHom.comp (residue S)).comp i = residue R := by
  have ker := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hs)
  let f : ResidueField R →+* ResidueField S := Ideal.Quotient.lift _
    ((residue S).comp i) fun _ hx => ker.ge hx
  have surj : Function.Surjective f := Function.Surjective.of_comp
    (g := residue R) hs
  let e := RingEquiv.ofBijective f ⟨f.injective, surj⟩
  exact ⟨e.symm, RingHom.ext fun x => e.symm_apply_apply (residue R x)⟩

open scoped NumberField

private theorem surj (v : FPlace K) {j : v.toPrime.adicCompletion K →+* v.Completion}
    {i : v.toPrime.adicCompletionIntegers K →+* LocalInt v.Completion}
    (hj : j.comp (algebraMap K _) = algebraMap K _)
    (hi : j.comp (algebraMap (v.toPrime.adicCompletionIntegers K) _) =
        (algebraMap (LocalInt v.Completion) _).comp i) :
    Function.Surjective ((residue _).comp i) := by
  suffices key : i.comp (algebraMap (𝓞 K) _) = v.intMap by
    have h := v.residue_intMap_surjective
    rw [← key] at h
    exact Function.Surjective.of_comp (g := algebraMap (𝓞 K) _) h
  ext x
  change algebraMap _ v.Completion (i _) = algebraMap _ _ (algebraMap (𝓞 K) K x)
  rw [← RingHom.comp_apply, ← hi, RingHom.comp_apply]
  rw [← hj, RingHom.comp_apply]
  rfl

/-- Independence of the count, BSD completion formulation. -/
def OneCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Places K]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) [Smooth f] [IsProper f] (v : FPlace K),
    ∃ n : ℕ, ∀ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (LocalInt v.Completion)))
      [Smooth g] [IsProper g],
      SamePull f (spm (algebraMap K v.Completion))
        g (spm (algebraMap (LocalInt v.Completion) v.Completion)) →
      ∀ (k : Type) [Field k] [Finite k] (e : LocalRes v.Completion ≃+* k)
        (S : Scheme.{0}) (h : S ⟶ Spec (.of k)),
        Pulls h (spm (e.toRingHom.comp (residue _))) g →
          Nat.card {p // p ≫ h = 𝟙 _} = n

theorem OneCount.good (c : OneCount) : BSDSpec.Tariff.GoodCounts := by
  intro K _ _ X f _ _ v'
  let := BSDSpec.Trace.choices K
  obtain ⟨v, rfl⟩ := (show Function.Surjective FPlace.toPrime from
    (BSDSpec.Trace.standard K).index.surjective) v'
  obtain ⟨n, hn⟩ := c K X f v
  refine ⟨n, ?_⟩
  intro Y g _ _ gen S h sp
  obtain ⟨j, i, hj, hi⟩ := NF.pass_completion v
  obtain ⟨e, he⟩ := residue_inverse i (surj v hj hi)
  have := Finite.of_equiv (LocalRes v.Completion) e.toEquiv
  apply hn _ (pullback.snd g (spm i)) ?_ _ e
  · apply Pulls.of_comp _ (.pb ..)
    rw [← spm_comp, he]
    exact sp
  · apply SamePull.of_post _ (.pb ..)
    rw [← spm_comp, ← hi, ← hj, spm_comp, spm_comp]
    exact gen.pre _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff
