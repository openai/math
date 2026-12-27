module

public import OAI.NumberTheory.ShaFiniteness.Continuous
public import OAI.NumberTheory.EllipticCurve.TateShafarevich.Localization
import all OAI.NumberTheory.ShaFiniteness.Continuous
import all OAI.NumberTheory.ShaFiniteness.Statement
import OAI.NumberTheory.EllipticCurve.TateShafarevich.ContinuousCocycles
import OAI.NumberTheory.EllipticCurve.TateShafarevich.LocalRestriction

/-!
# Comparing the two Tate–Shafarevich groups over ℚ

The continuous cohomology definition uses global geometric points even
after restricting to a local Galois group. The locally trivial classes
definition allows a coboundary witness over the local algebraic closure.
LocalRestriction proves that global geometric points suffice.
-/

noncomputable section

namespace WeierstrassCurve.Affine.Rat

open CategoryTheory OAI.NumberTheory.ShaCohomology OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.ShaFiniteness.Galois Descent
open ContinuousCohomology (π)
open scoped Classical

variable (E : Affine ℚ)

local instance : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩

private lemma toSha_of_eval (x : E.tateShafarevich) (a : cocycles E ℚ Qbar)
    (z : ContinuousCohomology.cocycles E.galoisRepresentation 1)
    (hπ : x.val = (π E.galoisRepresentation 1).hom z)
    (hz : ∀ g, eval z g = a.val g) :
    (toSha E x).val = mkH a := by
  obtain ⟨P, hp⟩ := eval_sub_of_pi_eq ((pi_rep x.val).trans hπ)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨P, Subtype.ext (funext fun g => ?_)⟩
  specialize hp g
  erw [hz g] at hp
  exact hp.symm

private lemma toSha_add (x y : E.tateShafarevich) :
    toSha E (x + y) = toSha E x + toSha E y := by
  apply Subtype.ext
  change _ = mkH (crossedRep E x) + mkH (crossedRep E y)
  rw [← map_add]
  apply toSha_of_eval E _ _ (rep x.val + rep y.val)
  · rw [map_add, pi_rep, pi_rep]
    rfl
  · exact eval_add _ _

variable [E.IsElliptic]

private lemma mem_of_eval (a : cocycles E ℚ Qbar) (ha : mkH a ∈ Sha E)
    (z : ContinuousCohomology.cocycles E.galoisRepresentation 1)
    (hz : ∀ g, eval z g = a.val g) :
    (π E.galoisRepresentation 1).hom z ∈ E.tateShafarevich := by
  constructor
  · apply AddSubgroup.mem_iInf.mpr
    intro v
    let f := algebraMap ℚ v.Completion
    obtain ⟨P, hp⟩ := LocalWitness.atInfinity a ha v (lift f)
      (Field.absoluteGaloisGroup.map f) (lift_action f)
    apply local_zero_of_eval z (Field.absoluteGaloisGroup.map f) P
    intro g
    exact (hz _).trans (hp g)
  · apply AddSubgroup.mem_iInf.mpr
    intro v
    let f := algebraMap ℚ (v.adicCompletion ℚ)
    obtain ⟨P, hp⟩ := LocalWitness.atFinite a ha v (lift f)
      (Field.absoluteGaloisGroup.map f) (lift_action f)
    apply local_zero_of_eval z (Field.absoluteGaloisGroup.map f) P
    intro g
    exact (hz _).trans (hp g)

private lemma toSha_surjective : Function.Surjective (toSha E) := by
  intro x
  obtain ⟨a, ha⟩ := mkH_surjective x.val
  have hx : mkH a ∈ Sha E := ha.symm ▸ x.property
  let f : C(Field.absoluteGaloisGroup ℚ, E.galoisRepresentation) :=
    ⟨a.val, (IsLocallyConstant.iff_continuous _).mp a.property.1⟩
  obtain ⟨z, hz⟩ := exists_eval (X := E.galoisRepresentation) f a.property.2
  let y : E.tateShafarevich := ⟨_, mem_of_eval E a hx z hz⟩
  exact ⟨y, Subtype.ext ((toSha_of_eval E y a z rfl hz).trans ha)⟩

/-- Evaluation at (1, σ) identifies continuous Sha with the rational
localization kernel, preserving addition. -/
public def tateShafarevichEquivSha : E.tateShafarevich ≃+ Sha E where
  toEquiv := Equiv.ofBijective (toSha E) ⟨toSha_injective E, toSha_surjective E⟩
  map_add' := toSha_add E

end WeierstrassCurve.Affine.Rat

namespace OAI.NumberTheory.EllipticCurve.TateShafarevich

open WeierstrassCurve.Affine.Rat

variable (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]

/-- The Formal Conjectures and locally trivial class definitions of Sha over ℚ agree. -/
public def equivLocallyTrivialClasses : E.tateShafarevich ≃ LocallyTrivialClasses E :=
  (tateShafarevichEquivSha E).toEquiv.trans
    (localizationEquiv E).symm

/-- The two definitions give the same factor in the strong BSD formula. -/
public theorem card_tateShafarevich_eq :
    Nat.card E.tateShafarevich = Nat.card (LocallyTrivialClasses E) :=
  Nat.card_congr (equivLocallyTrivialClasses E)

end OAI.NumberTheory.EllipticCurve.TateShafarevich
