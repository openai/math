module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.StatementsBMCMain
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Refined.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Refined.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Comparator

/-!
# Refined BSD (i)--(iii)

To lift the packet of leading terms to K₁, use conjugation symmetry
and positivity from `RealStructure` and apply `packet_lift`. This
also uses the character invariance in `RealStructure` so as to get
the correct value on all irreducible models (not only chosen ones).

To compare multiplicities use a polarization, with the Galois
action on extension classes matching the action on dual points
as proved in `Refined/Transport.lean`. Finiteness of Sha follows directly
from Strong BSD.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8

open Abelian BSD.Common
open scoped ComplexConjugate ComplexOrder

namespace Refined

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F]

private theorem leadingClass (real : RealStructure)
    (A : Points K) (hA : A.IsAV) (S : Finset (FinitePrime K)) :
    ∃! a, IsLeadingClass F A S a := by
  have terms {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (τ : Representation ℂ Gal(F/K) V) :
      ∃ D c, IsArtin A 1 τ D ∧ (truncated D S).HasLeading (multiplicity A 1 τ) c := by
    obtain ⟨D, h⟩ := (artin A 1 τ hA (mul_one _)).existsUnique.exists
    obtain ⟨c, hc⟩ := (real A S hA τ D h).2.1.exists
    exact ⟨D, c, h, hc⟩
  choose D z t l using (fun r : Irr Gal(F/K) => terms r.rep.dual)
  have main r := real A S hA _ _ (t r)
  have hz r := (main r).2.2 _ (l r)
  -- Conjugation symmetry and positivity imply the lifting criterion.
  have sym r : conj (z r) = z (star r) := by
    refine (main (star r)).2.1.unique ?_ (l _)
    refine ((hz r).2.2 _ _ (t (star r))).2 fun g => ?_
    rw [Representation.char_dual, Representation.char_dual,
      Irr.character_rep, Irr.character_rep, Irr.star_char]
  have pos r (hr : star r = r) : 0 ≤ z r := by
    refine ((hz r).2.1 fun g => ?_).le
    rw [Representation.char_dual, Irr.character_rep, ← Irr.star_char, hr]
  obtain ⟨a, ha⟩ := packet_lift z (fun r => (hz r).1) sym pos
  -- Check the class on all models.
  have val : IsLeadingClass F A S a := by
    intro V _ _ _ ψ i E h c hc
    have e : z (Irr.of ψ i) = c := by
      refine (real A S hA _ _ h).2.1.unique ?_ hc
      refine ((hz (Irr.of ψ i)).2.2 _ _ h).1 (funext fun g => ?_)
      rw [Representation.char_dual, Representation.char_dual, Irr.character_rep, Irr.char_of]
    rw [← e]
    exact fun {_} x => ha ψ i x
  -- Uniqueness since we have prescribed every coordinate.
  refine ⟨a, val, fun b hb => packet_unique b a ?_⟩
  intro V _ _ _ ψ i
  obtain ⟨E, c, h, hc⟩ := terms ψ.dual
  exact ⟨c, hb ψ i E h c hc, val ψ i E h c hc⟩

private theorem claims (strong : Strong) (real : RealStructure) (A : Points K) (hA : A.IsAV) :
    Claims F A := by
  have ho := hA.bc (algebraMap K F)
  have c := strong F (A.over F) ho
  obtain ⟨a⟩ := c.data
  exact {
    over := ho
    completions := ⟨a.C⟩
    sha := c.sha
    dual := ⟨a.dual⟩
    finite := fun D => by
      have := (c.height a.C).mwDual D
      infer_instance
    action := action hA.av
    order := by
      intro D g V _ _ _ ψ
      change multiplicity hA.av.spec 1 ψ = _
      rw [multiplicity_eq hA.av, map_one]
      exact order hA.av g ψ
    unique := leadingClass real A hA
  }

end Refined

public theorem bmc_of (strong : Strong) (real : RealStructure) : BMC where
  artin := artin
  realStructure := real
  norms _ _ _ := Refined.sound
  claims := Refined.claims strong real

public theorem bmc : BMC := bmc_of Abelian.strong realStructure

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
