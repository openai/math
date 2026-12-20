module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Step
public import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity

/-! # Breaking Artin surjections into small steps -/

@[expose] public section
noncomputable section

open Function IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Step

variable {B T k : Type} [CommRing B] [CommRing T] [Field k]
  [IsArtinianRing B] [IsLocalRing B]

lemma length_lt (s : Step B T k) : Module.length T T < Module.length B B := by
  rw [← s.q.length_quotient_ker s.surj]
  exact Submodule.length_quotient_lt _ (fun h =>
    s.ne (show s.ε ∈ (⊥ : Ideal B) from h ▸ RingHom.mem_ker.mpr s.q_eps))

private lemma socle_elem {I : Ideal B} (hI : I ≠ ⊥) :
    ∃ ε ∈ I, ε ≠ 0 ∧ ∀ x ∈ maximalIdeal B, x * ε = 0 := by
  have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hI
  obtain ⟨P,hP⟩ := associatedPrimes.nonempty B I
  obtain ⟨hp, ε, eq⟩ := isAssociatedPrime_iff.mp hP
  have : P = maximalIdeal B := eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime _)
  refine ⟨ε, ε.2, ?_, fun x hx => ?_⟩
  · intro h
    apply hp.ne_top
    rw [eq, show ε = 0 from Subtype.ext h]
    simp
  · rw [← this, eq, Submodule.mem_colon_singleton] at hx
    exact congrArg Subtype.val (show x • ε = 0 from hx)

lemma factor (q : B →+* T) (sur : Surjective q) (noninj : ¬ Injective q)
    (r : T →+* k) (res : Surjective r) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsArtinianRing A) (_ : IsLocalRing A)
      (s : Step B A k) (p : A →+* T), Surjective p ∧ p.comp s.q = q ∧ s.r = r.comp p := by
  obtain ⟨ε, mem, ne, soc⟩ := socle_elem (I := RingHom.ker q)
    (fun h => noninj ((RingHom.injective_iff_ker_eq_bot q).mpr h))
  let I := Ideal.span {ε}
  let p : B ⧸ I →+* T := Ideal.Quotient.lift _ q
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem))
  have surp : Surjective p := fun t => (sur t).imp' (Ideal.Quotient.mk I) (fun _ h => h)
  have := (r.comp p).domain_nontrivial
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  refine ⟨B ⧸ I, _, inferInstance,
    IsLocalRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    ⟨Ideal.Quotient.mk I, r.comp p, Ideal.Quotient.mk_surjective, res.comp surp,
      ε, ne, soc, Ideal.mk_ker ..⟩,
    p, surp, RingHom.ext (fun _ => rfl), rfl⟩

end Step

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
