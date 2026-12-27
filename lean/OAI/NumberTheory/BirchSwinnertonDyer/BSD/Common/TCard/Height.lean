module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArchDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard.HeightImpl

/-!
# Transversality and Frobenius of the Tate-normal family
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard

variable (q : Nat.Primes) {k : Type} [Field k] [IsAlgClosed k] [CharP k q.val]

omit [IsAlgClosed k] in
/-- A nonconstant tangent vector obstructs lifting q-kernel points. -/
theorem obstruct (a : (atPrime q).B →+* DualNumber k)
    (h : (a (atPrime q).T).snd ≠ 0) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (i : k →+* S),
      ¬ Function.Surjective (((atPrime q).E.tors q).map (DualNum.proj S)
        (f := (DualNum.map i).comp a) rfl) := by
  exact obstruct_impl q a h

local instance : Fact q.val.Prime := ⟨q.prop⟩

/-- Supersingular parameters are defined over the fourth extension
and the integer action agrees there with fourth Frobenius. -/
theorem ss_frob (a : (atPrime q).B →+* k)
    (h : Subsingleton (((atPrime q).E.tors q).pt a)) :
    ∃ eq : (iterateFrobenius k q 4).comp a = a,
      ∀ x, (atPrime q).E.map (iterateFrobenius k q 4) eq x = mult q • x := by
  exact ss_frob_impl q a h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard
