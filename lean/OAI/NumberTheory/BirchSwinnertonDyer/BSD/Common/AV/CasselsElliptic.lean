module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Parity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CrossPolar

/-!
# Parity for elliptic curves

The principal polarization from the origin line bundle gives an
alternating Cassels–Tate form. Hence if the p-primary part of Sha
is finite, it is doubled and its p-torsion has square order.
The whole Sha has square `Nat.card` (allowing zero if infinite).
This argument does not require a prior finiteness theorem.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open _root_.CategoryTheory CategoryTheory

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {A : AV K}

private theorem form (d : A.dim = 1) :
    ∃ P : Biext A.toGS A.toGS, P.IsDuality ∧ ∀ x, P.ct x x = 0 := by
  let E : EC K := ⟨A,d⟩
  obtain ⟨L,_,_,_,e,_⟩ := EC.origin_class E
  obtain ⟨P,f,g,_⟩ := EC.exists_cross_pairing E L e
  refine ⟨P,(Biext.isDuality_iff P).mpr g,fun x => ?_⟩
  simpa [GS.onSha_id] using P.ct_alternating (𝟙 _) L f x

public theorem double_shaPrimary_of_dim_one (p : Nat.Primes) [Finite (A.ShaPrimary p)]
    (d : A.dim = 1) : Double (A.ShaPrimary p) := by
  obtain ⟨P,h,a⟩ := form d
  exact h.double p (𝟙 _) (fun _ _ e => Subtype.ext (congrArg Subtype.val e))
    (.inr (by simpa [GS.onSha_id] using a))

public theorem square_ntors_sha_of_dim_one (p : Nat.Primes) [Finite (A.ShaPrimary p)]
    (d : A.dim = 1) : IsSquare (Nat.card (ntors A.Sha p.val)) := by
  simpa using ((double_shaPrimary_of_dim_one p d).tors_pow 1).card_square

public theorem double_sha_of_dim_one [Finite A.Sha] (d : A.dim = 1) : Double A.Sha := by
  obtain ⟨P,h,a⟩ := form d
  refine Double.alternating P.ct a (fun y hy => ?_)
  obtain ⟨z,rfl⟩ := h.divisible y hy (Nat.card A.Sha)
  exact KilledBy.card A.Sha z

public theorem square_sha_of_dim_one (d : A.dim = 1) : IsSquare (Nat.card A.Sha) := by
  cases finite_or_infinite A.Sha
  · exact (double_sha_of_dim_one d).card_square
  · rw [Nat.card_eq_zero_of_infinite]
    exact ⟨0,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
