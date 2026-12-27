module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Iso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocClosureImpl.LocalClosureImpl

/-! Stability of local predicates under operations. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Coeff

variable {A B : Coeff} {a b c d : ℤ} {p : Nat.Primes}

theorem DRWeights.mono (h : A.DRWeights a b) (ha : c ≤ a) (hb : b ≤ d) :
    A.DRWeights c d := by
  exact LocClosureImpl.DRWeights.mono h ha hb

theorem DRWeights.of_iso (h : A.DRWeights a b) (e : A ≅ B) :
    B.DRWeights a b := by
  exact LocClosureImpl.DRWeights.of_iso h e

theorem DRWeights.sum (h : A.DRWeights a b) (k : B.DRWeights a b) :
    (A.sum B).DRWeights a b := by
  exact LocClosureImpl.DRWeights.sum h k

theorem DRWeights.tensor (h : A.DRWeights a b) (k : B.DRWeights c d) :
    (A.tensor B).DRWeights (a + c) (b + d) := by
  exact LocClosureImpl.DRWeights.tensor h k

theorem DRWeights.dual (h : A.DRWeights a b) :
    A.dual.DRWeights (-b) (-a) := by
  exact LocClosureImpl.DRWeights.dual h

theorem DRWeights.trivial (ι : Shape) :
    (triv ι).DRWeights 0 0 := by
  exact LocClosureImpl.DRWeights.trivial ι

theorem DRWeights.tate :
    Coeff.tate.DRWeights 1 1 := by
  exact LocClosureImpl.DRWeights.tate

theorem GoodAt.of_iso (h : A.GoodAt p) (e : A ≅ B) :
    B.GoodAt p := by
  exact LocClosureImpl.GoodAt.of_iso h e

theorem GoodAt.sum (h : A.GoodAt p) (k : B.GoodAt p) :
    (A.sum B).GoodAt p := by
  exact LocClosureImpl.GoodAt.sum h k

theorem GoodAt.tensor (h : A.GoodAt p) (k : B.GoodAt p) :
    (A.tensor B).GoodAt p := by
  exact LocClosureImpl.GoodAt.tensor h k

theorem GoodAt.dual (h : A.GoodAt p) :
    A.dual.GoodAt p := by
  exact LocClosureImpl.GoodAt.dual h

theorem GoodAt.trivial (ι : Shape) (p : Nat.Primes) :
    (triv ι).GoodAt p := by
  exact LocClosureImpl.GoodAt.trivial ι p

theorem GoodAt.tate (p : Nat.Primes) :
    Coeff.tate.GoodAt p := by
  exact LocClosureImpl.GoodAt.tate p

theorem RamBounded.of_iso (h : A.RamBounded p) (e : A ≅ B) :
    B.RamBounded p := by
  exact LocClosureImpl.RamBounded.of_iso h e

theorem RamBounded.sum (h : A.RamBounded p) (k : B.RamBounded p) :
    (A.sum B).RamBounded p := by
  exact LocClosureImpl.RamBounded.sum h k

theorem RamBounded.tensor (h : A.RamBounded p) (k : B.RamBounded p) :
    (A.tensor B).RamBounded p := by
  exact LocClosureImpl.RamBounded.tensor h k

theorem RamBounded.dual (h : A.RamBounded p) :
    A.dual.RamBounded p := by
  exact LocClosureImpl.RamBounded.dual h

theorem RamBounded.trivial (ι : Shape) (p : Nat.Primes) :
    (triv ι).RamBounded p := by
  exact LocClosureImpl.RamBounded.trivial ι p

theorem RamBounded.tate (p : Nat.Primes) :
    Coeff.tate.RamBounded p := by
  exact LocClosureImpl.RamBounded.tate p

theorem DRWeights.twist (h : A.DRWeights a b) : A.twist.DRWeights (a + 1) (b + 1) :=
  (h.tensor .tate).of_iso (tensorTateIso A)

theorem DRWeights.cartier (h : A.DRWeights a b) : A.cartier.DRWeights (1 - b) (1 - a) := by
  rw [sub_eq_neg_add, sub_eq_neg_add]
  exact h.dual.twist

theorem GoodAt.twist (h : A.GoodAt p) : A.twist.GoodAt p :=
  (h.tensor (.tate p)).of_iso (tensorTateIso A)

theorem GoodAt.cartier (h : A.GoodAt p) : A.cartier.GoodAt p :=
  h.dual.twist

theorem RamBounded.twist (h : A.RamBounded p) : A.twist.RamBounded p :=
  (h.tensor (.tate p)).of_iso (tensorTateIso A)

theorem RamBounded.cartier (h : A.RamBounded p) : A.cartier.RamBounded p :=
  h.dual.twist

theorem Effective.of_iso (h : A.Effective) (e : A ≅ B) : B.Effective :=
  ⟨h.drWeights.of_iso e, h.eventually_goodAt.mono fun _ hp => hp.of_iso e,
    fun p => (h.ramBounded p).of_iso e⟩

theorem Effective.sum (h : A.Effective) (k : B.Effective) : (A.sum B).Effective :=
  ⟨h.drWeights.sum k.drWeights,
    (h.eventually_goodAt.and k.eventually_goodAt).mono fun _ hp => hp.1.sum hp.2,
    fun p => (h.ramBounded p).sum (k.ramBounded p)⟩

theorem Effective.cartier (h : A.Effective) : A.cartier.Effective :=
  ⟨h.drWeights.cartier, h.eventually_goodAt.mono fun _ hp => hp.cartier,
    fun p => (h.ramBounded p).cartier⟩

theorem Effective.trivial (ι : Shape) : (triv ι).Effective :=
  ⟨(DRWeights.trivial _).mono le_rfl zero_le_one, Filter.Eventually.of_forall (.trivial _),
    .trivial _⟩

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
