module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure

/-!
# Varying smaller coefficient categories for arithmetic recurrence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory Filter

/-- The coefficient is good (unramified etc.) outside S. -/
def Entry (S : Set Nat.Primes) : ObjectProperty Primary :=
  fun Y => ∀ p ∉ S, Y.obj.GoodAt p

abbrev Entries (S : Set Nat.Primes) :=
  ObjectProperty.FullSubcategory (Entry S)

variable {S S' : Set Nat.Primes} {Y Z : Primary}

theorem eventually_entry (Y : Primary) :
    ∀ᶠ S : Finset Nat.Primes in atTop, Entry S Y :=
  eventually_outside_finset Y.eventually_goodAt

namespace Entry

theorem subset (h : Entry S Y) (hs : S ⊆ S') : Entry S' Y :=
  fun p hp => h p (fun hp' => hp (hs hp'))

theorem univ (Y : Primary) : Entry Set.univ Y :=
  fun _ hp => (hp trivial).elim

theorem of_iso (h : Entry S Y) (e : Y.obj ≅ Z.obj) : Entry S Z :=
  fun p hp => (h p hp).of_iso e

theorem sum (h : Entry S Y) (k : Entry S Z) : Entry S (Y.sum Z) :=
  fun p hp => (h p hp).sum (k p hp)

theorem triv (S : Set Nat.Primes) (ι : Shape) : Entry S (.triv ι) :=
  fun p _ => .trivial _ p

theorem unit (S : Set Nat.Primes) : Entry S .unit := triv S _

theorem tate (S : Set Nat.Primes) : Entry S .tate :=
  fun p _ => .tate p

theorem mono (h : S ⊆ S') : Entry S ≤ Entry S' :=
  fun _ h' => h'.subset h

end Entry
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
