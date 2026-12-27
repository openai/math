module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.TensorPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-! Primary cohomology; primary or divisible terms. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Plate CategoryTheory Function

variable {p : Nat.Primes}

theorem primary.H {A : DG} (h : primary p A) : primary p A.H :=
  (h.of_injective A.cycles.injective_ι).of_surjective A.surjective_classMap

namespace Box

variable {X Y : Land}

/-- Terms primary. -/
def RawPrimary (p : Nat.Primes) (A : Box X) : Prop :=
  ∀ x, primary p (A.stalk x)

/-- Cohomology primary. -/
def Primary (p : Nat.Primes) (A : Box X) : Prop :=
  ∀ x, primary p (A.stalk x).H

/-- Terms divisible. -/
def IsDivisible (A : Box X) : Prop :=
  ∀ x, Divisible (A.stalk x)

variable {A : Box X} (f : Y ⟶ X)

theorem RawPrimary.primary (h : RawPrimary p A) : Primary p A :=
  fun x => (h x).H

theorem RawPrimary.pull (h : RawPrimary p A) : RawPrimary p (pull f A) :=
  fun y => h (f y)

theorem Primary.pull (h : Primary p A) : Primary p (pull f A) :=
  fun y => h (f y)

theorem IsDivisible.pull (h : IsDivisible A) : IsDivisible (pull f A) :=
  fun y => h (f y)

variable {f}

theorem rawPrimary_pull_iff (hf : Surjective (f : Y.Pt → X.Pt)) :
    RawPrimary p (pull f A) ↔ RawPrimary p A :=
  ⟨fun h x => by obtain ⟨y,rfl⟩ := hf x; exact h y, fun h => h.pull f⟩

theorem primary_pull_iff (hf : Surjective (f : Y.Pt → X.Pt)) :
    Primary p (pull f A) ↔ Primary p A :=
  ⟨fun h x => by obtain ⟨y,rfl⟩ := hf x; exact h y, fun h => h.pull f⟩

theorem isDivisible_pull_iff (hf : Surjective (f : Y.Pt → X.Pt)) :
    IsDivisible (pull f A) ↔ IsDivisible A :=
  ⟨fun h x => by obtain ⟨y,rfl⟩ := hf x; exact h y, fun h => h.pull f⟩

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
