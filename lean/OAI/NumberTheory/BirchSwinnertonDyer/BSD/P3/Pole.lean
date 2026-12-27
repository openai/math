module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Duration


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
open P2

@[ext]
structure RefinedPole (p : Nat.Primes) where
  away : Pole
  here : Duration p
  away_vanishes : ∀ x ∈ Label.baseSet (.finite p), away x = 0

namespace RefinedPole

variable {p : Nat.Primes}

theorem inj :
    Function.Injective (fun P : RefinedPole p => (P.away, P.here)) :=
  fun _ _ h => RefinedPole.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable (P Q : RefinedPole p)

instance : Zero (RefinedPole p) :=
  ⟨⟨0, 0, fun _ _ => rfl⟩⟩

instance : Neg (RefinedPole p) :=
  ⟨fun P => ⟨-P.away, -P.here, fun x h =>
    by simp [P.away_vanishes x h]⟩⟩

instance : Add (RefinedPole p) :=
  ⟨fun P Q => ⟨P.away + Q.away, P.here + Q.here, fun x h =>
    by simp [P.away_vanishes x h, Q.away_vanishes x h]⟩⟩

instance : Sub (RefinedPole p) :=
  ⟨fun P Q => ⟨P.away - Q.away, P.here - Q.here, fun x h =>
    by simp [P.away_vanishes x h, Q.away_vanishes x h]⟩⟩

instance : Min (RefinedPole p) :=
  ⟨fun P Q => ⟨P.away ⊓ Q.away, P.here ⊓ Q.here, fun x h =>
    by simp [P.away_vanishes x h, Q.away_vanishes x h]⟩⟩

instance : Max (RefinedPole p) :=
  ⟨fun P Q => ⟨P.away ⊔ Q.away, P.here ⊔ Q.here, fun x h =>
    by simp [P.away_vanishes x h, Q.away_vanishes x h]⟩⟩

instance : SMul ℕ (RefinedPole p) :=
  ⟨fun n P => ⟨n • P.away, n • P.here, fun x h =>
    by simp [P.away_vanishes x h]⟩⟩

instance : SMul ℤ (RefinedPole p) :=
  ⟨fun n P => ⟨n • P.away, n • P.here, fun x h =>
    by simp [P.away_vanishes x h]⟩⟩

instance : SMul ℝ (RefinedPole p) :=
  ⟨fun n P => ⟨n • P.away, n • P.here, fun x h =>
    by simp [P.away_vanishes x h]⟩⟩

instance : AddCommGroup (RefinedPole p) :=
  inj.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (RefinedPole p) :=
  Function.Injective.module ℝ
    ⟨⟨fun P => (P.away, P.here), rfl⟩, fun _ _ => rfl⟩ inj (fun _ _ => rfl)

instance : LE (RefinedPole p) :=
  ⟨fun P Q => P.away ≤ Q.away ∧ P.here ≤ Q.here⟩

instance : LT (RefinedPole p) :=
  ⟨fun P Q => (P.away, P.here) < (Q.away, Q.here)⟩

instance : Lattice (RefinedPole p) :=
  inj.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedAddMonoid (RefinedPole p) where
  add_le_add_left _ _ h R := ⟨add_le_add_left h.1 R.away, add_le_add_left h.2 R.here⟩

instance : IsOrderedModule ℝ (RefinedPole p) :=
  .of_smul_nonneg (fun _ ha _ h => ⟨smul_nonneg ha h.1, smul_nonneg ha h.2⟩)

theorem le_iff : P ≤ Q ↔ P.away ≤ Q.away ∧ P.here ≤ Q.here := Iff.rfl
theorem nonneg_iff : 0 ≤ P ↔ 0 ≤ P.away ∧ 0 ≤ P.here := Iff.rfl

@[simp] theorem away_zero : (0 : RefinedPole p).away = 0 := rfl
@[simp] theorem away_neg : (-P).away = -P.away := rfl
@[simp] theorem away_add : (P + Q).away = P.away + Q.away := rfl
@[simp] theorem away_sub : (P - Q).away = P.away - Q.away := rfl
@[simp] theorem away_inf : (P ⊓ Q).away = P.away ⊓ Q.away := rfl
@[simp] theorem away_sup : (P ⊔ Q).away = P.away ⊔ Q.away := rfl
@[simp] theorem away_nsmul (n : ℕ) : (n • P).away = n • P.away := rfl
@[simp] theorem away_zsmul (n : ℤ) : (n • P).away = n • P.away := rfl
@[simp] theorem away_smul (n : ℝ) : (n • P).away = n • P.away := rfl
@[simp] theorem away_abs : (|P|).away = |P.away| := rfl

@[simp] theorem here_zero : (0 : RefinedPole p).here = 0 := rfl
@[simp] theorem here_neg : (-P).here = -P.here := rfl
@[simp] theorem here_add : (P + Q).here = P.here + Q.here := rfl
@[simp] theorem here_sub : (P - Q).here = P.here - Q.here := rfl
@[simp] theorem here_inf : (P ⊓ Q).here = P.here ⊓ Q.here := rfl
@[simp] theorem here_sup : (P ⊔ Q).here = P.here ⊔ Q.here := rfl
@[simp] theorem here_nsmul (n : ℕ) : (n • P).here = n • P.here := rfl
@[simp] theorem here_zsmul (n : ℤ) : (n • P).here = n • P.here := rfl
@[simp] theorem here_smul (n : ℝ) : (n • P).here = n • P.here := rfl
@[simp] theorem here_abs : (|P|).here = |P.here| := rfl

instance [Apart Pole] : Apart (RefinedPole p) where
  apart P Q := apart P.away Q.away ∧ apart P.here Q.here
  symm _ _ h := ⟨Apart.symm h.1, Apart.symm h.2⟩
  zero_left _ := ⟨Apart.zero_left _, Apart.zero_left _⟩

theorem apart_iff [Apart Pole] :
    apart P Q ↔ apart P.away Q.away ∧ apart P.here Q.here := Iff.rfl

instance [Mass Pole ℝ] : Mass (RefinedPole p) ℝ where
  mass := {
    toFun := fun P => mass P.away + mass P.here
    map_zero' := by simp
    map_add' := by
      intro P Q
      simp only [away_add, here_add, map_add]
      exact add_add_add_comm ..
    monotone' := fun _ _ h => add_le_add (map_rel mass h.1) (map_rel mass h.2)
  }

theorem mass_eq [Mass Pole ℝ] : mass P = mass P.away + mass P.here := rfl

def awayHom : RefinedPole p →+o Pole where
  toFun := away
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' := fun _ _ h => h.1

def hereHom : RefinedPole p →+o Duration p where
  toFun := here
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' := fun _ _ h => h.2

@[simp] theorem away_sum {ι : Type*} (s : Finset ι) (f : ι → RefinedPole p) :
    (∑ i ∈ s, f i).away = ∑ i ∈ s, (f i).away := map_sum awayHom _ _

@[simp] theorem here_sum {ι : Type*} (s : Finset ι) (f : ι → RefinedPole p) :
    (∑ i ∈ s, f i).here = ∑ i ∈ s, (f i).here := map_sum hereHom _ _

section Duration

/-- A pole at the distinguished prime only. -/
def ofDuration : Duration p →+o RefinedPole p where
  toFun := fun f => ⟨0, f, fun _ _ => rfl⟩
  map_zero' := rfl
  map_add' _ _ := RefinedPole.ext (add_zero _).symm rfl
  monotone' := fun _ _ h => ⟨le_rfl, h⟩

variable (f g : Duration p)

@[simp] theorem away_ofDuration : (ofDuration f).away = 0 := rfl
@[simp] theorem here_ofDuration : (ofDuration f).here = f := rfl

@[simp] theorem mass_ofDuration [Mass Pole ℝ] :
    mass (ofDuration f) = mass f := by simp [mass_eq]

@[simp] theorem ofDuration_le_ofDuration : ofDuration f ≤ ofDuration g ↔ f ≤ g := by
  simp [le_iff]

@[simp] theorem ofDuration_nonneg : 0 ≤ ofDuration f ↔ 0 ≤ f := by simp [nonneg_iff]

@[simp] theorem apart_ofDuration_left [Apart Pole] :
    apart (ofDuration f) P ↔ apart f P.here := by simp [apart_iff, Apart.zero_left]

@[simp] theorem apart_ofDuration_right [Apart Pole] :
    apart P (ofDuration f) ↔ apart P.here f := by
  have h : apart P.away 0 := Apart.symm (Apart.zero_left _)
  simp [apart_iff, h]

end Duration

section Ordinary

open Classical in
private theorem atBase_apply (v : Place ℚ) (x : Label) :
    Pole.atBase v x = if x ∈ Label.baseSet v then 1 else 0 := rfl

/-- The distinguished component of an ordinary pole, still ordinary. -/
def localPart (p : Nat.Primes) : Pole →+o Pole where
  toFun A := A * Pole.atBase (.finite p)
  map_zero' := zero_mul _
  map_add' _ _ := add_mul ..
  monotone' := by
    intro A B h x
    change A x * _ ≤ B x * _
    apply mul_le_mul_of_nonneg_right (h x)
    rw [atBase_apply]
    split <;> norm_num

variable (A B : Pole)

open Classical in
theorem localPart_apply (x : Label) :
    localPart p A x = if x ∈ Label.baseSet (.finite p) then A x else 0 := by
  change A x * Pole.atBase (.finite p) x = _
  rw [atBase_apply]
  split <;> simp

/-- Part of a pole away from the distinguished place. -/
def awayPart (p : Nat.Primes) : Pole →+o Pole where
  toFun A := A - localPart p A
  map_zero' := by simp
  map_add' A B := by simp only [map_add]; exact add_sub_add_comm ..
  monotone' := by
    intro A B h x
    change A x - localPart p A x ≤ B x - localPart p B x
    rw [localPart_apply, localPart_apply]
    split <;> simp [h x]

open Classical in
theorem awayPart_apply (x : Label) :
    awayPart p A x = if x ∈ Label.baseSet (.finite p) then 0 else A x := by
  change A x - localPart p A x = _
  rw [localPart_apply]
  split <;> simp

theorem awayPart_add_localPart (p : Nat.Primes) (A : Pole) :
    awayPart p A + localPart p A = A :=
  sub_add_cancel _ _

@[simp] theorem awayPart_awayPart :
    awayPart p (awayPart p A) = awayPart p A := by
  ext; rw [awayPart_apply, awayPart_apply]; split <;> rfl

@[simp] theorem localPart_localPart :
    localPart p (localPart p A) = localPart p A := by
  ext; rw [localPart_apply, localPart_apply]; split <;> rfl

@[simp] theorem localPart_awayPart : localPart p (awayPart p A) = 0 := by
  ext; rw [localPart_apply, awayPart_apply]; split <;> rfl

@[simp] theorem awayPart_localPart : awayPart p (localPart p A) = 0 := by
  ext; rw [awayPart_apply, localPart_apply]; split <;> rfl

@[simp] theorem awayPart_away : awayPart p P.away = P.away := by
  ext x; rw [awayPart_apply]; split
  · exact (P.away_vanishes x ‹_›).symm
  · rfl

@[simp] theorem localPart_away : localPart p P.away = 0 := by
  rw [← awayPart_away P, localPart_awayPart]

@[simp] theorem localPart_atBase : localPart p (Pole.atBase (.finite p)) = Pole.atBase (.finite p) := by
  ext x; rw [localPart_apply, atBase_apply]; split <;> rfl

@[simp] theorem awayPart_atBase : awayPart p (Pole.atBase (.finite p)) = 0 := by
  rw [← localPart_atBase, awayPart_localPart]

end Ordinary

end RefinedPole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
