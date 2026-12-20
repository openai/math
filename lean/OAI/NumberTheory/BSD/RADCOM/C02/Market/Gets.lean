module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Asset

/-! # Availability in the limit -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open Filter

variable {X : Type*} [AddCommMonoid X] [PartialOrder X] [Purse X]
variable {J : Type*}

/-- Payment eventually, up to arbitrarily small error. -/
def Gets (l : Filter J) (x : J → X) (y : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, x j + y ≤ x j + cash ε

namespace Gets
variable [IsOrderedAddMonoid X]
variable {l : Filter J} {x x' : J → X} {y z : X}

lemma iff_free : Gets l x y ↔ Free (Fog.of l (fun _ => y)) (Fog.of l x) := by
  rw [Free, ← Fog.of_add, Fog.le_iff]
  rfl

lemma of_free (h : ∀ᶠ j in l, Free y (x j)) : Gets l x y := by
  rw [iff_free, Free, ← Fog.of_add]
  exact Fog.mk_mono h

lemma zero : Gets l x 0 := of_free (.of_forall fun _ => free_zero _)

lemma weaken (h : Gets l x y) (g : z ≤ y) : Gets l x z :=
  iff_free.mpr ((iff_free.mp h).weaken (Fog.mk_mono (.of_forall fun _ => g)))

lemma add (h : Gets l x y) (g : Gets l x z) : Gets l x (y + z) := by
  rw [iff_free, Fog.of_add]
  exact (iff_free.mp h).add (iff_free.mp g)

lemma sum {I : Type*} {s : Finset I} {f : I → X} (h : ∀ i ∈ s, Gets l x (f i)) :
    Gets l x (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma more (h : Gets l x y) (g : ∀ᶠ j in l, ∃ z, x' j = x j + z) : Gets l x' y :=
  fun ε hε => ((h _ hε).and g).mono fun _ ⟨hp, z, eq⟩ => by
    rw [eq, add_right_comm, add_right_comm _ z (cash _)]
    exact add_le_add_left hp z

lemma close (h : ∀ ε : ℝ, 0 < ε → ∃ z, Gets l x z ∧ y ≤ z + cash ε) : Gets l x y := by
  intro ε hε
  obtain ⟨z,g,e⟩ := h _ (half_pos hε)
  refine (g _ (half_pos hε)).mono fun j m => ?_
  calc
    x j + y ≤ x j + z + cash (ε/2) := by rw [add_assoc]; gcongr
    _ ≤ x j + cash (ε/2) + cash (ε/2) := add_le_add_left m _
    _ = x j + cash ε := by rw [add_assoc, ← map_add, add_halves]

open OAI.NumberTheory.RankCircuits in
lemma pre {S : Scene} {p : Nat.Primes} {α β : Type} {a : J → Ledger S p α}
    {b : Ledger S p α} (h : Gets l a b) (g : β → α) :
    Gets l (fun j => pre g (a j)) (pre g b) :=
  fun ε hε => (h _ hε).mono fun _ m => by simpa only [map_add, pre_cash] using pre_mono g m

end Gets
end OAI.NumberTheory.BSD.RADCOM.Dusk
