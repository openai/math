module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup

/-!
# Abelian groups killed by a power of p
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

/-- An abelian group is killed by some power of p. -/
class PPower (p : ℕ) (D : Type) [AddCommGroup D] : Prop where
  exists_kill : ∃ n : ℕ, ∀ x : D, p ^ n • x = 0

namespace PPower

variable {p : ℕ} {D E : Type} [AddCommGroup D] [AddCommGroup E]

lemma of_injective [PPower p E] (f : D →+ E) (hf : Function.Injective f) : PPower p D := by
  obtain ⟨n, hn⟩ := exists_kill (p := p) (D := E)
  exact ⟨n, fun x => hf (by rw [map_nsmul, hn, map_zero])⟩

lemma of_surjective [PPower p D] (f : D →+ E) (hf : Function.Surjective f) : PPower p E := by
  obtain ⟨n, hn⟩ := exists_kill (p := p) (D := D)
  refine ⟨n, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  rw [← map_nsmul, hn, map_zero]

lemma kill_mono {a b : ℕ} (h : a ≤ b) {x : D} (hx : p ^ a • x = 0) :
    p ^ b • x = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hx, smul_zero]

instance (p n : ℕ) : PPower p (ZMod (p ^ n)) :=
  ⟨n, fun x => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

instance [PPower p D] (H : AddSubgroup D) : PPower p H :=
  of_injective H.subtype Subtype.val_injective

instance [PPower p D] (H : AddSubgroup D) : PPower p (D ⧸ H) :=
  of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective _)

instance [PPower p D] [PPower p E] : PPower p (D × E) := by
  obtain ⟨m, hm⟩ := exists_kill (p := p) (D := D)
  obtain ⟨n, hn⟩ := exists_kill (p := p) (D := E)
  exact ⟨max m n, fun x => Prod.ext (kill_mono (le_max_left ..) (hm x.1))
    (kill_mono (le_max_right ..) (hn x.2))⟩

instance {ι : Type} [Finite ι] {F : ι → Type} [∀ i, AddCommGroup (F i)]
    [∀ i, PPower p (F i)] : PPower p (∀ i, F i) := by
  choose n hn using fun i => exists_kill (p := p) (D := F i)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  exact ⟨N, fun x => funext fun i => kill_mono (hN (Set.mem_range_self i)) (hn i (x i))⟩

instance : PPower p Unit := ⟨0, fun _ => rfl⟩

lemma of_card {n : ℕ} (h : Nat.card D = p ^ n) : PPower p D :=
  ⟨n, fun x => by rw [← h, card_nsmul_eq_zero']⟩

lemma isPGroup [PPower p D] : IsPGroup p (Multiplicative D) := by
  obtain ⟨n, hn⟩ := exists_kill (p := p) (D := D)
  exact fun x => ⟨n, hn x⟩

variable (p D) in
lemma card [Fact p.Prime] [Finite D] [PPower p D] : ∃ n : ℕ, Nat.card D = p ^ n :=
  (IsPGroup.iff_card (G := Multiplicative D)).mp isPGroup

end PPower

end OAI.NumberTheory.Langlands.Digit
