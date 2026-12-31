module

public import OAI.Geometry.Langlands.EF.DSLCore
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Trivalent tensor boxes with height bound

We sometimes need a much sharper bound on entries than the naïve one
(exponential in volume).
-/

public section

namespace OAI.Geometry.Langlands.EF

structure TBox (v h : ℕ) {α : Type} [Bits α] (T : α → ℤ) : Prop where
  tv : TV v T
  bound x : |T x| ≤ 2 ^ h

variable {α β : Type} [Bits α] [Bits β] {v w h k : ℕ} {T U : α → ℤ}

lemma TV.box (ht : TV v T) : TBox v v T :=
  ⟨ht, fun x => by simpa using (Int.ofNat_le.mpr (ht.small_eval x))⟩

lemma TV.ibox {p : α → Prop} (hp : TV v (fun x => iv (p x))) :
    TBox v 0 (fun x => iv (p x)) := by
  refine ⟨hp, fun x => ?_⟩
  by_cases h : p x <;> simp [h]

namespace TBox

lemma congr (ht : TBox v h T) (e : ∀ x, T x = U x) : TBox v h U :=
  funext e ▸ ht

lemma mono (ht : TBox v h T) (hv : v ≤ w) (hh : h ≤ k) : TBox w k T :=
  ⟨ht.tv.mono hv, fun x => (ht.bound x).trans (pow_le_pow_right₀ (by decide) hh)⟩

lemma rewire {f : β → α} (ht : TBox v h T) (hf : Rewire f) :
    TBox v h (fun x => T (f x)) :=
  ⟨ht.tv.rewire hf, fun _ => ht.bound _⟩

lemma comp {f : β → α} (ht : TBox v h T) (hf : TC w f) :
    TBox (v + w) h (fun x => T (f x)) :=
  ⟨ht.tv.comp hf, fun _ => ht.bound _⟩

lemma mul (ht : TBox v h T) (hu : TBox w k U) :
    TBox (v + w) (h + k) (fun x => T x * U x) := by
  refine ⟨ht.tv.mul hu.tv, fun x => ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul (ht.bound _) (hu.bound _) (abs_nonneg _) (pow_nonneg (by decide) _)

lemma trace {F : α × β → ℤ} (hF : TBox v h F) :
    TBox (v + width β) (h + width β) (fun x => ∑ᶠ y, F (x, y)) := by
  refine ⟨hF.tv.trace, fun x => (FS.abs_sum_le _).trans ?_⟩
  refine (FS.sum_le fun y => hF.bound (x, y)).trans ?_
  rw [FS.sum_const, nsmul_eq_mul, Bits.card, Nat.cast_pow, Nat.cast_ofNat,
    pow_add, mul_comm]

variable {ι : Type} [Finite ι] {F : ι → α → ℤ}

lemma finprod {v h : ι → ℕ} (hF : ∀ i, TBox (v i) (h i) (F i)) :
    TBox (∑ᶠ i, v i) (∑ᶠ i, h i) (fun x => ∏ᶠ i, F i x) := by
  refine ⟨TV.finprod fun i => (hF i).tv, fun x => ?_⟩
  rw [FS.abs_prod, FS.pow_sum]
  exact FS.prod_le (fun _ => abs_nonneg _) (fun i => (hF i).bound x)

lemma finprod₀ (hF : ∀ i, TBox v h (F i)) :
    TBox (Nat.card ι * v) (Nat.card ι * h) (fun x => ∏ᶠ i, F i x) := by
  simpa [FS.sum_const] using finprod hF

end TBox

end OAI.Geometry.Langlands.EF
