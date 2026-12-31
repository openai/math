module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Projector
import Mathlib.Tactic.Abel

/-!
# Actor adjustments through a filtered wall

Suppose the columns of an actor cap A specialize into the origin line at
our wall. Adjust A to match a fixed projector O at that line, and do likewise
after n-fold multiplication. Fee bound O(n²) times the actor fee.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED ED.Torsion
open Projector
open Cap

variable {R : Type} [CommRing R] [Algebra K0 R]

/-- Hypotheses on the budget and wall test for static actor entries.
`B d` budgets a d-fold fee. `J d` also passes the wall test. -/
structure Coats (B J : ℕ → AddSubgroup R) : Prop where
  mono : Monotone B
  wall : Monotone J
  const (x : K0) : algebraMap K0 R x ∈ B 0
  le (d : ℕ) : J d ≤ B d
  mul {d e a b} : a ∈ B d → b ∈ B e → a * b ∈ B (d + e)
  right {d e a b} : a ∈ B d → b ∈ J e → a * b ∈ J (d + e)

namespace Coats

variable {B J : ℕ → AddSubgroup R} (h : Coats B J)
variable {O A D : Mat R} {d e : ℕ}
include h

theorem left {a b} (ha : a ∈ J d) (hb : b ∈ B e) : a * b ∈ J (d + e) := by
  rw [mul_comm, add_comm]
  exact h.right hb ha

theorem rightM (ha : A ∈ (B d).matrix) (hd : D ∈ (J e).matrix) :
    A * D ∈ (J (d + e)).matrix := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => h.right (ha i k) (hd k j)

theorem leftM (ha : A ∈ (J d).matrix) (hd : D ∈ (B e).matrix) :
    A * D ∈ (J (d + e)).matrix := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => h.left (ha i k) (hd k j)

private theorem one : (1 : Mat R) ∈ (B 0).matrix := by
  intro i j
  rw [Matrix.one_apply]
  split
  · simpa using h.const 1
  · exact zero_mem _

private theorem copy (o : O ∈ (B 0).matrix) (d : ℕ) : O ∈ (B d).matrix :=
  fun i j => h.mono (Nat.zero_le _) (o i j)

private theorem budget (o : O ∈ (B d).matrix) (e : A - O ∈ (J d).matrix) :
    A ∈ (B d).matrix := by
  intro i j
  simpa using add_mem (h.le d (e i j)) (o i j)

private theorem pair_induction {s : Set (R × R)}
    (hs : ∀ p ∈ s, p.1 ∈ B e ∧ p.2 ∈ B e ∧ p.1 - p.2 ∈ J e)
    {p : R × R} (hp : Built s d p) :
    p.1 ∈ B (d * e) ∧ p.2 ∈ B (d * e) ∧ p.1 - p.2 ∈ J (d * e) := by
  induction hp with
  | const d' a =>
    have m := h.mono (Nat.zero_le (d' * e)) (h.const a)
    exact ⟨m, m, by change algebraMap K0 R a - algebraMap K0 R a ∈ _; rw [sub_self]; exact zero_mem _⟩
  | var ha => rw [one_mul]; exact hs _ ha
  | add _ _ i j =>
    exact ⟨add_mem i.1 j.1, add_mem i.2.1 j.2.1, by
      rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]
      exact add_mem i.2.2 j.2.2⟩
  | mul _ _ i j =>
    rw [add_mul]
    exact ⟨h.mul i.1 j.1, h.mul i.2.1 j.2.1, by
      simpa only [mul_sub, sub_mul, sub_add_sub_cancel, Prod.fst_mul, Prod.snd_mul] using
        add_mem (h.right i.1 j.2.2) (h.left i.2.2 j.2.1)⟩

variable [Quartic] [Package]

private theorem pair_times
    (a : A ∈ (B d).matrix) (b : D ∈ (B d).matrix) (ab : A - D ∈ (J d).matrix)
    (n : ℤ) :
    times n A ∈ (B ((2 * n.natAbs ^ 2 + 1) * d)).matrix ∧
    times n A - times n D ∈ (J ((2 * n.natAbs ^ 2 + 1) * d)).matrix := by
  let Q : Mat (R × R) := Matrix.of fun i j => (A i j, D i j)
  have aux i j := h.pair_induction (e := d) (by
    rintro _ ⟨k, l, rfl⟩
    exact ⟨a k l, b k l, ab k l⟩) (times_built Q n i j)
  have m₁ : (times n Q).map (AlgHom.fst K0 R R) = times n A := map_times _ n Q
  have m₂ : (times n Q).map (AlgHom.snd K0 R R) = times n D := map_times _ n Q
  rw [← m₁, ← m₂]
  exact ⟨fun i j => (aux i j).1, fun i j => (aux i j).2.2⟩

/-- From valuation for the transverse columns, obtain entrywise valuation
for the difference with the origin cap, by a quadratic adjustment. -/
theorem rebase {x : Line R}
    (hO : Caps O 0) (hA : Caps A x) (o : O ∈ (B 0).matrix) (a : A ∈ (B d).matrix)
    (hp : (1 - O) * A ∈ (J d).matrix) :
    ∃ D, Caps D x ∧ D - O ∈ (J (d + d)).matrix := by
  refine ⟨A + adjust A O, (caps_iff hA _).mpr (same_add_adjust hA.idem O), ?_⟩
  have eq : A + adjust A O - O = A * ((1 - O) * A) +
      (1 - O) * A * O - Matrix.trace ((1 - O) * A) • O := by
    unfold adjust
    rw [mul_sub, sub_mul 1, mul_one, one_mul, mul_sub, sub_mul, hO.sandwich,
      Matrix.trace_sub, hA.trace_eq, sub_smul, one_smul, hA.idem, mul_assoc A]
    abel
  rw [eq]
  refine sub_mem (add_mem (h.rightM a hp) (h.leftM hp (h.copy o d))) ?_
  intro i j
  exact h.left (sum_mem (fun k _ => hp k k)) (h.copy o d i j)

/-- Actor agreement to quadratic fee after multiplication-by-n. -/
theorem rebase_times {x : Line R}
    (hO : Caps O 0) (hA : Caps A x) (o : O ∈ (B 0).matrix) (a : A ∈ (B 1).matrix)
    (hp : (1 - O) * A ∈ (J 1).matrix) (n : ℤ) :
    ∃ D, Caps D (n • x) ∧ D - O ∈ (J (4 * (2 * n.natAbs ^ 2 + 1))).matrix := by
  obtain ⟨C, c, hc⟩ := h.rebase hO hA o a hp
  obtain ⟨b, e⟩ := h.pair_times (h.budget (h.copy o _) hc) (h.copy o _) hc n
  have hto : Caps (times n O) 0 := by simpa using hO.times n
  have he := h.rightM (sub_mem h.one o) e
  have : (1 - O) * times n O = 0 := by
    rw [sub_mul, one_mul, ((caps_iff hO _).mp hto).1, sub_self]
  rw [mul_sub, this, sub_zero, zero_add] at he
  rw [show 4 * (2 * n.natAbs ^ 2 + 1) =
    (2 * n.natAbs ^ 2 + 1) * 2 + (2 * n.natAbs ^ 2 + 1) * 2 by omega]
  exact h.rebase hO (c.times n) o b he

end Coats

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
