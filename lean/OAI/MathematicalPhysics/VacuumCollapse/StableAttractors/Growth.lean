module

public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Countably many slow scales at the carrier frequency

For the ultrafilter in the power calculus of Conv.1, we keep a countable
sequence of extra indices for making slow choices without diagonal arguments.
Each is larger than any function of its predecessors but slower than
the final index. Construction: finite Fubini powers of a free ultrafilter,
taking a free ultrafilter limit of these.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Growth

open Filter

public def slot : ℕ → ℕ → ℕ
  | 0, n => (Nat.unpair n).1
  | i+1, n => slot i (Nat.unpair n).2

private def stages : ℕ → Ultrafilter ℕ
  | 0 => hyperfilter ℕ
  | i+1 => (hyperfilter ℕ).bind fun a => (stages i).map (Nat.pair a)

public def uf : Ultrafilter ℕ := (hyperfilter ℕ).bind stages

private theorem step (n : ℕ) (p : ℕ → Prop) :
    (∀ᶠ k in stages (n+1), p k) ↔
    (∀ᶠ a in hyperfilter ℕ, ∀ᶠ b in stages n, p (Nat.pair a b)) := by
  rw [stages]; rfl

private theorem aux (i : ℕ) (f : (Fin i → ℕ) → ℕ) (n : ℕ) (h : i < n) :
    ∀ᶠ k in stages n, f (fun j => slot j k) ≤ slot i k := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [step]
      have ha : ∀ᶠ a in hyperfilter ℕ, f Fin.elim0 ≤ a :=
        Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
      refine ha.mono fun a h => Eventually.of_forall fun b => ?_
      rw [Subsingleton.elim (fun j : Fin 0 => slot j (Nat.pair a b)) Fin.elim0]
      simpa [slot] using h
  | succ i ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [step]
      refine Eventually.of_forall fun a =>
        (ih (fun x => f (Fin.cons a x)) n (Nat.lt_of_succ_lt_succ h)).mono fun b h => ?_
      have hslots : (fun j : Fin (i+1) => slot j (Nat.pair a b)) =
          Fin.cons a (fun j => slot j b) := by
        ext j
        cases j using Fin.cases <;> simp [slot]
      rw [hslots]
      simpa [slot] using h

public theorem le_slot (i : ℕ) (f : (Fin i → ℕ) → ℕ) :
    ∀ᶠ k in uf, f (fun j => slot j k) ≤ slot i k := by
  have h : ∀ᶠ n in hyperfilter ℕ, i < n := Nat.hyperfilter_le_atTop (eventually_gt_atTop _)
  change ∀ᶠ n in hyperfilter ℕ, ∀ᶠ k in stages n, f (fun j => slot j k) ≤ slot i k
  exact h.mono fun n => aux i f n

public theorem slot_le_id (i k : ℕ) : slot i k ≤ k := by
  induction i generalizing k with
  | zero => exact Nat.unpair_left_le k
  | succ i ih => exact (ih _).trans (Nat.unpair_right_le k)

public theorem le_id (n : ℕ) : ∀ᶠ k in uf, n ≤ k :=
  (le_slot 0 fun _ => n).mono fun _ h => h.trans (slot_le_id _ _)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Growth
