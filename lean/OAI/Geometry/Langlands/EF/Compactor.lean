module

public import OAI.Geometry.Langlands.EF.DSLCore
public import Mathlib.Data.Nat.Log

/-!
# Unordered compacting tensor interface

Used in the auxiliary pure tensor-geometric argument EF. For sparse matching of positions in
a network, require a near-linear-volume trivalent realization of a certain 0-1 tensor. Here
we express it via permuting a payload array (the permutation depends on a predicate array).
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

/-- Unordered compaction. `perm x` moves marked (`true`) positions of `x` to a prefix;
direction output→input. Constant `c` absolute across sizes and payload widths.
The particular permutation does not matter; selected nonconstructively. -/
structure Compactor where
  c : ℕ
  perm {n : ℕ} (x : Fin n → Bool) : Equiv.Perm (Fin n)
  spec {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    x (perm x i) = true ↔ i.val < Nat.card {j // x j = true}
  tc_pull (n : ℕ) (α : Type) [Bits α] :
    TC (c * n * (width α + Nat.clog 2 n + 1))
      (fun p : (Fin n → Bool) × (Fin n → α) => fun i => p.2 (perm p.1 i))
  tc_push (n : ℕ) (α : Type) [Bits α] :
    TC (c * n * (width α + Nat.clog 2 n + 1))
      (fun p : (Fin n → Bool) × (Fin n → α) => fun i => p.2 ((perm p.1).symm i))

class Compactor.API : Prop where
  exists_compactor : Nonempty Compactor

end OAI.Geometry.Langlands.EF
