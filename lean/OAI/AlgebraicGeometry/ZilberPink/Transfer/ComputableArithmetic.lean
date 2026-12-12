/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Computability.Primrec.Basic
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro

Mathlib.Topology.Semicontinuity.Basic
Copyright (c) 2021 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Antoine Chambert-Loir, Anatole Dedecker
-/

module

public import Mathlib.Computability.Partrec
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Recursive arithmetic
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
namespace Family

variable {f g : ℕ → ℕ}

lemma c_add (hf : Computable f) (hg : Computable g) : Computable (fun n => f n + g n) :=
  Primrec.nat_add.to_comp.comp hf hg

lemma c_mul (hf : Computable f) (hg : Computable g) : Computable (fun n => f n * g n) :=
  Primrec.nat_mul.to_comp.comp hf hg

lemma c_pow (hf : Computable f) (hg : Computable g) : Computable (fun n => f n ^ g n) :=
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  hp.to_comp.comp hf hg

lemma c_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℕ}
    (hf : ∀ i ∈ s, Computable (f i)) : Computable (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Computable.const 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact c_add (hf _ (Finset.mem_insert_self ..))
      (ih (fun _ h => hf _ (Finset.mem_insert_of_mem h)))
