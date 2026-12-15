/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
/-
The gcd statement is adapted from Formal Conjectures.
https://github.com/google-deepmind/formal-conjectures/blob/9ffa7bd5a460631db90ce965bf3121f3d66d31fb/FormalConjectures/Wikipedia/BealConjecture.lean#L28-L40
-/
import Mathlib.Algebra.GCDMonoid.Finset
import OAI.NumberTheory.Beal.Main

/-!
# Beal's conjecture in terms of the greatest common divisor

The namespace and proposition follow the Formal Conjectures statement.
-/

namespace BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

/-- A common prime divides the gcd, which is positive since the first base is nonzero. -/
theorem beal_conjecture : bealConjecture := by
  intro A B C x y z hA hB hC hx hy hz heq
  obtain ⟨p, hp, hpA, hpB, hpC⟩ := OAI.NumberTheory.Beal.conjecture A B C x y z
    (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hC) hx hy hz heq
  have hd : p ∣ Finset.gcd {A, B, C} id := by
    rw [Finset.dvd_gcd_iff]
    simp [hpA, hpB, hpC]
  have hg : Finset.gcd {A, B, C} id ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨A, Finset.mem_insert_self .., hA⟩
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hd)

end BealConjecture
