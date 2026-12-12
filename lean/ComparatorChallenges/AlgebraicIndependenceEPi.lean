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
module

public import Mathlib

@[expose] public section

open Real

local notation "e" => exp 1

namespace OAI.NumberTheory.Transcendence.Exponential

/-- Are $e$ and $\pi$ algebraically independent? -/
theorem algebraicIndependent_e_pi :
    AlgebraicIndependent ℚ ![e, π] := by
  sorry

end OAI.NumberTheory.Transcendence.Exponential
