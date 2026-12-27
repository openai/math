/-
Copyright 2026 The Formal Conjectures Authors.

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

public import OAI.NumberTheory.BSD.FormalConjectures
public import OAI.NumberTheory.ShaFiniteness.Continuous

@[expose] public noncomputable section

namespace WeierstrassCurve.Affine

open Projective HasseWeil _root_.NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)

/-- The predicted leading coefficient with the unnormalised regulator. -/
def bsdQuotient [E.IsElliptic] [Module.Finite ℤ E.Point] : ℝ :=
  E.period * Point.regulator E * Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct /
      (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

/-- Strong BSD over a number field, including finiteness of the Tate–Shafarevich group. -/
def StrongBSD [E.IsElliptic] [Module.Finite ℤ E.Point] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

end NumberField

end WeierstrassCurve.Affine

end
