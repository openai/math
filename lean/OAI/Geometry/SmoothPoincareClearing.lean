/-
Copyright 2026 The Formal Conjectures Authors.

The statement is adapted from FormalConjectures.Millennium.Poincare,
based on Junyan Xu’s formalization in Mathlib.Geometry.Manifold.PoincareConjecture.
Copyright (c) 2024 Junyan Xu. All rights reserved.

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
import OAI.Geometry.ExoticSphere

/-!
# The smooth Poincaré conjecture in dimension four

The exotic four-sphere gives a witness in `Type`. Pulling its atlas back along
`ULift.down` gives a diffeomorphic manifold in each universe. The homeomorphism
to the standard sphere supplies Hausdorffness and the homotopy equivalence.
-/

universe u

namespace OAI.Geometry.SmoothPoincareClearing

open scoped _root_.Manifold ContDiff ContinuousMap

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

local macro:max "𝕊" noWs n:superscript(term) : term =>
  `(Metric.sphere (0 : EuclideanSpace ℝ (Fin ($(⟨n.raw[0]⟩) + 1))) 1)

/-- Every Hausdorff smooth manifold of dimension `n` homotopy equivalent to the
standard sphere is diffeomorphic to it. -/
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)

/-- The smooth Poincaré conjecture fails in dimension four. -/
theorem smooth_dimension_four_false : ¬ SmoothConjectureFor.{u} 4 := by
  intro h
  obtain ⟨M, t, c, m, e, hempty⟩ :=
    ExoticSphere.exists_homeomorph_isEmpty_diffeomorph_sphere_four
  let : ChartedSpace (ℝ^4) (ULift.{u} M) :=
    { atlas := Homeomorph.ulift.transOpenPartialHomeomorph '' atlas (ℝ^4) M
      chartAt x := Homeomorph.ulift.transOpenPartialHomeomorph (chartAt (ℝ^4) x.down)
      mem_chart_source x := mem_chart_source (ℝ^4) x.down
      chart_mem_atlas x := ⟨_, chart_mem_atlas (ℝ^4) x.down, rfl⟩ }
  have : IsManifold (𝓡 4) ∞ (ULift.{u} M) := by
    refine { compatible := ?_ }
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    -- Transitions between pulled-back charts are definitionally the original transitions.
    change a.symm.trans b ∈ contDiffGroupoid ∞ (𝓡 4)
    exact (contDiffGroupoid ∞ (𝓡 4)).compatible ha hb
  -- In the preferred charts both maps have the coordinate expression of the identity.
  let d : ULift.{u} M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M :=
    { toEquiv := Equiv.ulift
      contMDiff_toFun x := contMDiffAt_iff.mpr ⟨Homeomorph.ulift.continuous.continuousAt,
        (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 4) (n := ∞) (x := x.down))).2⟩
      contMDiff_invFun x := contMDiffAt_iff.mpr ⟨Homeomorph.ulift.symm.continuous.continuousAt,
        (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 4) (n := ∞) (x := x))).2⟩ }
  let E := d.toHomeomorph.trans e
  have := E.symm.t2Space
  obtain ⟨f⟩ := h (ULift.{u} M) E.toHomotopyEquiv
  exact hempty.false (d.symm.trans f)

end OAI.Geometry.SmoothPoincareClearing
