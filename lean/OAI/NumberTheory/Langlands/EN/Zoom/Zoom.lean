module

public import OAI.NumberTheory.Langlands.EN.GeoUL.RepAt.Fixed
public import OAI.NumberTheory.Langlands.EN.Solar.SolarDefs

/-!
# Zoom around zero (on fixed finite labels)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

namespace Zoom

open Filter
open scoped Topology

abbrev U : UFrame ℕ := .omega

/-- Cooling factor. -/
def t (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

lemma t_pos (n) : 0 < t n := by unfold t; positivity

/-- Scales for zoom. -/
abbrev scale : ULScale ℕ where
  R _ := 1
  T := t
  R_pos _ := zero_lt_one
  T_pos := t_pos

@[simp] lemma scale_R (n) : scale.R n = 1 := rfl
@[simp] lemma scale_T (n) : scale.T n = t n := rfl
@[simp] lemma scale_D (n) : scale.D n = t n := by simp [ULScale.D]
@[simp] lemma scale_L (n) : scale.L n = t n := by simp [ULScale.L]

end Zoom

/-- A zoomed geometry. -/
structure Zoom (G : Geo finiteKit) where
  geo : Geo finiteKit
  ul : GeoUL Zoom.U.fixedLens Zoom.scale (fun _ => G) geo
  cool : Solar G geo
  cool_rep {A : Lab finiteKit} (x : State G A) :
    ul.Rep (fun i => interp 0 x (Zoom.t i)) (cool x)

lemma Zoom.rate {G : Geo finiteKit} (Z : Zoom G) (A) : rate Z.geo A = rate G A := by
  refine tendsto_nhds_unique (Z.ul.rate A) ?_
  change Filter.Tendsto (fun _ => G.rate A / 1) _ _
  simp

end OAI.NumberTheory.Langlands.EN
