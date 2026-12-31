module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Defs

/-!
# Zoom and the gentle sheet

At the red source, use the comoving (zoom) label `Frame.label`.
Its angular part coincides with the gentle label up to an angular
chart `toY` on the sheet. This chart identifies generators (other
than the sink) with the angular plane.

In comoving coordinates we see a limiting graph for the horizon:
longitudinal coordinate `zFace` as a function of zoom-angular position.
This gives weighted graph bounds in aligned coordinates and control
of the gap appearing in [V] packets. Cf. Hb2 and Md2.1.

This file contains the interface; use with frame calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
@[expose] public section
noncomputable section

open Bichar SmoothBranching.Frame Set Filter Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {a : ℕ}

/-- Situation: red aligned with the source. -/
structure Matched (h : Sheet) (g : Met) (P : ℝ) (src sink : ℝ → V 3)
    (r : Rates) (s : ℝ → Slot a) : Prop where
  labeling : ∃ ξ, h.Labeling g P ξ
  facing : ∀ t x, 0 < h.facing t x
  ns : h.NS g 1 src sink
  per_src : Function.Periodic src P
  per_sink : Function.Periodic sink P
  aligned : Aligned P g r s
  red : seam s = h.phase 0 (src 0)
  cd : ∀ t, ContDiffAt ℝ (a + 20 : ℕ) g ((s t).pt t)

section

variable (h : Sheet) (g : Met) (r : Rates) (s : ℝ → Slot a)

/-- Chart sending initial angle on the sheet to limiting zoom angle. -/
def toY (x : V 3) : V 2 :=
  sp (Frame.label g r s 0 (h.phase 0 x)).1

/-- Inverse angular zoom chart on the sheet. -/
def toA (y : V 2) : V 3 :=
  Classical.epsilon fun x =>
    rad x = 1 ∧ HasLabel g r s 0 (h.phase 0 x) ∧ h.toY g r s x = y

/-- Limiting graph in comoving coordinates. -/
def zFace (y : V 2) : ℝ :=
  (Frame.label g r s 0 (h.phase 0 (h.toA g r s y))).1 0

/-- Gap slope in aligned longitudinal direction at the red source. -/
def gapSlope (t : ℝ) : ℝ :=
  deriv (fun z => h.gap (tx t ((s t).X (tx z 0)))) 0

/-- Gap in zoom variables with longitudinal slope normalized at the source. -/
def scaledGap (t : ℝ) (v : V 3) : ℝ :=
  h.gap (tx t ((s t).X (r.dil t * v))) / (h.gapSlope s t * r.dil t 0)

/-- Weighted bounds for the graph, in aligned coordinates. -/
def FaceBound (C δ : ℝ) : Prop :=
  ∀ (t : ℝ) (x : V 3) (u : ℝ), ‖x‖ ≤ δ → ‖sp (r.dil (-u) * x)‖ ≤ 1 →
    (h.gap (tx t ((s t).X x)) ≤ 0 → x 0 ≤ C * Real.exp (u * r.κ)) ∧
    (0 ≤ h.gap (tx t ((s t).X x)) → - (C * Real.exp (u * r.κ)) ≤ x 0)

end

structure ZoomFacts (h : Sheet) (g : Met) (P : ℝ) (src sink : ℝ → V 3)
    (r : Rates) (s : ℝ → Slot a) : Prop where
  ray {t : ℝ} {e : Phase} :
    HasLabel g r s t e ↔ h.Approaches g t e ∧ h.labelAt g t e 0 ≠ sink 0
  angular {t : ℝ} {e l : Phase} (hl : Frame.Label g r s t e l) :
    sp l.1 = h.toY g r s (h.labelAt g t e 0)
  sheet {x : V 3} (hx : rad x = 1) (hn : x ≠ sink 0) :
    HasLabel g r s 0 (h.phase 0 x)
  rad_toA (y : V 2) : rad (h.toA g r s y) = 1
  toA_ne (y : V 2) : h.toA g r s y ≠ sink 0
  toA_toY {x : V 3} (hx : rad x = 1) (hn : x ≠ sink 0) :
    h.toA g r s (h.toY g r s x) = x
  toY_toA (y : V 2) : h.toY g r s (h.toA g r s y) = y
  cd_toY {x : V 3} (hx : rad x = 1) (hn : x ≠ sink 0) :
    ContDiffAt ℝ 1 (h.toY g r s) x
  cd_toA : ContDiff ℝ 1 (h.toA g r s)
  cd_zFace : ContDiff ℝ 1 (h.zFace g r s)
  toA_zero : h.toA g r s 0 = src 0
  zFace_zero : h.zFace g r s 0 = 0
  echo_toA (n : ℤ) (y : V 2) :
    h.toA g r s (sp (r.dil (n*P)) * y) = h.step g 0 (h.toA g r s y) (n*P)
  echo_zFace (n : ℤ) (y : V 2) :
    h.zFace g r s (sp (r.dil (n*P)) * y) = r.dil (n*P) 0 * h.zFace g r s y
  slope_pos (t : ℝ) : 0 < h.gapSlope s t
  slope_per : Function.Periodic (h.gapSlope s) P
  slope_cont : Continuous (h.gapSlope s)
  gap (v : V 3) :
    Tendsto (fun p : ℝ × V 3 => h.scaledGap r s p.1 p.2) (atBot ×ˢ 𝓝 v)
      (𝓝 (v 0 - h.zFace g r s (sp v)))
  project (v : V 3) :
    Tendsto (fun p : ℝ × V 3 => h.step g p.1 (angle ((s p.1).X (r.dil p.1 * p.2))) 0)
      (atBot ×ˢ 𝓝 v) (𝓝 (h.toA g r s (sp v)))
  bound : ∃ C > 0, ∃ δ > 0, h.FaceBound r s C δ

/-- Comparison conclusions. -/
structure ZoomLimit (h : Hy Sheet) (g : Hy Met) (r : Hy Rates) (s : Hy (ℝ → Slot a))
    (h₀ : Sheet) (g₀ : Met) (sink₀ : ℝ → V 3) (r₀ : Rates) (s₀ : ℝ → Slot a) : Prop where
  toY {x : V 3} (hx : rad x = 1) (hn : x ≠ sink₀ 0) :
    TendsCAt 1 uf (fun _ => h.toY g r s) (h₀.toY g₀ r₀ s₀) x
  toA (y : V 2) :
    TendsCAt 1 uf (fun _ => h.toA g r s) (h₀.toA g₀ r₀ s₀) y
  zFace (y : V 2) :
    TendsCAt 1 uf (fun _ => h.zFace g r s) (h₀.zFace g₀ r₀ s₀) y
  gap {v₀ : V 3} {t : Hy ℝ} {v : Hy (V 3)} (ht : Near atBot t) (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (v₀ 0 - h₀.zFace g₀ r₀ s₀ (sp v₀))) (h.scaledGap r s t v)
  bound : ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ Ev (h.FaceBound r s C δ)

class ZoomGentleAPI : Prop where
  /-- Identification of labels and weighted bounds at the horizon. -/
  zoom {a : ℕ} {h : Sheet} {g : Met} {P : ℝ} {src sink : ℝ → V 3} {r : Rates} {s : ℝ → Slot a}
      (H : h.Matched g P src sink r s) : h.ZoomFacts g P src sink r s

  /-- The chart and bounds under perturbation. -/
  zoomLimit {a : ℕ} {h₀ : Sheet} {g₀ : Met} {P : ℝ} {src₀ sink₀ : ℝ → V 3}
      {r₀ : Rates} {s₀ : ℝ → Slot a}
      {h : Hy Sheet} {g : Hy Met} {r : Hy Rates} {s : Hy (ℝ → Slot a)}
      {U : Set (V 4)}
      (H : h₀.Matched g₀ P src₀ sink₀ r₀ s₀)
      (target : Ev (∃ src sink, h.Matched g P src sink r s))
      (inside : h₀.InRegion U)
      (base : BaseLimit uf (fun _ => g) g₀ U)
      (metric : TendsCOn 2 uf (fun _ => g) g₀ U)
      (red : ∀ t, TendsCAt (a + 20 : ℕ) uf (fun _ => g) g₀ ((s₀ t).pt t))
      (sheet : TendsCOn 1 uf (fun _ => h.state) h₀.state {v | rad v.2 = 1})
      (rates : Near (𝓝 r₀) r)
      (slots : TendsCOn 5 uf (fun _ => s) s₀ univ) :
    ZoomLimit h g r s h₀ g₀ sink₀ r₀ s₀

namespace Matched
export ZoomGentleAPI (zoom zoomLimit)
end Matched

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
