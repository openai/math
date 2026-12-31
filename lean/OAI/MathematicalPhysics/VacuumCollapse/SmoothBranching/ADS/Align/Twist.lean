module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Twisted boundary marking

For exteriors extending globally in time, we allow reparametrized clocks
at the wall, together with a time-dependent rotation. In particular this
includes screw motions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false

@[expose] public section
noncomputable section

open Canvas
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise

structure Twist where
  clock : ℝ → ℝ
  rot : ℝ → Mat 3 3

namespace Twist

def map (t : Twist) (p : V 4) : V 4 :=
  tx (t.clock (p 0)) (t.rot (p 0) *ᵥ sp p)

@[simp] lemma map_time (t : Twist) (p : V 4) : t.map p 0 = t.clock (p 0) := rfl

lemma sp_map (t : Twist) (p : V 4) :
    sp (t.map p) = t.rot (p 0) *ᵥ sp p := sp_tx ..

def ident : Twist where
  clock := id
  rot _ := 1

def comp (t s : Twist) : Twist where
  clock := t.clock ∘ s.clock
  rot x := t.rot (s.clock x) * s.rot x

def inv (t : Twist) : Twist where
  clock := Function.invFun t.clock
  rot x := (t.rot (Function.invFun t.clock x))ᵀ

@[simp] lemma ident_map : ident.map = id := by funext p; simp [ident, map]

lemma comp_map (t s : Twist) : (t.comp s).map = t.map ∘ s.map := by
  funext p
  simp [comp, map, Matrix.mulVec_mulVec]

/-- Twisted mark on the Canvas boundary. -/
def mark (t : Twist) : V 4 → cyl := Canvas.mark 1 ∘ t.map

structure Good (t : Twist) : Prop where
  smooth_clock : ContDiff ℝ ∞ t.clock
  smooth_rot : ContDiff ℝ ∞ t.rot
  bijective : Function.Bijective t.clock
  pos (x : ℝ) : 0 < deriv t.clock x
  ortho (x : ℝ) : (t.rot x)ᵀ * t.rot x = 1

/-- Match to second order at the entire wall. -/
structure Aligned (t : Twist) (g : V 4 → Mat 4 4) : Prop extends t.Good where
  match_jet (p : V 4) : rad (sp p) = π / 2 →
    jnorm 2 (g - Coord.pullback t.map emptyMetric) p = 0

class API : Prop where
  strictMono_clock {t : Twist} (h : t.Good) : StrictMono t.clock
  rad_map {t : Twist} (h : t.Good) (p : V 4) : rad (sp (t.map p)) = rad (sp p)
  smooth_map {t : Twist} (h : t.Good) : ContDiff ℝ ∞ t.map
  mark_time {t : Twist} (h : t.Good) {p : V 4} (hp : rad (sp p) = π / 2) :
    (t.mark p).1 = t.clock (p 0)
  good_ident : ident.Good
  good_comp {t s : Twist} (ht : t.Good) (hs : s.Good) : (t.comp s).Good
  good_inv {t : Twist} (h : t.Good) : t.inv.Good
  inv_comp {t : Twist} (h : t.Good) : t.inv.comp t = ident
  comp_inv {t : Twist} (h : t.Good) : t.comp t.inv = ident
  wall_good {t : Twist} {g : V 4 → Mat 4 4} {U : Set (V 4)}
    (ht : t.Aligned g) (ho : Open 1 U) (hg : ∀ p ∈ U, Solution 1 ∞ g p) :
    ({ wall 1 g with mark := t.mark } : Wall (flat 4)).Good ∞ U

end Twist

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
