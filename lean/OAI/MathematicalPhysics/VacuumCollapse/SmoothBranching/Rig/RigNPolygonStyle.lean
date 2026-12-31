module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNPolygonPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNHingeDefs

/-!
# Limiting laws for strong legs

The midpoint laws are Jacobi-field comparisons. Use a local frame at
the midpoint (or nearby time), with optical axis along the ray.
Perturb endpoints on the body scale r. In these frames

* the two endpoint variations have the same u-component modulo o(r);
* the midpoint variation is the average, modulo o(r), after identifying
  transverse coordinates by an isometry;
* if the midpoint variation vanishes, the viewing-angle variation there
  is accurately predicted by flat optics.

This formulation uses angular derivative comparisons only for variations
with zero spatial variation at the slice in question (cf Ms–u).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Bichar Ultra
open scoped Matrix Matrix.Norms.Elementwise

sb_fix_matrix

/-- The period and reservation count are large on the cavity scale,
before the very small bend scale is chosen. -/
structure Tune.Style (s : Hy Tune) : Prop where
  good : Ev s.Good
  plan : Std 0 s.toScorePlan
  A : Std 0 s.A
  a : Std 1 s.a
  P : Std 1 s.P
  cavity : s.a ≺ 1
  bend : s.b ≺[Budget.level 1] 1
  width : s.r ≺ (s.b ^ 1000000000)
  tempo : s.H * s.a ^ 6 - s.A ≺ 1
  count : (s.n : ℝ) * s.ε - s.A ≺ 1

def Score.bend (s : Score) (t : Tick) : V 3 :=
  Pi.single 1 (if (s.socket t).isSome then 2 else 1)

namespace Drum

def cornerDiff (p : Drum) (s : Tune) (t : Tick) : V 3 :=
  p.n (s.outgoing t) .future - p.n (s.incoming t) .past

structure FrameStyle (p : Hy Drum) (t : Hy Tick) : Prop where
  frame : ‖(p.v t).E‖ ≲ 1
  det : (p.v t).E.det ≐ 1
  unit : (p.v t).L - 1 ≺ 1
  axial : (p.v t).axialMat.det ≐ 1

structure TipStyle (p : Hy Drum) (s : Hy Tune) (t : Hy Tick) (h : Hy Half) : Prop where
  n : Ev (s.Corner (t.tip h)) → ‖p.n t h - axis‖ ≲ s.b
  T : ‖p.T (t.tip h)‖ ≲ 1
  U : ‖p.U t h‖ ≲ 1
  lower : ∀ y : Hy (V 3), ‖y‖ ≲ ‖p.lin t h y‖

/-- Sky bends are measured in the vertex frames (including the double
bend at an aperture). Gain is especially precise on short legs, using
the cavity clock to set wavelengths. -/
structure Style (p : Hy Drum) (s : Hy Tune) (M : ℝ) : Prop where
  gain : Ev (∀ t, s.Leg t → p.gain t ∈ Icc M⁻¹ M)
  step_gain {t : Hy Tick} : Ev (s.Step t) → p.gain t - 1 ≺ s.ε
  short {t : Hy Tick} : Ev (s.Step t) → p.duration t ≐ s.b * s.a ^ 24
  frame {t : Hy Tick} : Ev (s.Corner t) → FrameStyle p t
  tip {t : Hy Tick} : Ev (s.Leg t) → ∀ h, TipStyle p s t h
  bend {t : Hy Tick} : Ev (s.Corner t) →
    ‖s.b⁻¹ • p.cornerDiff s t - s.bend t‖ ≺ 1

end Drum

namespace Player

def view (p : Player) (g : Met) (t : Tick) (u : ℝ) (v : Vertex)
    (q : Hb.Ends) : Hb.Phase :=
  v.cut.chart (p.state g t u q)

def viewD (p : Player) (s : Tune) (g : Met) (t : Tick) (u : ℝ) (v : Vertex)
    (q : Hb.Ends) (w : ℝ) (x y : V 2) : Hb.Phase :=
  s.r⁻¹ • fderiv ℝ (p.view g t u v) q ((w / s.L, x), y)

structure MidView (p : Hy Player) (s : Hy Tune) (g : Hy Met) (t : Hy Tick)
    (u : Hy ℝ) (q : Hy Hb.Ends) (v : Hy Vertex) : Prop where
  time : Ev (v.x 0 = u)
  aligned : Ev (Aligned g (p.state g t u q) v)
  close : ‖v.E - (p.v t).E‖ ≺ 1
  law : ∃ (R : Hy (Mat 2 2)) (c : Hy ℝ),
    ‖R‖ ≲ 1 ∧ R.det ≐ 1 ∧ c ≐ 1 ∧ Ev (0 < c) ∧
    ∀ (w : Hy ℝ) (x y : Hy (V 2)), w ≲ 1 → ‖x‖ ≲ 1 → ‖y‖ ≲ 1 →
      let d : Hy Hb.Phase := p.viewD s g t u v q w x y
      d.1.1 - w ≺ 1 ∧
      ‖(2 : ℝ) • d.1.2 - (x + R *ᵥ y)‖ ≺ 1 ∧
      (Ev (d.1 = 0) → ‖p.duration t • d.2 + c • x‖ ≺ 1)

structure Style (p : Hy Player) (s : Hy Tune) (M : ℝ) (g : Hy Met) : Prop
    extends Drum.Style p.toDrum s M where
  mid {t : Hy Tick} {u : Hy ℝ} {q : Hy Hb.Ends} :
    Ev (s.Step t) → Ev (p.Mid s t u) → Ev (‖q‖ ≤ s.box) →
    ∃ v, MidView p s g t u q v

end Player

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
