module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Basic

/-!
# Reading stress from curvature variables

In a fixed PEC problem with exact solution near a wall point, use raw
fields as conformal geometry. Boundary stress and the spin trace determine
one another by **fixed smooth linear maps**, with coefficients depending on:

* curvature knob c (nonzero);
* shadow;
* Jacobian of a wall parametrization respecting the marking.

Applies both in screen components and in cylinder components. Moreover
the composite spin → stress → spin acts as identity already under the
algebraic assumptions of parity and vanishing auxiliary spin component.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Record
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Parameters for stress reading. -/
abbrev Port := ℝ × Shadow × Mat 4 3

def Problem.port (P : Problem) (f : cyl → V 4) (q : cyl) : Port :=
  (P.c, P.shadow (f q), jac cyl (flat 4) f q)

def Problem.screenPort (P : Problem) (f : cyl → V 4) (S : Screen) (x : V 3) : Port :=
  (P.c, P.shadow (f (S.e x)), jacmat (f ∘ S.e) x)

/-- The reader and its partial inverse. -/
structure Reader where
  send : Port → Spin →L[ℝ] Mat 3 3
  recv : Port → (Mat 3 3 →L[ℝ] Spin)

namespace Reader

structure Correct (r : Reader) (p : Port) (s : Spin) (τ : Mat 3 3) : Prop where
  send_eq : r.send p s = τ
  recv_eq : r.recv p τ = s
  cd_send : ContDiffAt ℝ ∞ r.send p
  cd_recv : ContDiffAt ℝ ∞ r.recv p
  recv_send : ∀ z : Spin, z 0 = 0 →
    oddSpin p.2.1.normal z = 0 → r.recv p (r.send p z) = z

/-- Circumstances of a reading. Raw solution on the physical side near
the edge in question. Agreement with compact wall fields is required on
the physical side. -/
structure Setting (P : Problem) (d : Drum) (w : V 4 → State)
    (W : Wall (flat 4)) (k : ℕ∞ω) (U : Set (V 4))
    (D : Set cyl) (f : cyl → V 4) : Prop where
  wall : W.Local k U
  high : 16 ≤ k
  param : W.IsParam k U D f
  maps : Set.MapsTo f D d.wall
  knob : P.c ≠ 0
  cd : ∀ x ∈ U, ContDiffAt ℝ 3 (P.raw w) x
  sol : ∀ q ∈ D, P.Sol d w (f q)
  full : ∀ x ∈ U, P.Full w 1 x
  metric : ∀ x ∈ U, W.h.mat x = P.metric w x
  omega : ∀ x ∈ U, W.Ω x = (P.raw w x).I.Ω

structure Valid (r : Reader) : Prop where
  continuous_send : Continuous r.send
  port {P d w W k U D f} (h : Setting P d w W k U D f) {q} (hq : q ∈ D) :
    r.Correct (P.port f q) (w (f q)).spin (W.stressIn f q)
  screenPort {P d w W k U D f} (h : Setting P d w W k U D f)
    {S : Screen} (hS : S.Valid) {x} (hx : x ∈ S.D) (hq : S.e x ∈ D) :
    r.Correct (P.screenPort f S x) (w (f (S.e x))).spin (S.read (W.stressIn f) x)

end Reader

instance : Nonempty Reader := ⟨⟨0, 0⟩⟩

def reader : Reader := Classical.epsilon Reader.Valid

class ReaderAPI : Prop where
  reader_valid : reader.Valid

export ReaderAPI (reader_valid)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
