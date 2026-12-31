module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonColors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.BootPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced

/-!
# Optics of the clean ribbons

Gate normals, characteristic faces and write kinematics for chamber
computation with the periodic field of a ticket (Hb6, Cc, Ck–Cn).
`ColorsGloss` is a contract:

* `ColorsGloss.gloss` for all tiny requests, all echoes.
* `ColorsGloss.twist` compares background values at marks.

`Colors.scale` is for the periodic (decoded) metric. In Cc, when using
`Reduced.body` instead of `Reduced.decode`, multiply scale by
`exp (-size u)`. See `body_scale` below.

Write coordinates fit the optical red labels; in particular V is itself
optical and Y constant along this null direction. The orientation of T is
important in synthesizing data from an impulse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Hb (Socket Arm)
open Code Stab Ultra Param EAlg
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

namespace Gloss
open EAlg.Reduced

set_option genSizeOf false
set_option genInjectivity false

/-- Characteristic covector in periodic variables. -/
structure Luster (u : Hy (Ten ℝ)) (k : Hy (V 4)) : Prop where
  good : Ev (Good u)
  char : Ev (bil (psym u) k k = 0)
  time : Ev (bil (psym u) (Pi.single 0 1) k < 0)
  speed : bil (psym u) (Pi.single 0 1) k ≐[level YY] 1
  norm : ‖k‖ ≐[level YY] 1
  spatial : ‖sp k‖ ≐[level YY] 1

structure LusterRed (u : Hy (Ten ℝ)) (r : Hy RedFuse) (x : Hy (V 4)) : Prop extends
    Luster u (grad r.V x) where
  Y : Ev (∀ j, bil (psym u) (grad (fun y => r.Y y j) x) (grad r.V x) = 0)
  T : Ev (bil (psym u) (grad r.T x) (grad r.V x) < 0)
  rate : bil (psym u) (grad r.T x) (grad r.V x) ≐[level YY] 1

variable [Bench] [Scope]

abbrev field (s : Station) := (Scope.u s).uncurry

variable [Built] [Colors] [Stock] [Cal.BootPlan]
open Colors (mark face red frame)

/-- Use on clean ribbons at a station close to generic. -/
structure Coat (s : Hy Station) : Prop where
  socket {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    OnPatch YY (face s x i).center (fun y => Luster (field s y) (grad (face s x i).phase y))
  writes {g : Hy Gate} (hg : Ev (g ∈ circuit.writes)) (i : Hy ℤ) :
    OnPatch YY (mark s g i) (fun y => LusterRed (field s y) (red s g i) y)
  near_face {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    ‖field s (face s x i).center - field generic (face generic x 0).center‖ ≺[level YY] 1
  near_mark {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) (i : Hy ℤ) :
    ‖field s (mark s g i) - field generic (mark generic g 0)‖ ≺[level YY] 1
  at_mark : Ev (∀ g ∈ circuit.gates, ∀ i, Good (field s (mark s g i)))
  tetrad : Ev (∀ g ∈ circuit.gates, ∀ i,
    Hb.Tetrad (decode (field s (mark s g i))) (frame s g) (Colors.scale s g))
  phase : Ev (∀ a ∈ circuit.arms, ∀ i,
    (frame s a.gate)ᵀ *ᵥ (face s (.arm a) i).normal = Cal.BootPlan.plan.design.normal a)
  red_phase : Ev (∀ g ∈ circuit.writes, ∀ i,
    (frame s g)ᵀ *ᵥ ((red s g i).a • grad (red s g i).V (mark s g i)) = Hb.red)
  det {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) : (frame s g).det ≐[level YY] 1
  frame_norm {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) : ‖frame s g‖ ≐[level YY] 1
  scale {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) : Colors.scale s g ≐[level YY] 1

structure Vary [Scale] (s s' : Hy Station) : Prop where
  face {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    ‖field s (face s x i).center - field s' (face s' x i).center‖ ≲[sub] hh ^ (0.8 : ℝ)
  mark {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) (i : Hy ℤ) :
    ‖field s (mark s g i) - field s' (mark s' g i)‖ ≲[sub] hh ^ (0.8 : ℝ)

end Gloss

class ColorsGloss [Built] [Cal.Device] [Cal.Program] [Cal.BootPlan]
    [Bench] [Scope] [Stock] [Colors] : Prop where
  gloss_generic : Gloss.Coat generic
  gloss {q : Hy Req} (hq : IsTiny q) : Gloss.Coat (factory q)
  twist [Scale] {t u : Hy Trial} (ht : Trial.Live t) (hu : Trial.Live u)
    (e : Ev (t.Twist u (hh ^ (0.98 : ℝ)))) : Gloss.Vary (factory t.req) (factory u.req)

namespace Gloss

open EAlg.Reduced

lemma body_scale {u : Ten ℝ} {F : Mat 4 4} {b : ℝ} (h : Hb.Tetrad (decode u) F b) :
    Hb.Tetrad (mat (body u)) F (Real.exp (-size u) * b) where
  scale := mul_pos (Real.exp_pos _) h.scale
  pull := by
    rw [mul_pow, mul_smul, ← h.pull, pull, pull, decode, Matrix.mul_smul,
      Matrix.smul_mul, two_mul, Real.exp_add, Real.exp_neg, inv_pow, pow_two,
      inv_smul_smul₀ (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))]
  time := h.time
  orient := h.orient

lemma Luster.isSymm {u : Hy (Ten ℝ)} {k : Hy (V 4)} (h : Luster u k) :
    Ev (psym u).IsSymm :=
  h.good.mono fun hu => hu.goodA.1.isSymm

/-- Convert the characteristic equation (and orientation) together. -/
lemma optical_iff {f : V 4 → Ten ℝ} {x : V 4} (h : Good (f x)) (p : V 4 → ℝ) :
    Bichar.Optical (fun y => decode (f y)) p x ↔
      bil (psym (f x)) (grad p x) (grad p x) = 0 ∧
      bil (psym (f x)) (Pi.single 0 1) (grad p x) < 0 := by
  have pos := inv_pos.mpr (neg_pos.mpr ((sliced_decode _).mpr h).inv_neg)
  rw [psym_decode, bil, bil, Matrix.smul_mulVec, dotProduct_smul,
    single_dotProduct, one_mul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_eq_zero, or_iff_right pos.ne']
  refine and_congr Iff.rfl ?_
  rw [← mul_lt_mul_iff_right₀ pos, mul_zero]

end Gloss

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
