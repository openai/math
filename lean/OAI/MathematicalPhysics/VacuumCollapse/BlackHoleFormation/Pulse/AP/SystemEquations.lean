module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemState

/-! # AP equations for vacuum -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate
open Complex (I)

-- Algebraic exterior products and horizontal derivatives

def wed (f g : Row) (i j : Fin 4) : ℂ :=
  f i * g j - f j * g i

-- Tangent vectors along v and w, not covectors!

def dv : Pt := ((1, 0), 0)
def dw : Pt := ((0, 1), 0)

/-- Four horizontal derivatives (∂v, e eth, e ethBar, ∂w). -/
def D (e : ℝ) (f : Pt → ℂ) (p : Pt) : Row :=
  let d := fderiv ℝ f p
  let a := d (0, horiz p.u)
  let b := I * d (0, I • horiz p.u)
  quad (d dv) (e * ((a - b) / (Real.sqrt 2 : ℂ)))
    (e * ((a + b) / (Real.sqrt 2 : ℂ))) (d dw)

def curl (e : ℝ) (f : Pt → Row) (p : Pt) (i j : Fin 4) : ℂ :=
  D e (fun q => f q j) p i - D e (fun q => f q i) p j

/-- Weyl bivector row χ. d(conn)+conn∧conn=the bivector-weighted
curvatures is the essential vacuum equation; see `Fa` - `Fq`. -/
def State.chi (s : State) (w l : ℝ) (j : ℕ) (r t : Fin 4) : ℂ :=
  let y := y l
  let z := s.z w
  let x := s.x w
  s.ψ j * wed y z r t +
  s.ψ (j + 1) * (wed y x r t - wed z (rc z) r t) +
  s.ψ (j + 2) * wed (rc z) x r t

-- Terms with no derivatives

namespace State
variable (s : State) (e w l : ℝ)

def fa (i j : Fin 4) : ℂ :=
  (e : ℂ) ^ 2 / 2 * wed (basis 1) (basis 2) i j +
  wed s.b s.c i j +
  w * s.chi w l 1 i j

def fb (i j : Fin 4) : ℂ :=
  2 * wed s.a s.b i j + (w : ℂ) ^ 2 * s.chi w l 2 i j

def fc (i j : Fin 4) : ℂ :=
  -2 * wed s.a s.c i j - s.chi w l 0 i j

def fy (i j : Fin 4) : ℂ :=
  wed (s.a + rc s.a) (y l) i j +
  wed s.b (rc s.t) i j + wed (rc s.b) s.t i j

def ft (i j : Fin 4) : ℂ :=
  wed (s.a - rc s.a) s.t i j +
  wed s.b s.q i j + wed (rc s.c) (y l) i j +
  w * s.chi w l 2 i j

def fq (i j : Fin 4) : ℂ :=
  -wed (s.a + rc s.a) s.q i j +
  wed s.c s.t i j + wed (rc s.c) (rc s.t) i j -
  s.chi w l 1 i j - conj (s.chi w l 1 (flip i) (flip j))

def nabLow (j : ℕ) : Row := fun i =>
  -(4 - 2 * (j : ℂ)) * s.a i * s.ψ j -
  (1 + (j : ℂ)) * s.k w i * s.ψ j -
  (4 - (j : ℂ)) * w * s.c i * s.ψ (j + 1) -
  (j : ℂ) * s.t i * s.ψ (j - 1)

end State

variable (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt)

def Fa (i j : Fin 4) : ℂ :=
  curl e (fun r => (s r).a) p i j + (s p).fa e p.w (l p) i j

def Fb (i j : Fin 4) : ℂ :=
  curl e (fun r => (s r).b) p i j + (s p).fb p.w (l p) i j

def Fc (i j : Fin 4) : ℂ :=
  curl e (fun r => (s r).c) p i j + (s p).fc p.w (l p) i j

def Fy (i j : Fin 4) : ℂ :=
  curl e (fun r => y (l r)) p i j + (s p).fy (l p) i j

def Ft (i j : Fin 4) : ℂ :=
  curl e (fun r => (s r).t) p i j + (s p).ft p.w (l p) i j

def Fq (i j : Fin 4) : ℂ :=
  curl e (fun r => (s r).q) p i j + (s p).fq p.w (l p) i j

/-- Weighted Bianchi derivative. -/
def nab (j : ℕ) : Row :=
  D e (fun r => (s r).ψ j) p + (s p).nabLow p.w j

/-- Bianchi residual with derivatives along depth and Z. -/
def A (j : ℕ) : ℂ :=
  nab e s p j 3 - pair (nab e s p (j + 1)) ((s p).Z p.w)

/-- Other Bianchi residual (Y and conjugate Z). -/
def B (j : ℕ) : ℂ :=
  pair (nab e s p (j + 1)) ((s p).Y p.w (l p)) -
  pair (nab e s p j) (rc ((s p).Z p.w))

abbrev Cur := Fin 4 → Fin 4 → Fin 6 → ℂ

/-- All curvature residuals. Last index in order a,b,c,t,q,y. -/
def F : Cur := fun i j k =>
  if k.val == 0 then Fa e l s p i j
  else if k.val == 1 then Fb e l s p i j
  else if k.val == 2 then Fc e l s p i j
  else if k.val == 3 then Ft e l s p i j
  else if k.val == 4 then Fq e l s p i j
  else Fy e l s p i j

/-- Full equations at a point. Meant to be used together with
regularity and spin equivariance of s and l. -/
structure FullAt : Prop where
  good : (s p).Good p.w (l p)
  curv : ∀ i j, F e l s p i j = 0
  a : ∀ j, j < 4 → A e s p j = 0
  b : ∀ j, j < 4 → B e l s p j = 0

/-! ## Spin rotations -/

/-- Basis-direction weight (frame indices). -/
def wt : Fin 4 → ℤ := quad 0 (-1) 1 0

def turn (k : ℤ) (d : ℂ) (u : Row) : Row := fun i => rot d ^ (k + wt i) * u i

def Conn.turn (d : ℂ) (u : Conn) : Conn :=
  .mk (AP.turn 0 d u.a) (AP.turn 1 d u.b) (AP.turn (-1) d u.c)
    (AP.turn 1 d u.t) (AP.turn 0 d u.q)

def State.turn (d : ℂ) (u : State) : State :=
  State.ofConn (Conn.turn d u.conn) (fun j => rot d ^ ((j.val : ℤ) - 2) * u.psi j)

def Pt.turn (d : ℂ) (r : Pt) : Pt := (r.1, d • r.u)

def EquivAt : Prop := ∀ d, d ≠ 0 → s (p.turn d) = (s p).turn d

def InvAt {α : Sort*} (f : Pt → α) (r : Pt) : Prop := ∀ d, d ≠ 0 → f (r.turn d) = f r

def IsEquiv : Prop := ∀ r : Pt, r.u ≠ 0 → EquivAt s r
def IsInv {α : Sort*} (f : Pt → α) : Prop := ∀ r : Pt, r.u ≠ 0 → InvAt f r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
