module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FocusPencil

/-!
# Wave-pencil diagonal operators (V K2–4)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open ER

variable {R : Type*}

/-- The polynomial driven residual (acceleration normalization, denominator cleared). -/
def driven [CommRing R] [Algebra ℚ R] (j : Inp R) (b : Ten R) : Ten R :=
  j.num - j.den • b

namespace Pencil

variable (P : Pencil R)

/-- Zero amplitude base for recursion. -/
structure Quiet [Zero R] : Prop where
  A : P.A = 0
  A1 : P.A1 = 0
  A2 : P.A2 = 0
  dot : P.dot = 0
  dot1 : P.dot1 = 0
  ddot : P.ddot = 0

def amp [Zero R] : Inp R := Inp.mk P.A P.A1 P.A2 0

variable [CommRing R]

/-- Diagonal of eikonal residual at null base, on increment Q. -/
def eikDiag (u : Ten R) (Q : Pencil R) : R :=
  Raw.det P.G * (2 * Raw.bil u P.q Q.q - Raw.quad Q.G (Raw.mv u P.q))

/-- Formal phase Hessian trace. -/
def trQ (u : Ten R) : R :=
  ∑ s, ∑ t, unpack u s t * P.q1 s t

variable [Algebra ℚ R]

/-- Quiet base on-shell (not necessarily eikonal). -/
structure Standing (u : Ten R) (r : R) : Prop extends Quiet P where
  inv : Raw.IsInv P.G u
  norm : unpack u 0 0 * r = 1
  eq : P.slow.F u r = P.drive

/-- Transport operator. The amplitude contribution at diagonal
is this applied to the circle derivative of the amplitude increment,
plus regular terms with a factor `p` (so absent at outer base). -/
def transport (u : Ten R) (h : Ten R) (dh : Four (Ten R)) : Ten R :=
  (2 : R) • (∑ s, Raw.mv u P.q s • dh s) + P.trQ u • h +
    Raw.eFirst P.G u P.G1 P.slow.a (fun s => P.q s • h)

/-- Diagonal of deleted wave residual, at standing base. -/
def waveDiag (u : Ten R) (r : R) (Q : Pencil R) : Ten R :=
  (Raw.det P.G * P.slow.den) •
      (P.slow.linF u r (Q.slow + P.p • Q.amp) - Q.drive)
    + (Raw.det P.G ^ 3) • P.transport u Q.dot Q.dot1

end Pencil

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
