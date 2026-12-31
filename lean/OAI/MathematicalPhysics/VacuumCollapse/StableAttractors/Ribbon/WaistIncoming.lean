module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinDiffraction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistSetup

/-!
# Shooting in from the waist

The leading TT profile launched directly from the waist is used to define
the incoming radiation. Replay from these incoming data will recover it,
modulo negligible errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

namespace Ann
variable {N : ℕ} (a : Ann N) (s : Span) (g : Tube)

/-- Waist data for the paraxial evolution. -/
def short (y : X 3) : ℂ := a.waist s (y 0) (X.tail y)

def direct : X 4 → ℂ := (g.ttLead s).chief s 0 (a.short s)

def early (y : X 3) : ℂ :=
  a.direct s g (Fin.snoc y s.lo) / (s.dt s.lo : ℂ)

/-- Generate incoming data by backwards propagation of the circular profile. -/
def incoming (lift : Four ℂ) : Incoming where
  a y i := lift i * a.early s g y
  b := a.early s g
  minus := 0

end Ann

namespace Test
variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  (T : Test ι)

def LiftOK (p : ℋ P) (lift : ℋ (P → Four ℂ)) : Prop :=
  T.K.g.Sym ⊤ lift p (T.w 0) (T.R ^ (10^5:ℝ)) Mask.simple

/-- Fixed-label diffraction estimate for a chief profile in an actual tube. -/
def Dispersed (g : ℋ Tube) (f : ℋ (X 4 → ℂ)) : Prop :=
  ∀ {u t : ℋ ℝ}, T.In (axisPt (u, t)) →
    Diffraction T.K T.s.B ((Quad.mkOf (g.A T.s)).jacobi u 0 t)
      (T.s.dt t * T.s.lam / Real.sqrt T.s.ℓ / Real.sqrt T.s.r)
      (fun y => f (ixt u (T.s.ℓ • y) t))
      (fun y => T.In (ixt u (T.s.ℓ • y) t))

end Test
end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
