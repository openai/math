module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverIter

/-!
# Ball of trial states for the inner lemma

Radii slightly sharper than the output fields class. `Close` measures
differences of two states; `Trial` compares to the explicit center (the
positive TT harmonic). A trial also respects periodicity and mean conditions
globally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false

@[expose] public noncomputable section

open ER

structure Clean (q : State) : Prop where
  per : Cyc.Per q.h
  mean : Cyc.mean q.h = 0
  c_per : Cyc.Per q.c
  c_mean : Cyc.mean q.c = 0

variable {P ι : Type} (T : Test ι)

def carrier (e l : ℝ) : ℋ (X 4 → ℝ) :=
  fun x => T.s.dt (x 3) * T.s.ℓ ^ e * T.taper (x 0) * T.R ^ l

def edge (e l : ℝ) : ℋ (X 4 → ℝ) :=
  fun x => T.s.dt (x 3) ^ e * T.s.ℓ * (T.taper (x 0)) ^ 2 * T.R ^ l

def yRadius (i : Fin 3) : ℋ (X 4 → ℝ) :=
  fun x => edge T 1.8 (10^15) x * T.R ^ i.val * T.s.V T.R x ^ (2-i.val)

abbrev center (g : ℋ (P → Tube)) (b : ℋ (P → Incoming)) : ℋ (P → State) :=
  fun v => initial T.s (g v) (b v)

abbrev nextState (g : ℋ (P → Tube)) (b : ℋ (P → Incoming)) (q : ℋ (P → State)) :
    ℋ (P → State) :=
  fun v => step T.s (g v) (b v) (q v)

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

/-- Difference bound with common radius factor `z`. -/
structure Close (param : ℋ P) (q r : ℋ (P → State)) (z : ℋ ℝ) : Prop where
  h : T.H param (fun v w => (q v).h w - (r v).h w)
    (fun x => z * carrier T 1.5 (10^10) x)
  tt : T.H param (fun v w => tt ((q v).h w) - tt ((r v).h w))
    (fun x => z * carrier T 2.5 (10^22) x)
  defect : T.H param (fun v w => defect ((q v).h w) - defect ((r v).h w))
    (fun x => z * carrier T 2.5 (10^11) x)
  nn : T.H param (fun v w => (q v).h w s(3, 3) - (r v).h w s(3, 3))
    (fun x => z * carrier T 3.5 (10^12) x)
  p (i) : T.Edg param (fun v x => (q v).p x i - (r v).p x i)
    (fun x => z * edge T 1.6 (10^16) x / (T.s.W T.R x) ^ band i)
  η : T.Slow param (fun v x => (q v).η x - (r v).η x)
    (fun x => z * edge T 1.6 (10^16) x)
  c : T.H param (fun v w => (q v).c w - (r v).c w)
    (fun x => z * carrier T 1.5 (10^11) x)
  y (i) : T.Edg param (fun v x => cut i ((q v).y x) - cut i ((r v).y x))
    (fun x => z * yRadius T i x)

variable (p : ℋ P) (g : ℋ (P → Tube)) (b : ℋ (P → Incoming))

/-- Admissibility package. -/
structure Kit : Prop where
  valid : T.Valid
  geometry : T.Geometry p g
  incoming : T.IncomingOK p b

structure Trial (q : ℋ (P → State)) : Prop where
  clean : Ev (∀ v, Clean (q v))
  close : Close T p q (center T g b) 1

/-- Fixed point to negligible errors measured in the ball norm. -/
structure FP (q : ℋ (P → State)) : Prop extends Trial T p g b q where
  fixed (n : ℕ) : Close T p q (nextState T g b q) (T.K.val ^ (-(n : ℤ)))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
