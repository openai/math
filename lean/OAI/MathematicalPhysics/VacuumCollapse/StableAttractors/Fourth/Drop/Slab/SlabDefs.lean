module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin

/-!
# Physical waves in a deep box

Specifications for the smooth-leg WKB lemmas of EDrop.
We use this both before/after shutter windows and directly in deep sectors.

Coordinates (Z,t,Y₁,Y₂). Z is the evolution variable (longitudinal);
dZ may be null. The other three are called "spatial" here. Small
principal coefficients tt and tY etc. All in the power calculus `Cur`.

Theorems (`Slab`) over small-width boxes of fixed Z-height:
* extend phase data from a section to a good phase (gradient near
  (0,1,0,0), small eikonal defect). Via the exact eikonal equation.
* solve with source and trace on a good phase (including the case of
  merely approximate eikonal). Error rapidly decaying through all jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ### Operator in box coordinates -/

abbrev Tensor2 := Fin 4 → Fin 4 → ℝ

/-- Raw coefficients of a scalar-principal order-two system. -/
abbrev Raw (ι : Type) := Tensor2 × ((Fin 4 → ι → ι → ℝ) × (ι → ι → ℝ))

variable {ι : Type}

namespace Raw
abbrev a (P : Raw ι) := P.1
abbrev b (P : Raw ι) := P.2.1
abbrev c (P : Raw ι) := P.2.2

/-- Physical operator. -/
def act [Fintype ι] (P : Raw ι) (u : X 4 → ι → ℂ) (y : X 4) : ι → ℂ :=
  (∑ μ, ∑ ν, P.a μ ν • pds [μ, ν] u y) +
  (fun i => ∑ μ, ∑ k, P.b μ i k • pd μ u y k) +
  (fun i => ∑ k, P.c i k • u y k)

end Raw

def defect (a : X 4 → Tensor2) (φ : X 4 → ℝ) (y : X 4) : ℝ :=
  ∑ μ, ∑ ν, a y μ ν * pd μ φ y * pd ν φ y

/-- Double system: (diagonal operator, off-diagonal operator), second
component couples the two copies. Both operators have order ≤2, scalar
second-order part. Both use LHS signs here (in contrast to `Twin`). -/
abbrev Pair (ι : Type) := X 4 → Raw ι × Raw ι
abbrev Field (ι : Type) := Twin.Field ι ℂ

namespace Pair

abbrev a (P : Pair ι) (y : X 4) := (P y).1.a

def act [Fintype ι] (P : Pair ι) (u : Field ι) : Field ι :=
  Twin.join
    (fun y => (P y).1.act (Twin.row false u) y)
    (fun y => (P y).1.act (Twin.row true u) y + (P y).2.act (Twin.row false u) y)

end Pair

def osc (M : ℝ) (φ : X 4 → ℝ) (u : Field ι) : Field ι :=
  fun y => Complex.exp (Complex.I * ↑(M * φ y)) • u y

/-! ### Domains and scales -/

/-- Asymptotic setup for the slab estimates.
r positive tiny auxiliary parameter, with subpower inverse.
β small transverse angular aperture.
R soft frequency rate, S the possibly larger longitudinal coefficient rate.
M signed wave frequency; larger than soft.
-/
structure Scales where
  K : Scale
  r : ℋ ℝ
  β : ℋ ℝ
  R : ℋ ℝ
  S : ℋ ℝ
  M : ℋ ℝ
  r_mag : K.Mag 0 r
  r_small : ¬ordinary.Dom (1 : ℋ ℝ) r
  sizes : Ev (0 < r ∧ r^500 ≤ β ∧ β ≤ r^200 ∧ 1 < R ∧ R^8 ≤ S ∧ R^100 ≤ |M|)
  R_big : ¬K.g.Dom R 1
  S_mod : K.Modt S
  M_mod : K.Modt M

variable (s : Scales)

namespace Scales

variable [Cur]

def w : ℝ := s.r ^ 100

/-- Outer coordinates; assumptions throughout. -/
def big : Set (X 4) := {y | |y 0| < 0.43 ∧ ‖X.tail y‖ < 4*s.w}

/-- Working phase region. -/
def med : Set (X 4) := {y | |y 0| < 0.42 ∧ ‖X.tail y‖ < 2*s.w}

/-- Working wave region. -/
def box : Set (X 4) := {y | |y 0| < 0.40 ∧ ‖X.tail y‖ < s.w}

/-- High cap. -/
def cap (n : ℕ) : Fin 4 → ℝ := X.cons s.S (fun _ => s.R^n)

end Scales

/-! ### Principal part -/

/-- Bounds for spatial derivatives through two.
Written via Sym on slice. -/
def Spatial (f : ℋ (X 4 → ℝ)) (y : ℋ (X 4)) (b : ℋ ℝ) : Prop :=
  ordinary.Sym 2 (fun x => f (X.cons (y 0) x)) (X.tail y) (fun _ => 1) b

/-- Principal part of the **diagonal** system. The directional gains in
`tt`, `ty` combine with polarization of the phase to keep propagation in
the Z direction to leading order. The ZZ gain (`fast`) compensates
for the high cost of Z derivatives. -/
structure Principal (a : ℋ (X 4 → Tensor2)) (y : ℋ (X 4)) : Prop where
  symm : Ev (∀ i j, a y i j = a y j i)
  sm : Ev (CAt ⊤ a y)
  mixed : ordinary.Dom (1 : ℋ ℝ) (a y 0 1)
  spa (i j) : Spatial (fun x => a x i j) y 1
  tt : Spatial (fun x => a x 1 1) y (s.β ^ 2)
  ty (i : Fin 2) : Spatial (fun x => a x 1 i.succ.succ) y s.β
  /-- No low control on a Z derivative required in a null chart. -/
  stress : ordinary.Dom (a y 0 0 * ‖pd 0 a y‖) 1
  high : s.K.g.Sym ⊤ a y (s.cap 1) 1
  fast : s.K.g.Sym ⊤ (fun x => a x 0 0) y (s.cap 1) (s.R / s.S)

/-! ### Phase -/

def grad (φ : X 4 → ℝ) (y : X 4) : X 4 := fun μ => pd μ φ y

/-- Phase seed at a finite section;
spatial gradient low estimates on the box-width scale. -/
structure Low (φ : ℋ (X 4 → ℝ)) (y : ℋ (X 4)) : Prop where
  sm : Ev (CAt ⊤ φ y)
  tau_near : ¬ordinary.Dom (1 : ℋ ℝ) (pd 1 φ y - 1)
  eta (i : Fin 2) : ordinary.Dom (pd i.succ.succ φ y) s.β
  tt : ordinary.Dom (pds [1, 1] φ y) s.w⁻¹
  spat (i : Fin 2) (j : Fin 3) :
    ordinary.Dom (pds [i.succ.succ, j.succ] φ y) (s.β / s.w)

structure Seed (φ : ℋ (X 4 → ℝ)) (y : ℋ (X 4)) : Prop extends Low s φ y where
  high : s.K.g.Sym ⊤ (grad φ) y (s.cap 1) 1

/-- Good phase, used by the wave lemma. -/
structure Phase (a : ℋ (X 4 → Tensor2)) (φ : ℋ (X 4 → ℝ)) (y : ℋ (X 4)) :
    Prop extends Low s φ y where
  z : ordinary.Dom (pd 0 φ y) (s.β ^ 2)
  mixt (i : Fin 3) : ordinary.Dom (pds [0, i.succ] φ y) 1
  zz : ordinary.Dom (a y 0 0 * pds [0, 0] φ y) 1
  high : s.K.g.Sym ⊤ (grad φ) y (s.cap 4) 1
  approx : s.K.g.Sym ⊤ (defect a φ) y (s.cap 8) (1 / (s.M * s.R))

/-! ### Wave -/

variable [Fintype ι]

structure Coeffs (P : ℋ (Pair ι)) (y : ℋ (X 4)) : Prop
    extends Principal s P.a y where
  all_sm : Ev (CAt ⊤ P y)
  bound : ordinary.Dom (P y).1 1
  all_high : s.K.g.Sym ⊤ P y (s.cap 1) 1

def size (w : ℋ ℝ) : ℋ ℝ := w * (s.M ^ 10 * s.S ^ 10)

/-- Symbol and transverse support. -/
structure Local (w width : ℋ ℝ) (f : ℋ (Field ι)) (y : ℋ (X 4)) : Prop where
  sm : Ev (CAt ⊤ f y)
  supp : Ev (width < ‖X.tail y‖ → f y = 0)
  high : s.K.g.Sym ⊤ f y (s.cap 8) w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab
