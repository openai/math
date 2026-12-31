module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinNumerator

/-!
# Packed Einstein-reduction state on a differential algebra

Each input of the polynomial formulas in `ER.Inp` here arises from
differentiating zeroth order fields; we also supply canonical choices
of inverse metric and normalizer.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

inductive IdSheet
  | g (i : IdS)
  | a (i : IdA)
  | lam
  | f (i : IdS)
  deriving DecidableEq, Fintype

/-- Packed input to the local reduced operator, in a differential ring.
As in `Frozen`, plus the metric `g` itself. -/
abbrev Sheet (R : Type) := IdSheet → R

def IdSheet.weight : IdSheet → ℕ
  | .g _ => 0
  | .a _ => 1
  | _ => 2

namespace Sheet

variable {R : Type}

def mk (g : Ten R) (a : Aux R) (lam : R) (f : Ten R) : Sheet R
  | .g i => g i
  | .a i => a i
  | .lam => lam
  | .f i => f i

def g (s : Sheet R) : Ten R := fun i => s (.g i)
def a (s : Sheet R) : Aux R := fun i => s (.a i)
def lam (s : Sheet R) : R := s .lam
def f (s : Sheet R) : Ten R := fun i => s (.f i)
def z (s : Sheet R) : Four R := Raw.z s.a

/-- Metric-only perturbation. -/
def wave [Zero R] (h : Ten R) : Sheet R := mk h 0 0 0

variable [CommRing R]

def inp (s : Sheet R) (D : Diff (Fin 4) R) : Inp R :=
  Inp.mk s.g (fun i k => D i (s.g k)) (fun i j k => D i (D j (s.g k)))
    (Data.mk s.a (fun i k => D i (s.a k)) s.lam s.f)

variable [Algebra ℚ R]

def u (s : Sheet R) : Ten R :=
  Ring.inverse (Raw.det s.g) • Raw.adj s.g

def r (s : Sheet R) : R := Ring.inverse (unpack s.u 0 0)

/-- Denominators are units. -/
structure Good (s : Sheet R) : Prop where
  det : IsUnit (Raw.det s.g)
  u00 : IsUnit (unpack s.u 0 0)

variable (s : Sheet R) (D : Diff (Fin 4) R)

/-- Reduced acceleration residual. -/
def F : Ten R := (s.inp D).F s.u s.r
/-- Gauge constraint. -/
def C : Four R := (s.inp D).C s.u
/-- Physical Einstein tensor (assuming goodness and scale compatibility). -/
def ein : Ten R := (s.inp D).ein s.u
/-- Stress residual. -/
def stress : Ten R := (s.inp D).stress s.u

def linF (t : Sheet R) : Ten R := (s.inp D).linF s.u s.r (t.inp D)
def linC (t : Sheet R) : Four R := (s.inp D).linC s.u (t.inp D)
def linEin (t : Sheet R) : Ten R := (s.inp D).linEin s.u (t.inp D)

def J (v : Four R) : Ten R := (s.inp D).J D v
def div (t : Ten R) : Four R := (s.inp D).divergence D s.u t
def B (c : Four R) : Ten R := (s.inp D).B D s.u c
def cAux (c : Four R) : Four R := (s.inp D).cAux D s.u s.r c
def xAux (v : Four R) : Four R := (s.inp D).xAux D s.u s.r v
def unacc (t : Ten R) : Ten R := Raw.FToStress s.g s.u t
def acc (t : Ten R) : Ten R := Raw.stressToF s.g s.u s.r t

end Sheet

/-- Lie derivative of a packed two tensor. -/
def lieTen {R : Type} [CommRing R] [Algebra ℚ R] (D : Diff (Fin 4) R)
    (v : Four R) (t : Ten R) : Ten R := Raw.J t (d4 D t) 0 v (d4 D v)

/-- Package a pair of arrays as value and variation (same as `withVar`). -/
def pairVar {R ι : Type} (x y : ι → R) : ι → DualNumber R :=
  fun i => ⟨x i, y i⟩

/-- Field-level sheet at a point. -/
def Frozen.sheet (fr : Frozen) (g : TenF) (x : X 4) : Sheet ℝ :=
  Sheet.mk (g x) (fr.a x) (fr.lam x) (fr.f x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
