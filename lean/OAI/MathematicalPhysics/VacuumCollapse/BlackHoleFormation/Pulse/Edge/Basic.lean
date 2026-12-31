module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Outgoing fronts

We track the Cauchy horizon in pulse rectangles as an outgoing graph `x(t,n)`.
Here `t` labels ingoing null slices, `x` is radial and `n` is a point on the unit
sphere. We use characteristics of

    ∂ₜ x = H(t,n,x,p),      p = angular differential of x ;

the characteristics themselves will be the null generators.
This file defines the Lagrangian data (`Front`), their propagation
(`Ham.advance`) and the stable condition `Ham.Cross` that the propagation
exists without caustics on a time segment. Domains can be handled externally:
`Ham.Clear` if the characteristics stay within some region.

Everything on the sphere is implemented via ordinary ambient ℝ³ calculus.

Conventions: `p` is a covector in ambient space (using dot product), understood
modulo multiples of `n`. `Front` maps labels `y` on the sphere to `(n,x,p)`.
Front data are always extended radially for differentiation and convergence
tests; the value at the origin is immaterial.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Classical in
/-- Total version of `dir`, always a unit vector. -/
def hat (y : V 3) : V 3 :=
  if y = 0 then Pi.single 0 1 else dir y

@[simp] theorem rad_hat (y : V 3) : rad (hat y) = 1 := by
  unfold hat
  split
  · simp [rad]
  · exact rad_dir ‹_›

theorem nz {y : V 3} (h : rad y = 1) : y ≠ 0 :=
  fun e => zero_ne_one ((rad_eq_zero.mpr e).symm.trans h)

theorem hat_eq {y : V 3} (h : rad y = 1) : hat y = y := by rw [hat, ite_eq_right (nz h), dir_eq h]

@[simp] theorem hat_hat (y : V 3) : hat (hat y) = hat y := hat_eq (rad_hat _)

theorem rad_smul_hat (y : V 3) : rad y • hat y = y := by
  unfold hat
  split
  · subst y; simp
  · exact rad_smul_dir _

abbrev Phase := V 3 × ℝ × V 3

/-- Lagrangian data on an ingoing slice. -/
structure Front where
  run : V 3 → Phase
  radial : ∀ y, run (hat y) = run y

namespace Front

instance : CoeFun Front (fun _ => V 3 → Phase) := ⟨Front.run⟩

variable (f : Front)
attribute [simp] radial

@[ext] theorem ext {f g : Front} (h : ∀ y, rad y = 1 → f y = g y) : f = g := by
  have : f.run = g.run := funext fun y =>
    (f.radial y).symm.trans ((h _ (rad_hat y)).trans (g.radial y))
  cases f; cases g; cases this; rfl

def of (fn : V 3 → Phase) : Front := ⟨fn ∘ hat, fun y => congrArg fn (hat_hat y)⟩

@[simp] theorem of_run (fn : V 3 → Phase) (y : V 3) : of fn y = fn (hat y) := rfl

def map (fn : Phase → Phase) : Front := ⟨fn ∘ f, fun y => congrArg fn (f.radial y)⟩

@[simp] theorem map_run (fn : Phase → Phase) (y : V 3) : f.map fn y = fn (f y) := rfl

/-- Round front with identity labeling. -/
def round (r : ℝ) : Front := of fun y => (y, r, 0)

@[simp] theorem round_run (r : ℝ) (y : V 3) : round r y = (hat y, r, 0) := rfl

/-- Front with identity labeling and slope from given graph. -/
def graph (r : V 3 → ℝ) : Front :=
  of fun y => (y, r y, fun i => fderiv ℝ (r ∘ hat) y (Pi.single i 1))

/-- Initial front when the depth w=1/r is prescribed. -/
def seed (w : V 3 → ℝ) : Front := graph (fun n => (w n)⁻¹)

/-- Affine change of radial coordinate to `a+b*x`. -/
def affine (a b : ℝ) : Front :=
  f.map fun s => (s.1, a + b * s.2.1, b • s.2.2)

/-- Homogeneous label-to-angle map; preserves radius. -/
def angle (y : V 3) : V 3 := rad y • hat (f y).1

/-- Inverse label at an angle. -/
def label (n : V 3) : V 3 := Function.invFun f.angle (hat n)

/-- Graph height function. -/
def height (n : V 3) : ℝ := (f (f.label n)).2.1

/-- Graph depth for AP slabs (coordinate w=1/r). -/
def depth (n : V 3) : ℝ := (f.height n)⁻¹

/-- Angular coordinate on the sphere. -/
def OnSphere : Prop := ∀ y, rad (f y).1 = 1

/-- Regularity of the front, including that each angle is covered exactly once,
with invertible differential. -/
structure Regular : Prop where
  sphere : f.OnSphere
  smooth : ∀ y, rad y = 1 → ContDiffAt ℝ 2 f.run y
  bij : Function.Bijective f.angle
  invert : ∀ y, rad y = 1 → (fderiv ℝ f.angle y).IsInvertible

/-- `p` gives the spatial differential of the graphing function,
pullback version. In use with regularity. -/
def Isotropic : Prop :=
  ∀ y, rad y = 1 → ∀ v,
    (fderiv ℝ f.run y v).2.1 = (f y).2.2 ⬝ᵥ (fderiv ℝ f.run y v).1

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Parametric smooth convergence of fronts at a parameter, pointwise test version. -/
def Tends (k : ℕ∞ω) (l : Filter ι) (F : ι → P → Front) (F₀ : P → Front) (p : P) : Prop :=
  ∀ y, rad y = 1 →
    TendsCAt k l (fun i z => F i z.1 z.2) (fun z => F₀ z.1 z.2) (p,y)

def Smooth (k : ℕ∞ω) (F : P → Front) (p : P) : Prop :=
  ∀ y, rad y = 1 → ContDiffAt ℝ k (fun z => F z.1 z.2) (p,y)

end Front

/-- Speed function, with invariance under changes of radial component of p. -/
structure Ham where
  val : ℝ × Phase → ℝ
  invariant : ∀ t n x p (c : ℝ), val (t,n,x,p+c • n) = val (t,n,x,p)

namespace Ham
variable (H : Ham)
instance : CoeFun Ham (fun _ => ℝ × Phase → ℝ) := ⟨Ham.val⟩

instance : Zero Ham := ⟨⟨fun _ => 0, by intros; rfl⟩⟩

def dx (z : ℝ × Phase) : ℝ := fderiv ℝ H.val z (0,0,1,0)

def dn (z : ℝ × Phase) : V 3 := fun i => fderiv ℝ H.val z (0,Pi.single i 1,0,0)

def dp (z : ℝ × Phase) : V 3 := fun i => fderiv ℝ H.val z (0,0,0,Pi.single i 1)

/-- Characteristic velocity `(n', x', p')`. -/
def velocity (z : ℝ × Phase) : Phase :=
  (- H.dp z, H z - z.2.2.2 ⬝ᵥ H.dp z, H.dn z + H.dx z • z.2.2.2)

/-- Characteristic flow (on the C³ locus). -/
def evol : Evolution Phase :=
  ode {z | ContDiffAt ℝ 3 H.val z} H.velocity

/-- Propagate a front from time `s` to time `t`. -/
def advance (s : ℝ) (f : Front) (t : ℝ) : Front :=
  f.map fun x => H.evol.flow s x t

@[simp] theorem advance_self (s : ℝ) (f : Front) : H.advance s f s = f :=
  Front.ext fun _ _ => H.evol.flow_self _ _

/-- Successful propagation of a regular front. -/
structure Cross (s : ℝ) (f : Front) (t : ℝ) : Prop where
  lives : ∀ y, H.evol.Lives s (f y) t
  regular : ∀ u ∈ uIcc s t, (H.advance s f u).Regular

/-- Propagation stays in a given set. -/
def Clear (s : ℝ) (f : Front) (t : ℝ) (D : Set (ℝ × Phase)) : Prop :=
  ∀ u ∈ uIcc s t, ∀ y, (u, H.advance s f u y) ∈ D

/-- Region for edge trajectories in AP slabs with top `W`. -/
def Afloat (W : ℝ → ℝ) : Set (ℝ × Phase) :=
  {z | z.2.2.1 ∈ Ioo 1.8 2.2 ∧ z.2.2.1⁻¹ < W z.1}

/-- Successful propagation as a graph staying in range for the AP slab. -/
structure Ride (s : ℝ) (f : Front) (t : ℝ) (W : ℝ → ℝ) : Prop extends H.Cross s f t where
  clear : H.Clear s f t (Afloat W)

end Ham

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
