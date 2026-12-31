module

public import OAI.MathematicalPhysics.NewtonianGravity.Core
public import OAI.MathematicalPhysics.NewtonianGravity.AngularDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Newtonian N-body problem

Conventions of Paper I §1, except that we do not assume unit total mass here.

* `m.vf d`: vector field in laboratory coordinates, on the open set `ordinary` of
  collision-free states. We use ordinary, unregularized dynamics throughout
  (`VF.flow`).
* `m.U`, `m.K`, `m.H`, `m.J`: force potential, kinetic energy, total energy, angular momentum.
* `m.com`: both center variables scaled by the square root of total mass.
* `m.centralPhase`: projection onto centered phase space.
* `similarity`: Newtonian similarity with parameter `a` (time factor `a^3`).

Most definitions make sense even without positivity hypotheses on masses. For the main
results we typically assume `m.Pos`, `2 ≤ Fintype.card ι` and `d = 2 ∨ d = 3`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {ι κ : Type} {d : ℕ}

/-- Coincidence-free configurations. -/
def regularConfig : Set (Config ι d) := {q | Function.Injective q}

/-- Open domain of ordinary dynamics. -/
def ordinary : Set (Phase ι d) := {z | z.1 ∈ regularConfig}

/-- Longest separation. -/
def diameter (q : Config ι d) := Metric.diam (Set.range q)

/-- Shortest separation for two or more bodies. -/
def minSep (q : Config ι d) : ℝ :=
  sInf {r | ∃ i j, i ≠ j ∧ ‖q i - q j‖ = r}

/-- Time reversal. -/
def reversePhase : Phase ι d →L[ℝ] Phase ι d :=
  prodMap 1 (-1)

/-- Orthogonal frame change, or more generally simultaneous linear action. -/
def rotateConfig (R : V d →L[ℝ] V d) : Config ι d →L[ℝ] Config ι d :=
  pi (fun i => R.comp (proj i))

def rotatePhase (R : V d →L[ℝ] V d) : Phase ι d →L[ℝ] Phase ι d :=
  prodMap (rotateConfig R) (rotateConfig R)

/-- Newtonian similarity (time factor `a^3` for `a>0`). -/
def similarity (a : ℝ) : Phase ι d →L[ℝ] Phase ι d :=
  prodMap (a^2 • 1) (a⁻¹ • 1)

def relabelConfig (e : ι ≃ κ) : Config ι d →L[ℝ] Config κ d :=
  pi (fun i => proj (e.symm i))

def relabelPhase (e : ι ≃ κ) : Phase ι d →L[ℝ] Phase κ d :=
  prodMap (relabelConfig e) (relabelConfig e)

/-- Galilean translation of initial data. -/
def galilean (w : V d × V d) (z : Phase ι d) : Phase ι d :=
  ((fun i => z.1 i + w.1), (fun i => z.2 i + w.2))

/-- Acceleration toward a unit mass at relative position `x`. -/
def grav (x : V d) : V d := (‖x‖ ^ 3)⁻¹ • x

namespace Mass

variable (m : Mass ι)

def relabel (e : ι ≃ κ) : Mass κ := fun i => m (e.symm i)

variable [Fintype ι]

/-- Subtract the center of mass. -/
def central : Config ι d →L[ℝ] Config ι d :=
  1 - pi (fun _ => m.cm)

def centralPhase : Phase ι d →L[ℝ] Phase ι d :=
  prodMap m.central m.central

/-- Normalized center variables. -/
def com : Phase ι d →L[ℝ] V d × V d :=
  Real.sqrt m.total • prodMap m.cm m.cm

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mass-weighted bilinear form. -/
@[no_expose] def form (B : V d →L[ℝ] V d →L[ℝ] F) :
    Config ι d →L[ℝ] Config ι d →L[ℝ] F :=
  ∑ i, m i • (((B.comp (proj i)).flip.comp (proj i)).flip)

lemma form_apply (B : V d →L[ℝ] V d →L[ℝ] F) (x y : Config ι d) :
    m.form B x y = ∑ i, m i • B (x i) (y i) := by
  simp [form]
end

/-- Mass inner product. -/
def pairing : Config ι d →L[ℝ] Config ι d →L[ℝ] ℝ :=
  m.form (innerSL ℝ)

lemma pairing_apply (x y : Config ι d) :
    m.pairing x y = ∑ i, m i * ⟪x i, y i⟫ :=
  m.form_apply (innerSL ℝ) x y

/-- Moment of inertia about origin, no 1/2. -/
def inertia (q : Config ι d) : ℝ := m.pairing q q

def radius (q : Config ι d) : ℝ := Real.sqrt (m.inertia q)

def radSpeed (z : Phase ι d) : ℝ := m.pairing z.1 z.2 / m.radius z.1

/-- Force potential. The diagonal terms are zero. -/
def U (q : Config ι d) : ℝ :=
  (∑ i, ∑ j, m i * m j / ‖q i - q j‖) / 2

def accel (q : Config ι d) : Config ι d :=
  fun i => ∑ j, m j • grav (q j - q i)

def K (v : Config ι d) : ℝ := m.inertia v / 2

def H (z : Phase ι d) : ℝ := m.K z.2 - m.U z.1

def J (z : Phase ι d) : Biv d := m.form wedge z.1 z.2

lemma J_apply (z : Phase ι d) :
    m.J z = ∑ i, m i • wedge (z.1 i) (z.2 i) :=
  m.form_apply _ _ _

end Mass

theorem mem_regularConfig {q : Config ι d} :
    q ∈ regularConfig ↔ ∀ ⦃i j⦄, i ≠ j → q i ≠ q j :=
  ⟨fun h _ _ hij eq => hij (h eq), fun h _ _ eq => by_contra fun hij => h hij eq⟩

theorem isOpen_regularConfig [Finite ι] : IsOpen (regularConfig : Set (Config ι d)) := by
  rw [show (regularConfig : Set (Config ι d)) = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {q | q i ≠ q j} by
    ext q
    simp only [Set.mem_iInter, Set.mem_ofPred, mem_regularConfig]]
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply _) (continuous_apply _)

theorem isOpen_ordinary [Finite ι] : IsOpen (ordinary : Set (Phase ι d)) :=
  isOpen_regularConfig.preimage continuous_fst

variable {n : WithTop ℕ∞}

theorem contDiffAt_grav {x : V d} (hx : x ≠ 0) : ContDiffAt ℝ n grav x :=
  (((contDiffAt_id.norm ℝ hx).pow 3).inv
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).smul contDiffAt_id

namespace Mass

variable [Fintype ι]

theorem contDiffAt_accel {q : Config ι d} (m : Mass ι) (hq : q ∈ regularConfig) :
    ContDiffAt ℝ n m.accel q := by
  refine contDiffAt_pi.mpr fun i => ContDiffAt.sum fun j _ =>
    contDiffAt_const.fun_smul ?_
  by_cases h : j = i
  · simp only [h, sub_self]; exact contDiffAt_const
  · exact (contDiffAt_grav (sub_ne_zero.mpr (mem_regularConfig.mp hq h))).comp
      (f := fun x => x j - x i) q ((contDiff_apply _ _ j).contDiffAt.sub (contDiff_apply _ _ i).contDiffAt)

/-- Newtonian vector field on the ordinary domain. -/
def vf (m : Mass ι) (d : ℕ) : VF (Phase ι d) where
  dom := ordinary
  vec z := (z.2, m.accel z.1)
  isOpen := isOpen_ordinary
  contDiff := fun z hz =>
    (contDiff_snd.contDiffAt.prodMk
      ((m.contDiffAt_accel hz).comp z contDiff_fst.contDiffAt)).contDiffWithinAt

end Mass

end OAI.MathematicalPhysics.NewtonianGravity
