module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Reg
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.ValSpec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

/-- The standard time interval on each panel. -/
def interval : Set ℝ := Set.Icc (-1) 1

/-- One scalar channel on a panel. "Stable" means evolved forwards; unstable
channels are evolved backwards. The scalar equation is `y' = rate * y + f`.
We have radii for the whole panel, each end, and the forcing term. -/
structure Lane where
  stable : Bool
  rate : ℝ
  radius : ℝ
  left : ℝ
  right : ℝ
  force : ℝ

namespace Lane

variable (l : Lane)

def inRadius := if l.stable then l.left else l.right

def outRadius := if l.stable then l.right else l.left

def a := if l.stable then l.rate else -l.rate

/-- Integrated exponential over two units. -/
def phi (b : ℝ) := if b = 0 then 2 else (Real.exp (2 * b) - 1) / b

/-- Norm envelope test for propagation along the lane. -/
structure Valid : Prop where
  left_pos : 0 < l.left
  right_pos : 0 < l.right
  force_nonneg : 0 ≤ l.force
  left_le : l.left ≤ l.radius
  right_le : l.right ≤ l.radius
  envelope : Real.exp (2 * l.a) * l.inRadius + phi l.a * l.force ≤ l.outRadius

open intervalIntegral

def J (a t : ℝ) := ∫ r in 0..t, Real.exp (a * r)

theorem exp_deriv (a t : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (a * r)) (a * Real.exp (a * t)) t :=
  ((hasDerivAt_id' t).const_mul a).exp.congr_deriv (by rw [mul_one, mul_comm])

theorem exp_cont (a : ℝ) : Continuous (fun r ↦ Real.exp (a * r)) :=
  (continuous_const.mul continuous_id').rexp

theorem J_slope (a t) : a * J a t = Real.exp (a * t) - 1 := by
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun r _ ↦ exp_deriv a r)
    ((continuous_const.mul (exp_cont a)).intervalIntegrable _ _)
  rwa [integral_const_mul, mul_zero, Real.exp_zero] at h

theorem J_two (a) : J a 2 = phi a := by
  unfold phi
  split
  · subst a
    simp only [J, zero_mul, Real.exp_zero, integral_const, sub_zero, smul_eq_mul, mul_one]
  · rw [eq_div_iff (by assumption), mul_comm, J_slope, mul_comm]

end Lane

open Matrix

/-- Componentwise bounds. -/
def Fits {ι : Type*} (r : ι → ℝ) (x : ι → Jet) : Prop := ∀ i, ‖x i‖ ≤ r i

abbrev Mat (α : Type*) := Matrix (Fin 7) (Fin 7) α

/-! ## Sweep variables -/

/-- Domain for the sweep and auxiliary small variables. -/
def sweepBase (ε : ℝ) : Jet.Base (Sweep ℂ) where
  s := {z | ‖z.1.1‖ < 1 ∧ ‖z.1.2‖ < ε ∧ ‖z.2‖ < ε}
  isOpen := (isOpen_lt continuous_fst.fst.norm continuous_const).inter
    ((isOpen_lt continuous_fst.snd.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))
  real z := z.1.1.im = 0 ∧ z.1.2.im = 0 ∧ ∀ i, (z.2 i).im = 0
  dir := some ((0, 1), 0)

def sJet (z : Sweep ℂ) := Jet.ofComplex z.1.1
def hJet (z : Sweep ℂ) := Jet.pair z.1.2 1
def jumpJet (z : Sweep ℂ) (i : Fin 7) := Jet.ofComplex (z.2 i)

/-! ## One panel -/

/-- Reference and moving frame data. We evolve the error in moving coordinates
`y = P *ᵥ e` where the actual state equals `X + e`. -/
structure Panel where
  /-- Time scaling factor: panel duration over 2, for the time variable used with `rhs`. -/
  dt : ℝ
  X : Sweep ℂ → ℝ → State Jet
  dX : Sweep ℂ → ℝ → State Jet
  P : Sweep ℂ → ℝ → Mat Jet
  dP : Sweep ℂ → ℝ → Mat Jet
  lane : Fin 7 → Lane
  errorBound : ℝ

namespace Panel

variable (L : Panel)

def radius (i) := (L.lane i).radius
def left (i) := (L.lane i).left
def right (i) := (L.lane i).right

/-- Forcing term, after removing the scalar rates. -/
def forcing (q : Model Jet) (z : Sweep ℂ) (t : ℝ) (e : State Jet) (i : Fin 7) :=
  (L.dP z t *ᵥ e) i +
  (L.P z t *ᵥ (L.dt • rhs q (L.X z t + e) - L.dX z t)) i -
  (L.lane i).rate • (L.P z t *ᵥ e) i

/-- Pointwise panel test with strict inclusion parameter `η ∈ (0,1)`. -/
structure Test (q : Model Jet) (η : ℝ) (z : Sweep ℂ) (t : ℝ) : Prop where
  unit : IsUnit (L.P z t)
  box : ∀ e, Fits L.radius (L.P z t *ᵥ e) →
    RHSRegular q (L.X z t + e) ∧
    ((L.X z t + e) 0).Pos ∧
    (∀ i, ‖e i‖ ≤ L.errorBound) ∧
    (∀ i, ‖L.forcing q z t e i‖ ≤ η * (L.lane i).force)

/-- Overall panel validity. -/
structure Valid (q : Model Jet) (ε η : ℝ) : Prop where
  pos : 0 < L.dt
  lane : ∀ i, (L.lane i).Valid
  stable : ∀ i, (L.lane i).stable = decide (i ≠ 0)
  test : ∀ z ∈ (sweepBase ε).s, ∀ t ∈ interval, L.Test q η z t
  derivX : ∀ z ∈ (sweepBase ε).s, ∀ t ∈ interval, ∀ i,
    HasDerivWithinAt (fun r ↦ L.X z r i) (L.dX z t i) interval t
  contdX : ∀ z ∈ (sweepBase ε).s, ∀ i, ContinuousOn (fun t ↦ L.dX z t i) interval
  regX : ∀ t ∈ interval, ∀ i, (sweepBase ε).Reg (fun z ↦ L.X z t i)
  regdX : ∀ t ∈ interval, ∀ i, (sweepBase ε).Reg (fun z ↦ L.dX z t i)
  derivP : ∀ z ∈ (sweepBase ε).s, ∀ t ∈ interval, ∀ i j,
    HasDerivWithinAt (fun r ↦ L.P z r i j) (L.dP z t i j) interval t
  contdP : ∀ z ∈ (sweepBase ε).s, ∀ i j, ContinuousOn (fun t ↦ L.dP z t i j) interval
  regP : ∀ t ∈ interval, ∀ i j, (sweepBase ε).Reg (fun z ↦ L.P z t i j)
  regdP : ∀ t ∈ interval, ∀ i j, (sweepBase ε).Reg (fun z ↦ L.dP z t i j)

/-! ### Junction between successive panels

The state has to match. Express the left state in the right moving coordinates.
Update stable coordinates on the right by assignment, and the unstable coordinate
on the left by plugging in the old unstable coordinate `v` on the right.
-/

def cross (R : Panel) (z : Sweep ℂ) (e : State Jet) : State Jet :=
  R.P z (-1) *ᵥ (L.X z 1 - R.X z (-1) + e)

def JointTest (R : Panel) (η : ℝ) (z : Sweep ℂ) : Prop :=
  ∀ e, Fits L.right (L.P z 1 *ᵥ e) →
    (∀ i ≠ 0, ‖L.cross R z e i‖ ≤ η * R.left i) ∧
    (∀ v : Jet, ‖v‖ ≤ R.left 0 →
      ‖(L.P z 1 *ᵥ e) 0 + (v - L.cross R z e 0)‖ ≤ η * L.right 0)

end Panel

/-! ## Seam -/

/-- Density test function given the three `seamData` as jets along the central arc.
Here the `snd` components should give derivatives in the second (h) argument.
We ask for success of the test for all analytic families in an enclosure (using
real parts). See `Collar.Valid.density`. -/
def jetDensity (du dH : ℝ) (f : ℂ → Fin 3 → Jet) (s : ℝ) : ℝ :=
  let ds i := deriv (fun t : ℝ ↦ (f t i).fst.re) s
  ds 2 * (f s 0).snd.re - ds 0 * (f s 2).snd.re + du * dH * (f s 1).fst.re ^ 3

inductive End where
  | outgoing
  | incoming
deriving DecidableEq

def End.initial (z : Sweep ℂ) (x : State Jet) : End → State Jet
  | .outgoing => x + jumpJet z
  | .incoming => reflect x

/-- Seam data. Unknown here is the seam state `x`; we iterate on the correction
from `X` to `x`. -/
structure Collar where
  u : ℝ
  H : ℝ
  du : ℝ
  dH : ℝ
  X : Sweep ℂ → State Jet
  B : Sweep ℂ → Mat Jet
  radius : Fin 7 → ℝ

namespace Collar

variable (C : Collar)

def uJet (z) := Jet.ofReal C.u + Jet.ofReal C.du * sJet z
def HJet (z) := Jet.ofReal C.H + Jet.ofReal C.dH * hJet z

/-- Right and left initial states in the moving coordinates of the respective first
panels `p`. -/
def toPanel (p : End → Panel) (z : Sweep ℂ) (x : State Jet) (w : End) : State Jet :=
  (p w).P z (-1) *ᵥ (w.initial z x - (p w).X z (-1))

def pack {α : Type*} (s : Fin 5 → α) (h : End → α) : State α :=
  ![s 0, s 1, s 2, s 3, s 4, h .outgoing, h .incoming]

/-- The five seam equations and two unstable-coordinate boundary conditions. -/
def residual (p : End → Panel) (q : Model Jet) (z : Sweep ℂ)
    (x : State Jet) (v : End → Jet) : State Jet :=
  pack (seam q (C.uJet z) (C.HJet z) x) (fun w ↦ toPanel p z x w 0 - v w)

/-- Preconditioned correction. -/
def update (p : End → Panel) (q : Model Jet) (z : Sweep ℂ)
    (e : State Jet) (v : End → Jet) : State Jet :=
  e - C.B z *ᵥ C.residual p q z (C.X z + e) v

/-- Pointwise seam test. -/
structure Test (p : End → Panel) (q : Model Jet) (η : ℝ) (z : Sweep ℂ) : Prop where
  unit : IsUnit (C.B z)
  valid : ∀ e, Fits C.radius e →
    let x := C.X z + e
    SeamRegular q (C.uJet z) (C.HJet z) x ∧
    DataRegular q x ∧ RHSRegular q x ∧
    (seamData q x 1).Pos ∧ (rhs q x 1).Pos
  box : ∀ e, Fits C.radius e → ∀ v, (∀ w, ‖v w‖ ≤ (p w).left 0) →
    let e' := C.update p q z e v
    (∀ i, ‖e' i‖ ≤ η * C.radius i) ∧
    (∀ w, ∀ i ≠ 0, ‖toPanel p z (C.X z + e') w i‖ ≤ η * (p w).left i)

/-- Overall seam validity. The last condition certifies the density test
on the central arc assuming successful solution. -/
structure Valid (p : End → Panel) (q : Model Jet) (ε η : ℝ) : Prop where
  du_pos : 0 < C.du
  dH_pos : 0 < C.dH
  radius_pos : ∀ i, 0 < C.radius i
  regX : ∀ i, (sweepBase ε).Reg (fun z ↦ C.X z i)
  regB : ∀ i j, (sweepBase ε).Reg (fun z ↦ C.B z i j)
  test : ∀ z ∈ (sweepBase ε).s, C.Test p q η z
  density : ∀ f : ℂ → Fin 3 → Jet,
    (∀ s, ‖s‖ < 1 → ∀ i, DifferentiableAt ℂ (fun t ↦ f t i) s) →
    (∀ s, ‖s‖ < 1 → ∃ e, Fits C.radius e ∧ f s = seamData q (C.X ((s, 0), 0) + e)) →
    ArcSigns (jetDensity C.du C.dH f)

end Collar

/-! ## Complete problem -/

structure BVP where
  ε : ℝ
  η : ℝ
  p : End → ℕ → Panel
  seam : Collar

namespace BVP

variable (b : BVP)

def first (w) := b.p w 0

/-- Certificate validity for one parameter value. -/
structure Valid (q : Model Jet) : Prop where
  εpos : 0 < b.ε
  strict : b.η ∈ Set.Ioo 0 1
  panel : ∀ w n, (b.p w n).Valid q b.ε b.η
  joint : ∀ w n, ∀ z ∈ (sweepBase b.ε).s,
    (b.p w n).JointTest (b.p w (n+1)) b.η z
  finite : ∀ w, (Set.range (b.p w)).Finite
  tail : ∀ w, ∀ᶠ n in Filter.atTop, ∀ z ∈ (sweepBase b.ε).s, ∀ t ∈ interval,
    (b.p w n).X z t = equilibrium q
  seam : b.seam.Valid b.first q b.ε b.η

end BVP

def Model.lift (q : Model ℝ) : Model Jet := fun i ↦ Jet.ofReal (q i)

/-! ## Supporting lemmas -/

theorem equilibrium_lift (q : Model ℝ) (i) :
    equilibrium q.lift i = Jet.ofReal (equilibrium q i) := by
  fin_cases i
  · exact (map_one _).symm
  · exact (map_zero _).symm
  · exact (map_one _).symm
  · exact (map_zero _).symm
  · change 1 + Jet.ofReal q.s = Jet.ofReal (1 + q.s)
    rw [map_add, map_one]
  · exact (map_zero _).symm
  · change 1 - (Jet.ofReal q.d + Jet.ofReal q.d) = Jet.ofReal (1 - (q.d + q.d))
    rw [map_sub, map_one, map_add]

private theorem rhs_ofReal {q : Model ℝ} {x : State Jet} {w : State ℝ}
    (hr : RHSRegular q.lift x) (hx : ∀ i, x i = Jet.ofReal (w i))
    (i) : rhs q.lift x i = Jet.ofReal (rhs q w i) :=
  (hr i).ofReal (w := Sum.elim q w) (Sum.rec (fun _ ↦ rfl) hx)

theorem rhs_equilibrium_lift {q : Model ℝ} (he : rhs q (equilibrium q) = 0)
    (hr : RHSRegular q.lift (equilibrium q.lift)) : rhs q.lift (equilibrium q.lift) = 0 := by
  funext i
  rw [rhs_ofReal hr (equilibrium_lift q), he, Pi.zero_apply, map_zero, Pi.zero_apply]

variable {ε : ℝ}

private theorem coord_reg (L : Sweep ℂ →L[ℂ] ℂ)
    (hl : ∀ z, (sweepBase ε).real z → (L z).im = 0)
    (hd : (L ((0, 1), 0)).im = 0) :
    (sweepBase ε).Reg (fun z ↦ Jet.pair (L z) (L ((0, 1), 0))) := by
  let d : Sweep ℂ := ((0, 1), 0)
  intro z _
  refine ⟨Jet.diff_pair L.differentiableAt (differentiableAt_const _),
    fun hz ↦ ⟨hl z hz, hd⟩, ?_⟩
  rintro _ ⟨⟩
  exact L.hasFDerivAt.comp_hasDerivAt 0
    ((((hasDerivAt_id' (0 : ℂ)).smul_const d).congr_deriv (one_smul _ d)).const_add z)

open ContinuousLinearMap (fst snd proj)

theorem sJet_reg : (sweepBase ε).Reg sJet :=
  coord_reg ((fst ℂ ℂ ℂ).comp (fst ℂ _ _)) (fun _ h ↦ h.1) rfl

theorem hJet_reg : (sweepBase ε).Reg hJet :=
  coord_reg ((snd ℂ ℂ ℂ).comp (fst ℂ _ _)) (fun _ h ↦ h.2.1) rfl

theorem jumpJet_reg (i) : (sweepBase ε).Reg (fun z ↦ jumpJet z i) :=
  coord_reg ((proj i).comp (snd ℂ _ _)) (fun _ h ↦ h.2.2 i) rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
