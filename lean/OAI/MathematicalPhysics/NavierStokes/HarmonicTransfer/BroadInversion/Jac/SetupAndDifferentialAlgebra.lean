module

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Jac.obiMomentLaw
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Edge
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion.Jac

open Analysis.AsymptoticField Set Bridge TrigonometricField
open scoped FastPack

variable [Scale]

abbrev da : PhysQ →L[𝓒] PhysQ := pd ((((0, 1), 0), 0), 0)
abbrev dq : PhysQ →L[𝓒] PhysQ := pd (0, 1)

/-- Data at the reference only. -/
structure Milieu where
  b : Base
  refOk : b.OK
  slow : b.Slow

/-- Inputs to the calculation. -/
structure Scene extends Milieu where
  i : Bank
  a : ℤ
  d : ℚ
  c : Change
  ξ : Motion.Arrow
  k : Chart
  M : ℝ
  changeOk : c.OK b
  shiftOk : Shift b c ξ
  chartOk : ChartOK i b.l k
  drive : Forcing i a d c M

namespace Milieu
variable (p : Milieu)

abbrev u : PhysQ := p.b.l.u
abbrev v : PhysQ := p.b.l.v
abbrev w : PhysQ := p.b.l.w
abbrev D : PhysQ → PhysQ := p.b.l.D
abbrev z := p.b.z
abbrev B := dz p.z
abbrev C := p.b.C
abbrev h := p.b.h
abbrev r := p.b.r

end Milieu

abbrev Scene.R (p : Scene) := p.c.area

/-! ### Support -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {x : X}

lemma open_head : IsOpen (head : Set X) :=
  (isOpen_early.preimage Frame.t.continuous).union stable_front.column

lemma mem_head (h : Frame.t x ≤ Time.start ∨ Frame.z x ≤ Bs) : x ∈ head :=
  h.imp early_start.mono front_of_le

lemma cover (x : X) : x ∈ head ∨ Bs / 4 < Frame.z x :=
  (le_or_gt (Frame.z x) Bs).imp (fun h => mem_head (.inr h))
    (div_le_self (cpowN_pos _).le (by norm_num)).trans_lt

end

lemma Quiet.pd {f} (hf : Quiet f) (v) : Quiet (pd v f) :=
  ZeroOn.pd hf open_head v

lemma Quiet.pull {f} (hf : Quiet f) : Gone (pull f) :=
  fun _ xd h => (fst_apply _ xd).trans (hf _ xd.1 h)

lemma zero_D {s} {f : PhysQ} (hf : ZeroOn s f) (hs : IsOpen s) (l : Motion) :
    ZeroOn s (l.D f) :=
  (((hf.pd hs _).add ((hf.pd hs _).mul_left _)).add
    ((hf.pd hs _).mul_left _)).add ((hf.pd hs _).mul_left _)

lemma Gone.D {f} (hf : Gone f) (l : Motion) : Gone (l.D f) :=
  zero_D hf open_head l

lemma Gone.wake {f} (hf : Gone f) : Bridge.Wake f :=
  ⟨f.reg, fun _ xd h => hf _ xd (mem_head h)⟩

/-- Zero in the wake. -/
abbrev Peripheral (f : PhysQ) := ZeroOn {x | Bs / 4 < Frame.z x} f

namespace Peripheral
variable {f g : PhysQ}

lemma open_wake : IsOpen {x : PhysPt | Bs / 4 < Frame.z x} :=
  isOpen_lt continuous_const Frame.z.continuous

lemma pd (hf : Peripheral f) (v) : Peripheral (pd v f) :=
  ZeroOn.pd hf open_wake v

lemma kills (hf : Peripheral f) (hg : Gone g) : g * f = 0 := by
  apply TrigonometricField.ext
  intro x xd
  change g x * f x = 0
  rcases cover x with h | h
  · rw [hg x xd h, zero_mul]
  · rw [hf x xd h, mul_zero]

end Peripheral

/-! ### Algebra -/

lemma dq_pull (f : PhysY) : dq (pull f) = 0 := pd_fst_eq_zero _ rfl

lemma dt_pull (f : PhysY) : dt (pull f) = pull (dt f) := pd_fst ..
lemma dz_pull (f : PhysY) : dz (pull f) = pull (dz f) := pd_fst ..
lemma da_pull (f : PhysY) : da (pull f) = pull (PhysY.da f) := pd_fst ..

namespace Milieu
variable (p : Milieu)

lemma D_def (f) : p.D f = dt f + p.u * dz f + p.v * da f + p.w * dq f := rfl

lemma D_add (f g) : p.D (f + g) = p.D f + p.D g :=
  Motion.D_add ..

lemma D_sub (f g) : p.D (f - g) = p.D f - p.D g :=
  Motion.D_sub ..

lemma D_mul (f g) : p.D (f * g) = p.D f * g + f * p.D g :=
  Motion.D_mul ..

lemma D_twice (f) : p.D (2 * f) = 2 * p.D f := by rw [two_mul, D_add, two_mul]

lemma C_pull : p.C = pull (2 * p.b.Y) := rfl
lemma C_sub_pull : p.C - 1 = pull (2 * p.b.Y - 1) := rfl

lemma B_pull : p.B = pull (dz p.b.Z) := dz_pull _

lemma dq_C : dq p.C = 0 := by rw [C_pull, dq_pull]
lemma dq_z : dq p.z = 0 := dq_pull _
lemma dq_B : dq p.B = 0 := by rw [B_pull, dq_pull]

/-- Effective metric denominator. -/
def G : PhysQ := p.C + p.B ^ 2

def ic : PhysQ := Ring.inverse p.C
def ig : PhysQ := Ring.inverse p.G

lemma G_small : ‖p.G - 1‖ < 1 := by
  rw [G, add_sub_right_comm, sq]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt p.refOk.C_small ?_)
  exact (norm_mul_le ..).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) p.refOk.slope.le).trans_lt p.refOk.slope)

lemma inv_aux {x : PhysQ} (h : ‖x - 1‖ < 1) : Ring.inverse x * x = 1 :=
  Ring.inverse_mul_cancel x (near_unit h)

lemma ic_mul : p.ic * p.C = 1 := inv_aux p.refOk.C_small

lemma ig_mul : p.ig * p.G = 1 := inv_aux p.G_small

lemma solve_c {x y} (h : p.C * x = y) : x = p.ic * y := by
  rw [← h, ← mul_assoc, ic_mul, one_mul]

lemma solve_g {x y} (h : p.G * x = y) : x = p.ig * y := by
  rw [← h, ← mul_assoc, ig_mul, one_mul]

end Milieu

/-! ### Angular independence on the reference -/

open Filter Topology

lemma isOpen_macroWake : IsOpen macroWake :=
  ySlab.isOpen.inter (isOpen_lt continuous_const continuous_fst.snd)

abbrev drop : PhysPt →L[𝓡] BandPt :=
  deckY.base.comp (.fst ..)

lemma pd_macro {f : PhysQ} {g : BandPt → 𝓒} (hg : RegularOn g macroWake)
    (hf : ∀ x ∈ physQ.dom, Bs / 4 < Frame.z x → f x = g (drop x))
    (v) {x} (xd : x ∈ physQ.dom) (xz : Bs / 4 < Frame.z x) :
    pd v f x = dirDerivWithin univ (drop v) g (drop x) := by
  have he : f =ᶠ[𝓝 x] fun y => g (drop y) := by
    filter_upwards [physQ.isOpen.eventually_mem xd, Peripheral.open_wake.eventually_mem xz]
      with y yd yz
    exact hf _ yd yz
  have hx : drop x ∈ macroWake := ⟨deckY.dom xd.1, xz⟩
  refine (pd_germ xd he _).trans ?_
  exact (hg.regAt (isOpen_macroWake.mem_nhds hx)).cdr.cds_comp_clm drop [v]

lemma Slow.axis {f r} (hf : Slow f r) : Peripheral (da (pull f)) := by
  obtain ⟨g, hf, -⟩ := hf
  intro x xd xz
  unfold da
  refine (pd_macro (hf.reg.mono (fun _ hx => hx.1)) ?_ _ xd xz).trans (dirDerivWithin_zero_dir _ _)
  exact fun _ yd yz => (fst_apply _ yd).trans (hf.eq _ yd.1 yz)

lemma pd_one_Q (v) : pd v (1 : PhysQ) = 0 := pd_const ..

namespace Milieu
variable (p : Milieu)

lemma axis_z : Peripheral (da p.z) := p.slow.Z.axis

lemma axis_C : Peripheral (da p.C) := by
  have := p.slow.area.axis
  rwa [← p.C_sub_pull, map_sub, da, pd_one_Q, sub_zero] at this

lemma axis_B : Peripheral (da p.B) := by
  rw [B, da, dz, pd_comm]
  exact p.axis_z.pd _

lemma off_pa : Peripheral (pull p.b.pa) :=
  fun _ xd xz => (fst_apply _ xd).trans (p.slow.pa _ xd.1 xz)

/-! ### Material derivative expanded -/

def hess (f : PhysQ) :=
  dt (dt f) + 2 * p.u * dt (dz f) + p.u ^ 2 * dz (dz f)

def ang (f : PhysQ) :=
  2 * p.v * p.D (da f) + p.D p.v * da f - p.v ^ 2 * da (da f)

lemma D_one {f} (hf : dq f = 0) :
    p.D f = dt f + p.u * dz f + p.v * da f := by
  simp only [D_def, hf, mul_zero, add_zero]

lemma D_two {f} (hf : dq f = 0) :
    p.D (p.D f) = p.hess f + p.D p.u * dz f + p.ang f := by
  have hp (v) : dq (pd v f) = 0 := by rw [dq, pd_comm, ← dq, hf, map_zero]
  have ht : dq (dt f) = 0 := hp _
  have hz : dq (dz f) = 0 := hp _
  have ha : dq (da f) = 0 := hp _
  have htz : dz (dt f) = dt (dz f) := pd_comm ..
  have hta : da (dt f) = dt (da f) := pd_comm ..
  have hza : da (dz f) = dz (da f) := pd_comm ..
  simp only [p.D_one hf, D_add, D_mul, hess, ang,
    p.D_one ht, p.D_one hz, p.D_one ha, htz, hta, hza]
  ring

lemma per_ang {f} (hf : Peripheral (da f)) : Peripheral (p.ang f) :=
  (((zero_D hf Peripheral.open_wake _).mul_left _).add (hf.mul_left _)).sub
    ((hf.pd _).mul_left _)

lemma Du_eq : p.D p.u = -pull p.b.pz - p.r * p.B := by
  linear_combination p.refOk.axial

lemma Dv_eq :
    p.D p.v = p.ic * (-p.D p.C * p.v - (pull p.b.pa + p.r * da p.z)) := by
  apply p.solve_c
  linear_combination p.refOk.angular - p.D_mul p.C p.v

lemma r_sum_eq :
    p.r + p.v ^ 2 = p.ig *
      (p.hess p.z + (-pull p.b.pz + p.v ^ 2 * p.B) * p.B - p.C * p.h ^ 2 + p.ang p.z) := by
  have h := p.D_two p.dq_z
  rw [Du_eq] at h
  apply p.solve_g
  unfold G
  linear_combination p.refOk.curvature + h

end Milieu

/-! ### Variation algebra -/

open Motion in
lemma D_along (l : Motion) (v : Arrow) (f) :
    l.D (along v f) = along v (l.D f) + along (l.bracket v) f := by
  simp only [bracket, along_sum, D_sum, D_mul, D_pde, sub_mul, mul_sub, mul_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [sub_eq_add_neg]
  exact add_left_comm _ _ _

namespace Scene
open Milieu

variable (p : Scene)

abbrev η := p.ξ 0
abbrev τ := p.ξ 1
abbrev grad := Motion.along p.ξ

lemma gone_η : Gone p.η := p.shiftOk.gone 0
lemma gone_τ : Gone p.τ := p.shiftOk.gone 1

lemma grad_def (f) : p.grad f = p.η * dz f + p.τ * da f + p.ξ 2 * dq f := rfl

lemma grad_add (f g) : p.grad (f + g) = p.grad f + p.grad g := by
  simp only [grad, Motion.along_sum, map_add, mul_add, Finset.sum_add_distrib]

lemma grad_zero : p.grad 0 = 0 := by simpa using p.grad_add 0 0

lemma grad_mul (f g) : p.grad (f * g) = p.grad f * g + f * p.grad g :=
  Motion.along_mul ..

lemma grad_residual {x y z w} (h : x + y + z * w = 0) :
    p.grad x + p.grad y + (p.grad z * w + z * p.grad w) = 0 := by
  simpa only [grad_add, grad_mul, grad_zero] using congrArg p.grad h

lemma Dz : p.D p.η = p.c.l.u + p.grad p.u :=
  sub_eq_iff_eq_add.mp (congrFun p.shiftOk.bracket 0)
lemma Da : p.D p.τ = p.c.l.v + p.grad p.v :=
  sub_eq_iff_eq_add.mp (congrFun p.shiftOk.bracket 1)

/-- The material derivatives along perturbed paths are conjugate at
first order. -/
lemma comm (f) : p.D (p.grad f) = p.grad (p.D f) + Motion.along p.c.l.vel f := by
  rw [← p.shiftOk.bracket]
  exact D_along ..

lemma grad_axis {f} (ha : Peripheral (da f)) (hq : dq f = 0) :
    p.grad f = p.η * dz f := by
  simp only [grad_def, ha.kills p.gone_τ, hq, mul_zero, add_zero]

lemma grad_off {f} (hf : Peripheral f) : p.grad f = 0 := by
  simp only [grad_def, dz, da, dq, (hf.pd _).kills p.gone_η,
    (hf.pd _).kills p.gone_τ, (hf.pd _).kills (p.shiftOk.gone 2), add_zero]

lemma grad_gone (f) : Gone (p.grad f) :=
  ((p.gone_η.mul_right _).add (p.gone_τ.mul_right _)).add ((p.shiftOk.gone 2).mul_right _)

/-! ### Path variations of the equations

"`dot`" means variation at fixed path (Eulerian variation plus
gradient against ξ). It commutes with material derivative.
-/

def dotz := p.R + p.grad p.z
def dotC := 2 * p.R + p.grad p.C
def dotr := p.c.r + p.grad p.r

lemma D_dot (f g) :
    p.D (g + p.grad f) = Motion.along p.c.l.vel f + p.D g + p.grad (p.D f) := by
  rw [D_add, comm]; ring

lemma dotz_eq : p.dotz = p.R + p.η * p.B := by
  rw [dotz, p.grad_axis p.axis_z p.dq_z]

lemma dotC_eq : p.dotC = 2 * p.R + p.η * dz p.C := by
  rw [dotC, p.grad_axis p.axis_C p.dq_C]

def tref := p.h ^ 2 - (p.r + p.v ^ 2)

lemma radial :
    p.C * p.dotr =
      p.D (p.D p.dotz) - 2 * p.h * p.D p.dotz +
      p.tref * p.dotC - 2 * p.C * p.v * p.D p.τ := by
  have h₁ := congrArg p.grad p.refOk.radial
  simp only [grad_mul] at h₁
  have h₂ := congrArg p.grad p.refOk.curvature
  simp only [sq, grad_mul, grad_add] at h₂
  simp only [dotz, D_dot]
  unfold dotC dotr tref
  linear_combination h₂ + p.changeOk.curvature - 2 * p.h * (h₁ + p.changeOk.radial)
    + 2 * p.C * p.v * p.Da

lemma gone_R : Gone p.R := p.changeOk.quietY.pull

lemma gone_dotr : Gone p.dotr := by
  have hz : Gone p.dotz := p.gone_R.add (p.grad_gone _)
  have hc : Gone p.dotC := (p.gone_R.mul_left _).add (p.grad_gone _)
  rw [p.solve_c p.radial]
  exact (((((hz.D _).D _).sub ((hz.D _).mul_left _)).add (hc.mul_left _)).sub
    ((p.gone_τ.D _).mul_left _)).mul_left _

def F := -pull p.c.pz - p.r * dz p.R
def spring := dz (pull p.b.pz) + p.r * dz p.B

lemma axial :
    p.D (p.D p.η) = p.F - p.spring * p.η - p.B * p.dotr := by
  simp only [Dz, D_dot, F, spring, dotr]
  linear_combination p.grad_residual p.refOk.axial + p.changeOk.axial
    - p.grad_axis p.slow.pz.axis (dq_pull _)
    - p.r * p.grad_axis p.axis_B p.dq_B

lemma angular :
    p.D (p.dotC * p.v + p.C * p.D p.τ) =
      -pull p.c.pa - p.r * da p.R := by
  have h' := p.axis_z.kills p.gone_dotr
  unfold dotr at h'
  have hae : p.dotC * p.v + p.C * p.D p.τ =
      2 * p.R * p.v + p.C * p.c.l.v + p.grad (p.C * p.v) := by
    simp only [dotC, Da, grad_mul]
    ring
  simp only [hae, D_dot]
  linear_combination p.grad_residual p.refOk.angular + p.changeOk.angular
    - p.grad_off p.off_pa - h' - p.r * p.grad_off p.axis_z

/-! ### Jacobi variables

We subtract an angular shear. This trades costs of large direct
coefficients against an angular derivative of radius; see the cost of J.
-/

/-- The shear as field without q. -/
def shearY := TrigonometricField.const (((p.a : 𝓒) ^ 2)⁻¹) * PhysY.da p.c.Y

def S := pull p.shearY

lemma quiet_shear : Quiet p.shearY := (p.changeOk.quietY.pd _).mul_left _

lemma gone_S : Gone p.S := p.quiet_shear.pull

/-- Second component of the displacement after shear. -/
def turn := p.τ - p.S

lemma gone_turn : Gone p.turn := p.gone_τ.sub p.gone_S

def I :=
  p.D (p.D p.R) - 2 * p.h * p.D p.R + 2 * p.tref * p.R -
  2 * p.C * p.v * p.D p.S + p.B * p.F

def J :=
  -pull p.c.pa - p.r * da p.R - p.D (p.C * p.D p.S) - 2 * p.D (p.v * p.R)

def turnCoupling := p.v * dz p.C

/-- Dynamic coefficients of radial response. -/
def forceZ :=
  p.ig * (p.D (p.D p.B) - 2 * p.h * p.D p.B + p.tref * dz p.C - p.B * p.spring)
def speedZ := p.ig * 2 * (p.D p.B - p.h * p.B)
def speedTurn := -(p.ig * 2 * p.C * p.v)

lemma dotr_eq :
    p.dotr = p.forceZ * p.η + p.speedZ * p.D p.η +
      p.speedTurn * p.D p.turn + p.ig * p.I := by
  have h := p.radial
  simp only [dotz_eq, dotC_eq, D_add, D_mul] at h
  rw [axial] at h
  have hi := p.ig_mul
  unfold G at hi
  unfold forceZ speedZ speedTurn I turn
  rw [D_sub]
  linear_combination p.ig * h - p.dotr * hi

/-- Two displacement components: false is axial, true is angular after shear. -/
def pos : Bool → PhysQ
  | false => p.η
  | true => p.turn

def vel (i : Bool) := p.D (p.pos i)

def posCoef : Bool → Bool → PhysQ
  | false, false => -p.spring - p.B * p.forceZ
  | true, false => -(p.ic * p.D p.turnCoupling)
  | _, true => 0

def velCoef : Bool → Bool → PhysQ
  | false, false => -(p.B * p.speedZ)
  | false, true => -(p.B * p.speedTurn)
  | true, false => -(p.ic * p.turnCoupling)
  | true, true => -(p.ic * p.D p.C)

def force : Bool → PhysQ
  | false => p.F - p.B * p.ig * p.I
  | true => p.ic * p.J

lemma jacobi_eq (i) :
    p.D (p.vel i) =
      (p.posCoef i false * p.pos false + p.posCoef i true * p.pos true) +
        (p.velCoef i false * p.vel false + p.velCoef i true * p.vel true) + p.force i := by
  cases i <;> simp only [vel, pos, posCoef, velCoef, force]
  · simp only [axial, dotr_eq]
    ring
  · have h := p.angular
    have hh : p.dotC * p.v + p.C * p.D p.τ =
        2 * (p.v * p.R) + p.turnCoupling * p.η + p.C * p.D p.S + p.C * p.D p.turn := by
      simp only [dotC_eq, turnCoupling, turn, D_sub]; ring
    simp only [hh, D_add, D_twice, D_mul _ p.turnCoupling _, D_mul _ p.C (p.D p.turn)] at h
    unfold J
    linear_combination p.ic * h - p.ic_mul * p.D (p.D p.turn)

end Scene
end HarmonicTransfer.BroadInversion.Jac

end

end OAI.MathematicalPhysics.NavierStokes
