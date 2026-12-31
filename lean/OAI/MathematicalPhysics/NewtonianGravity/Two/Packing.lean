module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.PortDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Lift
public import OAI.MathematicalPhysics.NewtonianGravity.Core

/-!
# Reduced coordinates on ports and cuts

Shuffling coordinates between `PC` (all positions, then all momenta) and
`Port` (pairs, ending in the radial/time pair). The pairs of
`Center 3` are in east, north order. Also defines parameter→masses,
epoch primitive gauge and hyperbolic labels.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

namespace Apo

def packing2 : PC 2 ≃L[ℝ] Port 2 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := ((z.1 1, z.2 1), z.1 0, z.2 0)
    invFun x := (![x.2.1, x.1.1], ![x.2.2, x.1.2])
    left_inv _ := Prod.ext (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

def packing3 : PC 3 ≃L[ℝ] Port 3 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := (((z.1 1, z.2 1), z.1 2, z.2 2), z.1 0, z.2 0)
    invFun x := (![x.2.1, x.1.1.1, x.1.2.1], ![x.2.2, x.1.1.2, x.1.2.2])
    left_inv z := by
      refine Prod.ext (funext ?_) (funext ?_) <;> intro i <;> fin_cases i <;> rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

end Apo

/-- Reduced point to port coordinates, first pair becomes last. -/
def pcRead : (d : ℕ) → PC d →L[ℝ] Port d
  | 2 => Apo.packing2.toContinuousLinearMap
  | 3 => Apo.packing3.toContinuousLinearMap
  | _ => 0

/-- Pack pairs into reduced standard coordinates. -/
def pcWrite : (d : ℕ) → (Port d) →L[ℝ] PC d
  | 2 => Apo.packing2.symm.toContinuousLinearMap
  | 3 => Apo.packing3.symm.toContinuousLinearMap
  | _ => 0

variable {d : ℕ}

theorem pcRead_write (hd : d = 2 ∨ d = 3) (x) :
    pcRead d (pcWrite d x) = x := by
  rcases hd with rfl | rfl
  · exact Apo.packing2.apply_symm_apply x
  · exact Apo.packing3.apply_symm_apply x

theorem pcWrite_read (hd : d = 2 ∨ d = 3) (z) :
    pcWrite d (pcRead d z) = z := by
  rcases hd with rfl | rfl
  · exact Apo.packing2.symm_apply_apply z
  · exact Apo.packing3.symm_apply_apply z

def pcEquiv (hd : d = 2 ∨ d = 3) : PC d ≃L[ℝ] Port d :=
  { pcRead d with
    invFun := pcWrite d
    left_inv := pcWrite_read hd
    right_inv := pcRead_write hd
    continuous_toFun := (pcRead d).continuous
    continuous_invFun := (pcWrite d).continuous }

@[simp] theorem pcEquiv_apply (hd : d = 2 ∨ d = 3) (z) :
    pcEquiv hd z = pcRead d z := rfl

@[simp] theorem pcEquiv_symm_apply (hd : d = 2 ∨ d = 3) (x) :
    (pcEquiv hd).symm x = pcWrite d x := rfl

theorem pcRead_injective (hd : d = 2 ∨ d = 3) : Function.Injective (pcRead d) :=
  (pcEquiv hd).injective

theorem pcWrite_injective (hd : d = 2 ∨ d = 3) : Function.Injective (pcWrite d) :=
  (pcEquiv hd).symm.injective

theorem pcRead_two (z) :
    pcRead 2 z = ((z.1 1, z.2 1), z.1 0, z.2 0) := rfl

theorem pcRead_three (z) :
    pcRead 3 z = (((z.1 1, z.2 1), z.1 2, z.2 2), z.1 0, z.2 0) := rfl

theorem pcWrite_two (x) :
    pcWrite 2 x = (![x.2.1, x.1.1], ![x.2.2, x.1.2]) := rfl

theorem pcWrite_three (x) :
    pcWrite 3 x = (![x.2.1, x.1.1.1, x.1.2.1], ![x.2.2, x.1.1.2, x.1.2.2]) := rfl

theorem pcRead_up (z : PC 2) :
    pcRead 3 (pcUp z) = (((pcRead 2 z).1, 0), (pcRead 2 z).2) := rfl

theorem pcRead_refl (z : PC 3) :
    pcRead 3 (pcRefl z) = (((pcRead 3 z).1.1, -(pcRead 3 z).1.2), (pcRead 3 z).2) := rfl

theorem pcUp_write (x : Port 2) :
    pcUp (pcWrite 2 x) = pcWrite 3 ((x.1, 0), x.2) :=
  pcRead_injective (.inr rfl) <| by
    rw [pcRead_up, pcRead_write (.inl rfl), pcRead_write (.inr rfl)]

theorem pcRefl_write (x : Port 3) :
    pcRefl (pcWrite 3 x) = pcWrite 3 ((x.1.1, -x.1.2), x.2) :=
  pcRead_injective (.inr rfl) <| by
    rw [pcRead_refl, pcRead_write (.inr rfl), pcRead_write (.inr rfl)]

open Symp

private theorem canon_R (x y : Pair) :
    canon ℝ x y = x.1 * y.2 - y.1 * x.2 := by
  rw [canon_apply]
  exact congrArg₂ (· - ·) (mul_comm _ _) (mul_comm _ _)

theorem portForm_pcRead (hd : d = 2 ∨ d = 3) (z v : PC d) :
    portForm d (pcRead d z) (pcRead d v) = std d z v := by
  rw [std_apply]
  rcases hd with rfl | rfl
  · rw [portForm, prodForm_apply, centerForm_two, canon_R, canon_R,
      dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
    rw [add_sub_add_comm, add_comm]
    rfl
  · rw [portForm, prodForm_apply, centerForm_three, prodForm_apply, canon_R, canon_R,
      canon_R, dotProduct, Fin.sum_univ_three, dotProduct, Fin.sum_univ_three]
    rw [add_comm, ← add_assoc, add_sub_add_comm, add_sub_add_comm]
    rfl

theorem std_pcWrite (hd : d = 2 ∨ d = 3) (x y : Port d) :
    std d (pcWrite d x) (pcWrite d y) = portForm d x y := by
  rw [← portForm_pcRead hd, pcRead_write hd, pcRead_write hd]

/-- Reduced hyperbolic orbital labels on a binary apocenter cut:
mass-weighted speed; geographic shape (stereographic apocenter direction
and angular cotangent divided by circular momentum). -/
abbrev OrbitLabel (d : ℕ) := ℝ × Center d

abbrev HyperLabel (d : ℕ) := OrbitLabel d × ℝ

def portToLabel (d : ℕ) : Port d ≃L[ℝ] HyperLabel d :=
  -- (A, (w, t)) ↦ ((w,A),t)
  (ContinuousLinearEquiv.prodAssoc ℝ (Center d) ℝ ℝ).symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ (Center d) ℝ).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ))

theorem portToLabel_apply (d : ℕ) (x) :
    portToLabel d x = ((x.2.1, x.1), x.2.2) := rfl

theorem portToLabel_symm_apply (d : ℕ) (x) :
    (portToLabel d).symm x = (x.1.2, x.1.1, x.2) := rfl

theorem finrank_hyperLabel (hd : d = 2 ∨ d = 3) :
    Module.finrank ℝ (HyperLabel d) = Module.finrank ℝ (PC d) :=
  (((pcEquiv hd).trans (portToLabel d)).toLinearEquiv.finrank_eq).symm

/-! ## Physical parameters and epoch gauge -/
open Final

namespace Final.Param

variable (p : Param)

/-- Unit triple masses. -/
def mass : Mass (Fin 3) :=
  ![p.2.1, p.2.2, 1 - p.2.1 - p.2.2]

/-- Good physical parameters: no mass-order requirement. -/
def Valid : Prop := 0 < p.1 ∧ p.mass.Pos

def ofMass (j : ℝ) (m : Mass (Fin 3)) : Param := (j, m 0, m 1)

@[simp] theorem mass_zero : mass p 0 = p.2.1 := rfl
@[simp] theorem mass_one : mass p 1 = p.2.2 := rfl
@[simp] theorem mass_two : mass p 2 = 1 - p.2.1 - p.2.2 := rfl

@[simp] theorem mass_total : p.mass.total = 1 := by
  rw [Mass.total, Mass.weight, Fin.sum_univ_three, mass_zero, mass_one, mass_two]
  rw [sub_sub, add_sub_cancel]

@[simp] theorem ofMass_mass : ofMass p.1 p.mass = p := rfl

theorem mass_ofMass (j : ℝ) {m : Mass (Fin 3)} (hm : m.total = 1) :
    (ofMass j m).mass = m := by
  apply funext
  refine Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, ?_⟩⟩
  change 1 - m 0 - m 1 = m 2
  rw [sub_sub, ← hm, Mass.total, Mass.weight, Fin.sum_univ_three, add_sub_cancel_left]

theorem analyticAt_mass : AnalyticAt ℝ mass p := by
  refine analyticAt_pi_iff.2 ?_
  have h1 : AnalyticAt ℝ (fun p : Param => p.2.1) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt _
  have h2 : AnalyticAt ℝ (fun p : Param => p.2.2) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt _
  exact Fin.forall_fin_succ.2 ⟨h1, Fin.forall_fin_two.2
    ⟨h2, ((analyticAt_const (v := 1)).sub h1).sub h2⟩⟩

theorem isOpen_valid : IsOpen {p : Param | p.Valid} := by
  have cm : Continuous mass := continuous_iff_continuousAt.2 fun p =>
    (analyticAt_mass p).continuousAt
  refine (isOpen_lt continuous_const continuous_fst).inter ?_
  change IsOpen {p : Param | ∀ i, 0 < mass p i}
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp cm)

end Final.Param

/-- Energy (triple units); parameters; reduced epoch coordinates. -/
abbrev EpochLoc (d : ℕ) := ℝ × Loc d

/-- Epoch coordinates are homogeneous: weight two on outer radial
position and weight zero on angular positions. -/
def epochPrim (d : ℕ) : Prim d :=
  Prim.cut fun i => if i.val = 0 then 2 else 0

open scoped RealInnerProductSpace

/-- Homogeneous primitive on port coordinates used for epoch cuts. -/
def apoForm (z v : Port d) : ℝ :=
  -(z.2.2 * v.2.1) - 2 * (z.2.1 * v.2.2) +
    ⟪Center.pp d z.1, Center.qq d v.1⟫

private theorem cp2 (x y : Center 2) :
    ⟪Center.pp 2 x, Center.qq 2 y⟫ = x.2 * y.1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
  exact mul_comm _ _

private theorem cp3 (x y : Center 3) :
    ⟪Center.pp 3 x, Center.qq 3 y⟫ = x.1.2 * y.1.1 + x.2.2 * y.2.1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)

private theorem away (u v : ℝ) : (1 - 0) * u - 0 * v = u := by
  rw [sub_zero, one_mul, zero_mul, sub_zero]

private theorem here (u v : ℝ) : (1 - 2) * u - 2 * v = -u - 2 * v := by
  rw [show (1:ℝ) - 2 = -1 by norm_num, neg_one_mul]

theorem epochPrim_beta (hd : d = 2 ∨ d = 3) (x : Loc d) (v) :
    (epochPrim d).beta x v = apoForm (pcRead d x.2) (pcRead d v) := by
  rw [epochPrim, Prim.beta, Prim.cut, one_smul, Prim.bil_apply, apoForm]
  rcases hd with rfl | rfl
  · rw [cp2, Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (here _ _) (away _ _)
  · rw [cp3, Fin.sum_univ_three, add_assoc]
    exact congrArg₂ (· + ·) (here _ _) (congrArg₂ (· + ·) (away _ _) (away _ _))

end OAI.MathematicalPhysics.NewtonianGravity.Two
