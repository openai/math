module

public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Chart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Workshop
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Kick.Statement
import OAI.Analysis.AsymptoticField.Material

/-!
# Design moves for focusing and heating

One side dwell from the proposed schedule. Design an ideal deformation
(`Design.Y`) and execute by an ideal motor (`Design.drive`), proving jet
and size bounds, not worrying yet how to generate the motor from the
actual apparatus. Later we realize (up to a small correction) using the
pulse kit, once we have laid out the full schedule.

## A volume-preserving bend

In coordinates (a,b,c), dilate b and contract c by a factor depending
on a. This supplies the quadratic jet of our focusing dwell.
-/

open OAI.Analysis AsymptoticField.Flow
open AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture.Prism

open AsymptoticField HarmonicTransfer TwoRegionControl Set Metric Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

def factor (h : 𝓡) (x : AsymptoticVector3) : 𝓡 := 1 + h * x 0 + (h * x 0) * (h * x 0)

def bend (h : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ![x 0, factor h x * x 1, (factor h x)⁻¹ * x 2]

def undo (h : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ![x 0, (factor h x)⁻¹ * x 1, factor h x * x 2]

lemma factor_lower (h x) : 1 ≤ ‖factor h x‖ :=
  gap_lower (by unfold factor; generalize h * x 0 = z; nlinarith [sq_nonneg (1 + 2 * z)])

lemma factor_ne (h x) : factor h x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (factor_lower h x))

@[simp] lemma bend_undo (h x) : bend h (undo h x) = x := by
  rw [bend, show factor h (undo h x) = factor h x from rfl, undo]
  ext i; fin_cases i <;> simp [factor_ne]

@[simp] lemma undo_bend (h x) : undo h (bend h x) = x := by
  rw [undo, show factor h (bend h x) = factor h x from rfl, bend]
  ext i; fin_cases i <;> simp [factor_ne]

@[simp] lemma bend_zero (h) : bend h 0 = 0 := by
  ext i; fin_cases i <;> simp [bend]

@[simp] lemma zero_bend (x) : bend 0 x = x := by
  ext i; fin_cases i <;> simp [bend, factor]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {h : X → 𝓡} {f : X → AsymptoticVector3} {P : Set X} {x : X}

lemma regular_factor (rh : Regular h) (rf : Regular f) : Regular (fun y => factor (h y) (f y)) :=
  let p := rh.mul (rf.apply 0)
  ((RegularOn.const 1).add p).add (p.mul p)

lemma regular_recip (rh : Regular h) (rf : Regular f) : Regular (fun y => (factor (h y) (f y))⁻¹) :=
  (regular_factor rh rf).inv (fun _ _ => factor_ne _ _)

lemma regular_bend (rh : Regular h) (rf : Regular f) : Regular (fun y => bend (h y) (f y)) := by
  refine RegularOn.pi fun i => ?_
  fin_cases i
  · exact rf.apply 0
  · exact (regular_factor rh rf).mul (rf.apply 1)
  · exact (regular_recip rh rf).mul (rf.apply 2)

lemma regular_undo (rh : Regular h) (rf : Regular f) : Regular (fun y => undo (h y) (f y)) := by
  refine RegularOn.pi fun i => ?_
  fin_cases i
  · exact rf.apply 0
  · exact (regular_recip rh rf).mul (rf.apply 1)
  · exact (regular_factor rh rf).mul (rf.apply 2)

lemma jet_factor (jh : JetBound P h x 1) (jf : JetBound P f x 1) :
    JetBound P (fun y => factor (h y) (f y)) x 1 :=
  let p := jh.mul (jf.apply 0)
  (((JetBound.const 1).add p).add (p.mul p)).mono (by trop [])

lemma jet_recip (jh : JetBound P h x 1) (jf : JetBound P f x 1) :
    JetBound P (fun y => (factor (h y) (f y))⁻¹) x 1 :=
  ((jet_factor jh jf).inv (factor_ne _ _) (factor_lower ..)).mono (by simp)

lemma jet_bend (jh : JetBound P h x 1) (jf : JetBound P f x 1) :
    JetBound P (fun y => bend (h y) (f y)) x 1 := by
  unfold bend
  jets [jet_factor jh jf, jet_recip jh jf]
  simp

lemma jet_undo (jh : JetBound P h x 1) (jf : JetBound P f x 1) :
    JetBound P (fun y => undo (h y) (f y)) x 1 := by
  unfold undo
  jets [jet_factor jh jf, jet_recip jh jf]
  simp

end

/-! ## Jacobian -/

def turn (h : 𝓡) (x : AsymptoticVector3) : 𝓡 := h + (h * x 0 + h * x 0) * h

lemma regularAt_bend (h x) : RegularAt (bend h) x :=
  (regular_bend (.const h) .id).atPoint

lemma dirDerivWithin_bend (h x v) :
    dirDerivWithin univ v (bend h) x =
      ![v 0, turn h x * v 0 * x 1 + factor h x * v 1,
        -(turn h x * v 0 / factor h x ^ 2) * x 2 + (factor h x)⁻¹ * v 2] := by
  have f : HasRegularDerivAlongAt x v (factor h) (turn h x * v 0) := by
    unfold factor turn
    jets
    ring
  unfold bend
  chain_cd
  · exact factor_ne _ _
  · rfl

lemma det_bend (h x) : (jacobianWithin univ (bend h) x).det = 1 := by
  simp [Matrix.det_fin_three, jacobianWithin, dirDerivWithin_bend, asymptoticUnitVec, factor_ne]

@[simp] lemma jac_bend (h) : jacobianWithin univ (bend h) 0 = 1 := by
  ext i j
  change dirDerivWithin _ _ (bend h) _ i = _
  have e v : dirDerivWithin univ v (bend h) 0 = v := by
    ext i; fin_cases i <;> simp [dirDerivWithin_bend, factor]
  rw [e]
  simp [asymptoticUnitVec, Pi.single_apply, Matrix.one_apply]

def lag (h : 𝓡) (v : AsymptoticVector3) := dirDerivWithin univ v (jacobianWithin univ (bend h)) 0

lemma lag_entry (h v) : lag h v 1 0 = h * v 1 := by
  have f (x : AsymptoticVector3) : jacobianWithin univ (bend h) x 1 0 = turn h x * x 1 := by
    simp [jacobianWithin, dirDerivWithin_bend, asymptoticUnitVec]
  rw [lag, ← (regularAt_bend _ _).cjac.cdr.dirDerivWithin_entry]
  simp only [f]
  unfold turn
  chain_cd
  simp

lemma norm_lag {h v} (hh : ‖h‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖lag h v‖ ≤ 1 := by
  have j : JetBound (closedBall 0 1) (bend h) 0 1 :=
    jet_bend ((JetBound.const h).mono hh)
      (.id (by simp) fun _ hx => mem_closedBall_zero_iff.mp hx)
  exact ((j.cjac one_pos Subset.rfl).cd (mem_closedBall_zero_iff.mpr hv)).norm.trans
    (by simp)

/-! ## With linear frames -/

def maneuver (B D : AsymptoticMatrix3) (h : 𝓡) (x : AsymptoticVector3) :=
  D *ᵥ bend h (B *ᵥ x)

def reverse (B D : AsymptoticMatrix3) (h : 𝓡) (y : AsymptoticVector3) :=
  B⁻¹ *ᵥ undo h (D⁻¹ *ᵥ y)

private lemma reg_linear (A : AsymptoticMatrix3)
    (x : AsymptoticVector3) : RegularAt (fun y => A *ᵥ y) x :=
  (RegularAt.const A).mulVec .id

lemma jac_maneuver (B D h x) :
    jacobianWithin univ (maneuver B D h) x = D * jacobianWithin univ (bend h) (B *ᵥ x) * B := by
  have j := jacobianWithin_comp₂ (reg_linear D _) (regularAt_bend h _) (reg_linear B x)
  rw [jacobianWithin_mulVec_id, jacobianWithin_mulVec_id] at j
  exact j

lemma center_maneuver (B D h) :
    jacobianWithin univ (maneuver B D h) 0 = D * B := by simp [jac_maneuver]

lemma hess_maneuver (B D h v) :
    dirDerivWithin univ v (jacobianWithin univ (maneuver B D h)) 0 = D * lag h (B *ᵥ v) * B := by
  rw [funext (jac_maneuver B D h)]
  have b := reg_linear B 0
  have f := (regularAt_bend h (B *ᵥ 0)).cjac
  have r := f.comp b
  rw [((RegularAt.const D).matMul r).cdr.dirDerivWithin_matMul (RegularAt.const B).cdr,
    (RegularAt.const D).cdr.dirDerivWithin_matMul r.cdr, dirDerivWithin_const, dirDerivWithin_const,
    mul_zero, zero_mul, add_zero, zero_add, f.cdr.dirDerivWithin_comp b.cdr (mapsTo_univ ..),
    ← jacobianWithin_mulVec, jacobianWithin_mulVec_id, Matrix.mulVec_zero]
  rfl

section
variable {B D : AsymptoticMatrix3}

lemma det_maneuver (h x) (b : B.det = 1) (d : D.det = 1) :
    (jacobianWithin univ (maneuver B D h) x).det = 1 := by
  rw [jac_maneuver, Matrix.det_mul, Matrix.det_mul, d, det_bend, b, mul_one, mul_one]

lemma SL.unit (b : B.det = 1) : IsUnit B.det := b.symm ▸ isUnit_one

lemma SL.inv_norm (b : B.det = 1) (hb : ‖B‖ ≤ 1) : ‖B⁻¹‖ ≤ 1 := by
  simpa only [one_pow] using norm_inv_matrix_unit (by simp [b]) hb

lemma maneuver_reverse (b : B.det = 1) (d : D.det = 1) (h x) :
    maneuver B D h (reverse B D h x) = x := by
  rw [maneuver, reverse, mulVec_inv _ (SL.unit b), bend_undo, mulVec_inv _ (SL.unit d)]

lemma reverse_maneuver (b : B.det = 1) (d : D.det = 1) (h x) :
    reverse B D h (maneuver B D h x) = x := by
  rw [reverse, maneuver, inv_mulVec _ (SL.unit d), undo_bend, inv_mulVec _ (SL.unit b)]

end

/-!
## Design moves

Before realization by pulses, these are explicit diffeomorphisms
varying on [0,1]. A design has

* matrix path B
* bend coefficient h
* squeeze factor

feeding `maneuver`. We use a slider for easy jet control
of the squeeze.
-/

variable [p : Params]
section

abbrev η : 𝓡 := width 0.0001
def ε : 𝓡 := η ^ 3

lemma η_pos : 0 < η := cpowN_pos _
lemma ε_pos : 0 < ε := pow_pos η_pos _

variable [FarApart]

lemma η_small : ‖η‖ < 1 := by trop []

@[scoped trop_rule] lemma norm_ε : ‖ε‖ = wi 0.0003 := by unfold ε; trop []

lemma ε_le_one : ε ≤ 1 := by
  by_contra! h
  trop [AsymptoticField.norm_mono zero_le_one h.le]

structure Bridge where
  B : 𝓡 → AsymptoticMatrix3
  b0 : B 0 = 1
  det : ∀ t, (B t).det = 1
  reg : Regular B
  jet : ∀ t, JetBound (closedBall 0 1) B t 1

structure Design extends Bridge where
  h : 𝓡
  norm_h : ‖h‖ ≤ 1
  s : 𝓡
  squeeze : s ∈ Icc ε 1

namespace Design

open Workshop
variable (d : Design)

def slide := slider 1 d.s

def D (t) := diagonal (d.slide t)⁻¹

def Y (t) := maneuver (d.B t) (d.D t) (cstep t * d.h)
def Z (t) := reverse (d.B t) (d.D t) (cstep t * d.h)

section
omit [FarApart]

lemma norm_B (t) : ‖d.B t‖ ≤ 1 := (d.jet t).norm

lemma norm_B_inv (t) : ‖(d.B t)⁻¹‖ ≤ 1 := SL.inv_norm (d.det t) (d.norm_B t)

lemma s_pos : 0 < d.s := ε_pos.trans_le d.squeeze.1

lemma slide_pos (t) : 0 < d.slide t := slider_pos one_pos d.s_pos t

lemma slide_norm (t) : ‖d.slide t‖ ∈ Icc ‖ε‖ 1 := by
  have h := slider_mem one_pos d.s_pos t
  rw [uIcc_of_ge d.squeeze.2] at h
  exact ⟨AsymptoticField.norm_mono ε_pos.le (d.squeeze.1.trans h.1),
    (AsymptoticField.norm_mono (d.slide_pos _).le h.2).trans norm_one.le⟩

lemma det_D (t) : (d.D t).det = 1 :=
  diagonal_det (inv_ne_zero (d.slide_pos t).ne')

lemma D_zero : d.D 0 = 1 := by
  rw [D, slide, slider_left one_pos _ le_rfl, inv_one, diagonal_one]

lemma D_one : d.D 1 = diagonal d.s⁻¹ := by
  rw [D, slide, slider_right _ d.s_pos le_rfl]

lemma det_Y (t x) : (jacobianWithin univ (d.Y t) x).det = 1 :=
  det_maneuver _ _ (d.det t) (d.det_D t)

lemma YZ (t x) : d.Y t (d.Z t x) = x :=
  maneuver_reverse (d.det t) (d.det_D t) _ _

lemma ZY (t x) : d.Z t (d.Y t x) = x :=
  reverse_maneuver (d.det t) (d.det_D t) _ _

lemma Y_fix (t) : d.Y t 0 = 0 := by simp [Y, maneuver]

lemma start (x) : d.Y 0 x = x := by simp [Y, maneuver, d.D_zero, d.b0]

/-- Designed center derivative at end. -/
def map := diagonal d.s⁻¹ * d.B 1

lemma jac_final : jacobianWithin univ (d.Y 1) 0 = d.map := by
  rw [Y, center_maneuver, d.D_one, map]

lemma det_map : d.map.det = 1 := d.jac_final ▸ d.det_Y 1 0

def memory (v : AsymptoticVector3) :=
  d.map⁻¹ * dirDerivWithin univ v (jacobianWithin univ (d.Y 1)) 0

lemma memory_eq (v) :
    d.memory v = (d.B 1)⁻¹ * lag d.h (d.B 1 *ᵥ v) * d.B 1 := by
  rw [memory, Y, hess_maneuver, map, ← d.D_one, Matrix.mul_inv_rev, mul_assoc,
    ← mul_assoc (d.D 1)⁻¹, ← mul_assoc (d.D 1)⁻¹,
    inv_mul_of_det_one (d.det_D 1)]
  simp [mul_assoc]

lemma norm_memory {v} (hv : ‖v‖ ≤ 1) : ‖d.memory v‖ ≤ 1 := by
  have h : ‖d.B 1 *ᵥ v‖ ≤ 1 := by trop [hv, d.norm_B 1]
  rw [d.memory_eq]
  trop [norm_lag d.norm_h h, d.norm_B 1, d.norm_B_inv 1]

lemma regular_D : Regular d.D := by
  have r : Regular d.slide := regular_slider _ _
  refine RegularOn.of_entry fun i j => ?_
  simp only [D, diagonal, inv_inv]
  rcases eq_or_ne i j with rfl | e
  · simp only [Matrix.diagonal_apply_eq]
    fin_cases i
    · exact r
    · exact r.inv (fun _ _ => (d.slide_pos _).ne')
    · exact RegularOn.const 1
  · simp only [Matrix.diagonal_apply_ne _ e]
    exact .const _

lemma regular_Y : Regular (uncurry d.Y) :=
  (d.regular_D.after RegularOn.id.fst).mulVec
    (regular_bend ((regular_cstep.after RegularOn.id.fst).mul (.const d.h))
      ((d.reg.after RegularOn.id.fst).mulVec RegularOn.id.snd))

lemma regular_Z : Regular (uncurry d.Z) := by
  unfold uncurry Z reverse
  simp only [inv_of_det_one (d.det _), inv_of_det_one (d.det_D _)]
  exact (d.reg.adjugate.after RegularOn.id.fst).mulVec
    (regular_undo ((regular_cstep.after RegularOn.id.fst).mul (.const d.h))
      ((d.regular_D.adjugate.after RegularOn.id.fst).mulVec RegularOn.id.snd))

end

lemma jet_D (t) : JetBound (closedBall 0 1) d.D t ‖ε‖⁻¹ := by
  have j : JetBound _ d.slide _ ‖d.slide t‖ := jet_slider 1 d.s t
  obtain ⟨l, h⟩ := d.slide_norm t
  refine JetBound.of_entry (by trop []) fun i k => ?_
  simp only [D, diagonal, inv_inv]
  rcases eq_or_ne i k with rfl | e
  · simp only [Matrix.diagonal_apply_eq]
    fin_cases i
    · exact j.mono (by trop [h])
    · exact (j.inv (d.slide_pos t).ne' le_rfl).mono (by trop [l])
    · exact (JetBound.const 1).mono (by trop [])
  · simp only [Matrix.diagonal_apply_ne _ e]
    exact (JetBound.const 0).mono (by trop [])

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {P : Set X} {t : X → 𝓡} {f : X → AsymptoticVector3} {x : X}

omit [FarApart] in
private lemma coeff (jt : JetBound P t x 1) :
    JetBound P (fun y => cstep (t y) * d.h) x 1 :=
  (((cjet_cstep _).comp jt.map).mul (.const d.h)).mono (by trop [d.norm_h])

lemma jet_Y (jt : JetBound P t x 1) (jf : JetBound P f x 1) :
    JetBound P (fun y => d.Y (t y) (f y)) x ‖ε‖⁻¹ := by
  have m := jt.map.mono (fun _ hz => mem_closedBall_zero_iff.mpr hz)
  exact (((d.jet_D _).comp m).mulVec
    (jet_bend (d.coeff jt) ((((d.jet _).comp m).mulVec jf).mono (one_mul _).le))).mono
    (mul_one _).le

lemma jet_Z (jt : JetBound P t x 1) (jf : JetBound P f x (wi 0.01)) :
    JetBound P (fun y => d.Z (t y) (f y)) x 1 := by
  have m := jt.map.mono (fun _ hz => mem_closedBall_zero_iff.mpr hz)
  unfold Z reverse
  simp only [inv_of_det_one (d.det _), inv_of_det_one (d.det_D _)]
  exact (((d.jet _).comp m).adjugate.mulVec
    (jet_undo (d.coeff jt)
      ((((d.jet_D _).comp m).adjugate.mulVec jf).mono (by trop [])))).mono (by simp)

lemma map_bounds : ‖d.map‖ ≤ ‖ε‖⁻¹ ∧ ‖d.map⁻¹‖ ≤ ‖ε‖⁻¹ := by
  have l := AsymptoticField.norm_mono ε_pos.le d.squeeze.1
  have h := AsymptoticField.norm_mono d.s_pos.le d.squeeze.2
  have g : 1 ≤ ‖d.s⁻¹‖ := by trop [l, h]
  rw [map, Matrix.mul_inv_rev]
  exact ⟨by trop [norm_diagonal g, d.norm_B 1, l],
    by trop [norm_diagonal_inv g, d.norm_B_inv 1, l]⟩

end Design

omit p [FarApart] in
lemma roomy_disk {r} (hr : 0 < r) : Roomy (disk r) r where
  pos := hr
  add hx hv := um_add hx hv

namespace Design
variable (d : Design) {t : 𝓡} {x y : AsymptoticVector3}

lemma skin (ht : ‖t‖ ≤ 1) : Skin (disk 1) (disk 1) (d.Y t) ‖ε‖⁻¹ :=
  ⟨d.regular_Y.onSet.holdLeft (mem_univ t),
    fun _ hx => d.jet_Y (t := fun _ => t) (f := fun x => x)
      ((JetBound.const t).mono ht) (.id hx fun _ h => h)⟩

lemma skin_Z (ht : ‖t‖ ≤ 1) :
    Skin (disk (wi 0.01)) (disk (wi 0.01)) (d.Z t) 1 :=
  ⟨d.regular_Z.onSet.holdLeft (mem_univ t),
    fun _ hx => d.jet_Z (t := fun _ => t) (f := fun x => x)
      ((JetBound.const t).mono ht) (.id hx fun _ h => h)⟩

lemma lip (ht : ‖t‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖d.Y t x - d.Y t y‖ ≤ ‖ε‖⁻¹ * ‖x - y‖ := by
  simpa using (d.skin ht).lip (roomy_disk one_pos) hx hy

lemma norm (ht : ‖t‖ ≤ 1) (hx : ‖x‖ ≤ wi 0.65) : ‖d.Y t x‖ ≤ wi 0.64 := by
  have l := d.lip ht (hx.trans (by trop [])) (y := 0) (by simp)
  rw [d.Y_fix, sub_zero, sub_zero] at l
  trop [l, hx]

lemma co (ht : ‖t‖ ≤ 1) (hx : ‖x‖ ≤ wi 0.65) (hy : ‖y‖ ≤ wi 0.65) :
    ‖x - y‖ ≤ wi (-0.01) * ‖d.Y t x - d.Y t y‖ := by
  have g : wi 0.64 ≤ wi 0.01 := by trop []
  have l := (d.skin_Z ht).lip (roomy_disk (Real.exp_pos _))
    ((d.norm ht hx).trans g) ((d.norm ht hy).trans g)
  rw [d.ZY, d.ZY] at l
  exact l.trans (by trop [])

/-! ## Persistence to nearby points -/

lemma est_A (hx : ‖x‖ ≤ wi 0.65) :
    ‖jacobianWithin univ (d.Y 1) x - d.map‖ ≤ wi 0.64 := by
  have s := roomy_disk one_pos
  have j := (d.skin (t := 1) norm_one.le).jac s.open one_pos Subset.rfl
  have l := j.lip s (y := x) (hx.trans (by trop [])) (x := 0) (norm_zero.trans_le zero_le_one)
  rw [d.jac_final, sub_zero] at l
  trop [l, hx]

lemma est_dirDerivWithin (hx : ‖x‖ ≤ wi 0.65) {v : AsymptoticVector3} (hv : ‖v‖ ≤ 1) :
    ‖dirDerivWithin univ v (jacobianWithin univ (d.Y 1)) x - d.map * d.memory v‖ ≤ wi 0.64 := by
  have s := roomy_disk one_pos
  have j := (d.skin (t := 1) norm_one.le).jac s.open one_pos Subset.rfl
  have h : Regular (d.Y 1) := d.regular_Y.onSet.holdLeft (mem_univ 1)
  have k : Skin (disk 1) (disk 1) (dirDerivWithin univ v (jacobianWithin univ (d.Y 1))) (‖ε‖⁻¹ / 1) :=
    ⟨((h.jacobianWithin_univ isOpen_univ).cd uniqueDiffOn_univ v).onSet,
      fun _ h => (j.jet _ h).cd hv⟩
  rw [memory, ← mul_assoc, mul_inv_of_det_one d.det_map, one_mul]
  exact (k.lip s (hx.trans (by trop [])) (norm_zero.trans_le zero_le_one)).trans
    (by trop [hx])

end Design

end

/-!
## Moving to visits

Execute the design outward and homeward (on unit intervals), by
localizing its Eulerian velocity to a compact CW motor. Work in CW axes.
This is the ideal movement; pulse synthesis later.
-/

open Workshop Filter

/-! ## Running a design in CW axes -/

def play (back : Bool) (t : 𝓡) := if back then 1 - cstep t else cstep t

section
omit p
variable (back : Bool)

lemma regular_play : Regular (play back) := by
  cases back
  · exact regular_cstep
  · exact (RegularOn.const 1).sub regular_cstep

lemma jet_play (t) : JetBound {v | ‖v‖ ≤ 1} (play back) t 1 := by
  cases back
  · exact cjet_cstep t
  · exact ((JetBound.const 1).sub (cjet_cstep t)).mono (by trop [])

lemma silent_play {t} (ht : t ∉ Ioo (0 : 𝓡) 1) : HasDerivAt (play back) 0 t := by
  have h := hasDerivAt_cstep t
  rw [stepDot_silent ht] at h
  cases back
  · exact h
  · exact (neg_zero (G := 𝓡)) ▸ h.const_sub 1

end

namespace Design

variable (d : Design) (b : Bool)

def here (s) (x) := axesᵀ *ᵥ d.Y s (axes *ᵥ x)

def run : Wind := fun t => d.here (play b t)

def traceBack : Wind :=
  fun t x => axesᵀ *ᵥ d.Z (play b t) (axes *ᵥ x)

def rate : Wind := curry (dirDerivWithin univ (1, 0) (uncurry (d.run b)))

def motor : Wind := fun t y => d.rate b t (d.traceBack b t y)

lemma back (t x) : d.traceBack b t (d.run b t x) = x := by
  rw [traceBack, run, here, axes_axesT, d.ZY, axesT_axes]

lemma forward (t y) : d.run b t (d.traceBack b t y) = y := by
  rw [traceBack, run, here, axes_axesT, d.YZ, axesT_axes]

lemma regular_here : Regular (uncurry d.here) :=
  (RegularOn.const axesᵀ).mulVec (d.regular_Y.after
    (f := fun q : 𝓡 × AsymptoticVector3 => (q.1, axes *ᵥ q.2))
    (RegularOn.id.fst.prod ((RegularOn.const axes).mulVec RegularOn.id.snd)))

lemma regular_run : Regular (uncurry (d.run b)) := by
  unfold run uncurry
  exact d.regular_here.after (f := fun q : 𝓡 × AsymptoticVector3 => (play b q.1, q.2))
    (((regular_play b).after RegularOn.id.fst).prod RegularOn.id.snd)

lemma regular_back : Regular (uncurry (d.traceBack b)) :=
  (RegularOn.const axesᵀ).mulVec (d.regular_Z.after
    (f := fun q : 𝓡 × AsymptoticVector3 => (play b q.1, axes *ᵥ q.2))
    (((regular_play b).after RegularOn.id.fst).prod ((RegularOn.const axes).mulVec RegularOn.id.snd)))

lemma regular_rate : Regular (uncurry (d.rate b)) :=
  (d.regular_run b).cd uniqueDiffOn_univ _

lemma regular_motor : Regular (uncurry (d.motor b)) :=
  (d.regular_rate b).after (f := fun q : 𝓡 × AsymptoticVector3 => (q.1, d.traceBack b q.1 q.2))
    (RegularOn.id.fst.prod (d.regular_back b))

lemma derivative (x t) :
    HasDerivAt (fun s => d.run b s x) (d.rate b t x) t :=
  hasDerivAt_dirDerivWithin_left (p := (t, x)) (d.regular_run b).atPoint.diff

lemma silent {t} (ht : t ∉ Ioo (0 : 𝓡) 1) (y) : d.motor b t y = 0 := by
  rw [motor]
  generalize d.traceBack b t y = x
  have g := (d.regular_here.atPoint (x := (play b t, x))).holdRight
  refine (d.derivative b x t).unique ?_
  simpa using! (g.diff.hasDerivAt.scomp t (silent_play b ht))

lemma det_here (s x) : (jacobianWithin univ (d.here s) x).det = 1 := by
  have r := (d.regular_Y.atPoint (x := (s, axes *ᵥ x))).holdLeft
  have e := jacobianWithin_comp₂ ((RegularAt.const axesᵀ).mulVec .id) r
    (x := x) ((RegularAt.const axes).mulVec .id)
  rw [jacobianWithin_mulVec_id, jacobianWithin_mulVec_id] at e
  exact (congrArg Matrix.det e).trans (by simp [Matrix.det_mul, d.det_Y])

lemma div (t y) : cdiv univ (d.motor b t) y = 0 := by
  rw [← d.forward b t y]
  generalize d.traceBack b t y = x
  have c : Material.Change t (fun _ => 0) (d.motor b t) (d.run b) x :=
    { base := .const 0
      space := (d.regular_motor b).atPoint.holdLeft
      chart := (d.regular_run b).atPoint
      drives := .of_forall fun z => by rw [comp_apply, motor, d.back]; rfl }
  have e := c.rate_det
  have k s z : (jacobianWithin univ (d.run b s) z).det = 1 := d.det_here _ _
  simp only [k, cdiv_const, sub_zero, one_mul] at e
  exact e.symm.trans (dirDerivWithin_const _ _)

variable [FarApart]

lemma jet_rate {q : 𝓡 × AsymptoticVector3} (hq : ‖q.2‖ ≤ 1) :
    JetBound ({v | ‖v‖ ≤ 1} ×ˢ disk 1) (uncurry (d.rate b)) q ‖ε‖⁻¹ := by
  let P := {v : 𝓡 | ‖v‖ ≤ 1} ×ˢ disk 1
  have i := PositiveOrderJetBound.refl q (show 0 ∈ P by simp [P, disk])
  have j := d.jet_Y ((jet_play b q.1).comp i.fst)
    (((JetBound.const axes).mulVec (i.snd.cjet hq)).mono (by trop []))
  have k : JetBound P (uncurry (d.run b)) q ‖ε‖⁻¹ :=
    ((JetBound.const axesᵀ).mulVec j).mono (by trop [])
  exact k.cd (v := (1, 0)) (by simp [P, disk])

lemma jet_motor {t y} (hy : ‖y‖ ≤ wi 0.01) :
    JetBound ({v | ‖v‖ ≤ 1} ×ˢ disk (wi 0.01)) (uncurry (d.motor b)) (t, y) ‖ε‖⁻¹ := by
  let P := {v : 𝓡 | ‖v‖ ≤ 1} ×ˢ disk (wi 0.01)
  have i := PositiveOrderJetBound.refl (t, y) (show 0 ∈ P by simp [P, disk, (norm_nonneg y).trans hy])
  have j := d.jet_Z ((jet_play b t).comp i.fst)
    (((JetBound.const axes).mulVec (i.snd.cjet hy)).mono (by trop []))
  have k : JetBound P (uncurry (d.traceBack b)) (t, y) 1 :=
    ((JetBound.const axesᵀ).mulVec j).mono (by trop [])
  unfold motor
  exact (d.jet_rate b (q := (t, uncurry (d.traceBack b) (t, y))) k.norm).comp
    (f := fun q : 𝓡 × AsymptoticVector3 => (q.1, uncurry (d.traceBack b) q))
    (i.fst.prod k.map)

lemma localize :
    ∃ u, Motor u (e 211) (e 211) ∧
      ∀ t y, ‖y‖ ≤ wi 0.64 → u t y = d.motor b t y := by
  have pos : 0 < wi 0.5 := by trop []
  obtain ⟨m, on_, off⟩ := Mask.ball pos le_rfl
  have r := d.regular_motor b
  refine ⟨m.cover (d.motor b), ⟨m.cover_regular r, ?_,
    fun t => m.cover_div r (d.div b t), ?_⟩,
    fun _ y hy => (on_ _ (by trop [hy])).cover _ _⟩
  · intro q
    refine (m.cover_jet_all (by trop) le_rfl (by trop []) off r (A := ‖ε‖⁻¹) ?_ q).mono (by trop [])
    rintro ⟨t, y⟩ hy
    exact (d.jet_motor b (hy.trans (by trop []))).mono_set
      (fun _ h =>
        have m := max_le_iff.mp (mem_closedBall_zero_iff.mp h)
        ⟨m.1.trans (by trop []), m.2.trans (by trop [])⟩)
  · intro t y h
    exact ⟨by_contra fun n => h (m.cover_rest (d.silent b n) y),
      not_lt.mp fun n => h ((off _ n).cover _ _)⟩

end Design

/-! ## Geometry at both colonies -/

open Kick

def base (side : Bool) : Set AsymptoticVector3 := if side then Dwell.sideBall else Dwell.mainBall
def goal (side : Bool) : Set AsymptoticVector3 := if side then disk (wi 0.01) else {x | ‖x‖ = 1}

structure Sized (i : Bool) (F : AsymptoticVector3 → AsymptoticVector3) (R : ℝ) : Prop where
  maps : MapsTo F (base i) (goal i)
  reg : RegularOn F (base i)
  jet {x} : x ∈ base i → JetBound (closedBall 0 R⁻¹) F x 1
  det {x} : x ∈ base i → (jacobianWithin univ F x).det = 1
  lip {x y} : x ∈ base i → y ∈ base i → ‖F x - F y‖ ≤ R * ‖x - y‖
  co {x y} : x ∈ base i → y ∈ base i → ‖x - y‖ ≤ R * ‖F x - F y‖

variable [FarApart]

omit [FarApart] in
lemma base_open (i) : IsOpen (base i) := by
  cases i <;> exact IsUltrametricDist.isOpen_closedBall _ (Real.exp_pos _).ne'

lemma goal_sub (i) : goal i ⊆ minusBall := by
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  cases i
  · exact le_of_eq hx
  · exact le_trans hx (by trop [])

lemma norm_main {x} (hx : x ∈ base false) : ‖x‖ = 1 := by
  trop [mem_closedBall_iff_norm.mp hx,
    show ‖(Pi.single 2 (-1) : AsymptoticVector3)‖ = 1 by simp [Pi.norm_single]]

lemma main_not_side {x} (hx : x ∈ base false) : x ∉ base true := by
  intro h
  trop [norm_main hx, mem_closedBall_zero_iff.mp h]

lemma home (i) {R : ℝ} (h : 1 ≤ R) : Sized i id R := by
  have m : MapsTo id (base i) (goal i) := by
    cases i
    · exact fun _ hx => norm_main hx
    · exact fun _ hx => (mem_closedBall_zero_iff.mp hx).trans (by trop [])
  exact ⟨m, .id, fun hx =>
    JetBound.id (mem_closedBall_zero_iff.mp (goal_sub i (m hx))) (fun _ hv =>
      (mem_closedBall_zero_iff.mp hv).trans (by trop [h])),
    fun _ => by rw [jacobianWithin_id, Matrix.det_one],
    fun _ _ => le_mul_of_one_le_left (norm_nonneg _) h,
    fun _ _ => le_mul_of_one_le_left (norm_nonneg _) h⟩

section
omit [FarApart]
variable {i : Bool} {F G : AsymptoticVector3 → AsymptoticVector3} {R L : ℝ}

lemma Sized.weaken (f : Sized i F R) (pos : 0 < R) (h : R ≤ L) :
    Sized i F L where
  __ := f
  jet hx := (f.jet hx).mono_set (closedBall_subset_closedBall (by trop [pos, h]))
  lip hx hy := (f.lip hx hy).trans (by trop [pos, h])
  co hx hy := (f.co hx hy).trans (by trop [pos, h])

lemma Sized.congr (f : Sized i F R) (e : EqOn G F (base i)) : Sized i G R where
  maps x hx := e hx ▸ f.maps hx
  reg := f.reg.congr e
  jet hx := (f.jet hx).congr (mem_of_superset ((base_open _).mem_nhds hx) e)
  det hx := by rw [jacobianWithin_congr (mem_of_superset ((base_open _).mem_nhds hx) e), f.det hx]
  lip hx hy := by rw [e hx, e hy]; exact f.lip hx hy
  co hx hy := by rw [e hx, e hy]; exact f.co hx hy

end

namespace Design

variable (d : Design) {x : AsymptoticVector3} {s : 𝓡}

/-- Combined chart at the two colonies, parameterized by design time. -/
def mount (s) (x) := if ‖x‖ ≤ wi 0.65 then d.here s x else x

omit [FarApart] in
lemma side (s) : EqOn (d.mount s) (d.here s) (base true) :=
  fun _ hx => ite_eq_left (mem_closedBall_zero_iff.mp hx)

lemma main (s) : EqOn (d.mount s) id (base false) :=
  fun _ hx => ite_eq_right fun h => main_not_side hx (mem_closedBall_zero_iff.mpr h)

omit [FarApart] in
lemma mount_zero : d.mount 0 = id := by
  funext x
  simp [mount, here, d.start]

lemma small (hs : ‖s‖ ≤ 1) (hx : x ∈ base true) :
    ‖d.here s x‖ ≤ wi 0.64 := by
  rw [here, norm_axesT_mulVec]
  exact d.norm hs (by simpa using mem_closedBall_zero_iff.mp hx)

lemma sized (hs : ‖s‖ ≤ 1) (i) : Sized i (d.mount s) (e 211) := by
  cases i
  · exact (home false (by trop [])).congr (d.main s)
  have b {x} (hx : x ∈ base true) : ‖axes *ᵥ x‖ ≤ wi 0.65 := by
    rw [norm_axes_mulVec]; exact mem_closedBall_zero_iff.mp hx
  have j : Skin (base true) (disk (wi 0.65)) (d.here s) ‖ε‖⁻¹ := by
    have i := (d.skin hs).linear (S := base true) (P := disk (wi 0.65)) (mv axes)
      (fun x hx => (norm_axes_mulVec x).le.trans (le_trans hx (by trop [])))
      (fun _ hx => (b hx).trans (by trop []))
    exact ((Skin.const axesᵀ).mulVec i).mono (by trop [])
  have r : Roomy (base true) (wi 0.65) := by
    rw [show base true = disk (wi 0.65) from um_box_eq.symm]
    exact roomy_disk (Real.exp_pos _)
  have k := j.charge r (fun x hx => (d.small hs hx).trans (show wi 0.64 ≤ 1 by trop []))
  refine Sized.congr ⟨fun _ hx => (d.small hs hx).trans (by trop []), j.reg,
    fun hx => (k.jet _ hx).mono_set (fun _ hv =>
      (mem_closedBall_zero_iff.mp hv).trans (by trop [])),
    fun _ => d.det_here _ _,
    fun hx hy => (k.lip r hx hy).trans (by trop []), ?_⟩ (d.side s)
  intro x y hx hy
  have h := d.co hs (b hx) (b hy)
  rw [← Matrix.mulVec_sub, norm_axes_mulVec] at h
  rw [here, here, ← Matrix.mulVec_sub, norm_axesT_mulVec]
  exact h.trans (by trop [])

variable (b : Bool)

def tour (t) := d.mount (play b t)

lemma sized_tour (i t) : Sized i (d.tour b t) (e 211) :=
  d.sized (jet_play b t).norm i

lemma joint (i) : Joint I (base i) (d.tour b) := by
  cases i
  · have j : Joint I (base false) (fun _ x => x) := NearlyInternalOn.id.snd
    exact j.congr (fun _ _ => d.main _)
  · have j : Joint I (base true) (d.run b) := (d.regular_run b).ni.onSet
    exact j.congr (fun _ _ => d.side _)

lemma drive : ∃ u, Motor u (e 211) (e 211) ∧
    ∀ i, ∀ x ∈ base i, CTraj u (fun t => d.tour b t x) I := by
  obtain ⟨u, m, agree⟩ := d.localize b
  refine ⟨u, m, fun i x hx => ⟨(d.joint b i).curve hx, fun t _ => ?_⟩⟩
  cases i
  · have e s : d.tour b s x = x := d.main _ hx
    have z : u t x = 0 := by
      by_contra n
      trop [(m.supp n).2, norm_main hx]
    simp only [e, z]
    exact (hasDerivAt_const ..).hasDerivWithinAt
  · have e s : d.tour b s x = d.run b s x := d.side _ hx
    simp only [e]
    rw [agree t (d.run b t x) (d.small (jet_play b t).norm hx), motor, d.back]
    exact (d.derivative b x t).hasDerivWithinAt

end Design

end StableCascade.SensingAperture.Prism

end

end OAI.MathematicalPhysics.NavierStokes
