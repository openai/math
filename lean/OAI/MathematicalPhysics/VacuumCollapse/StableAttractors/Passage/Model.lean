module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPassageModel
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spherical Hamilton equations and generators (C5.5)

Differentiate the constraint derived in `Model`.
Testing on an infinitesimal rotation gives angular momentum
conservation. Testing on `stroke`, the Hamiltonian vector of Z with
energy held fixed, gives an ODE for Z. On the horizon get explicit flow.

`Seg` collects facts on flow segments. In particular we differentiate
angular momentum conservation on segments in the attracting time direction,
valid up to endpoints of the cylinder; the `map_spin` identity follows by
symplectic duality.
Section `radial` uses the signed axial coordinate for center rays,
including across the center.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Model

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set

open Cyl

open Ray Filter Topology
open scoped Matrix

open scoped Est Price

variable (M : Model)
variable {z : Phase 3}

/-- Infinitesimal rotation, Hamiltonian of a component of J. -/
def spin (a : X 3) (z : Phase 3) : Phase 3 :=
  (a ⨯₃ z.1, a ⨯₃ z.2)

lemma regJ (z) : CAt ⊤ J z := by
  change CAt ⊤ (fun z : Phase 3 => crossCLM z.1 z.2) z
  est

lemma dJ (z w) : fderiv ℝ J z w = z.1 ⨯₃ w.2 + w.1 ⨯₃ z.2 :=
  ((Moves.id z w).fst.cross (Moves.id z w).snd).velocity

lemma dJ_spin (a z) : fderiv ℝ J z (spin a z) = a ⨯₃ J z := by
  rw [dJ, J, leibniz_cross]
  exact add_comm ..

lemma dJ_omega (a z w) : a ⬝ᵥ fderiv ℝ J z w = omega w (spin a z) := by
  rw [dJ, dotProduct_add, ← triple_product_permutation w.2,
    triple_product_permutation a w.1, ← cross_anticomm a z.2,
    dotProduct_neg, dotProduct_comm w.1]
  rfl

lemma d_hamil_self (f : Phase 3 → ℝ) (z) :
    fderiv ℝ f z (hamil f z) = 0 := by
  rw [← omega_hamil, omega, sub_self]

lemma reg_e (hx : len z.1 ≤ 1) (hp : z.2 ≠ 0) : CAt 2 M.e z := by
  have h := M.rayGood hx hp 0
  exact h.reg_H.comp z (contDiffAt_const.prodMk contDiffAt_id)

/-- Hamiltonian vector of Z with e held fixed in taking its differential. -/
def stroke (z : Phase 3) : Phase 3 := hamil M.Z z - M.f (len z.1) • hamil M.e z

lemma stroke_form (z w) :
    omega w (M.stroke z) =
      fderiv ℝ M.Z z w - M.f (len z.1) * fderiv ℝ M.e z w := by
  rw [← omega_hamil, ← omega_hamil]
  simp only [stroke, omega, taut, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  price +defeq only

section deriv

variable (hx : len z.1 ∈ Ioc 0 1) (hp : z.2 ≠ 0)
include hx hp

lemma reg_Z : CAt 2 M.Z z := by
  unfold Z
  have hr : CAt 2 (fun z : Phase 3 => len z.1) z :=
    (contDiffAt_len (len_pos.mp hx.1)).comp z contDiffAt_fst
  have he := M.reg_e hx.2 hp
  have hf := M.regf hx
  have hy := M.regY' hx
  have ha : CAt 2 ang z.1 := contDiffAt_ang (len_pos.mp hx.1)
  est
  exact (M.Y_pos hx).ne'

lemma reg_B : CAt 2 M.B z := by
  have hr : CAt 2 (fun z : Phase 3 => len z.1) z :=
    (contDiffAt_len (len_pos.mp hx.1)).comp z contDiffAt_fst
  have hz := M.reg_Z hx hp
  unfold B R
  have hw := M.regW hx
  have he := M.reg_e hx.2 hp
  have hf := M.regf hx
  est

lemma stroke_level (w : Phase 3) (hw : ang z.1 ⬝ᵥ w.1 = 0) :
    M.Y' (len z.1) * omega w (M.stroke z) =
      -M.d * (ang z.1 ⬝ᵥ w.2 + fderiv ℝ ang z.1 w.1 ⬝ᵥ z.2) := by
  have hn := len_pos.mp hx.1
  have hz := Moves.id z w
  have hr := (hz.fst.len_ang hn).change rfl hw
  have hf := (hr.along ((M.regf hx).differentiableAt (by decide))).change rfl
    (ContinuousLinearMap.map_zero _)
  have hy := (hr.along ((M.regY' hx).differentiableAt (by decide))).change rfl
    (ContinuousLinearMap.map_zero _)
  have he := Moves.of_diff (v := w) ((M.reg_e hx.2 hp).differentiableAt (by decide))
  have hd := (hz.fst.ang hn).dot hz.snd
  have h := (hf.mul he).sub (((Moves.const _ _ M.d).mul hd).div hy (M.Y_pos hx).ne')
  rw [M.stroke_form, show fderiv ℝ M.Z z w = _ from h.velocity]
  price +defeq +ideal only [M.Y_pos hx]

omit hx hp in
lemma unique_phase : UniqueDiffOn ℝ ((ball 1 ×ˢ univ) : Set (Phase 3)) := by
  have h := Convex.prod (ball_convex 1) (convex_univ (E := X 3) (𝕜 := ℝ))
  apply uniqueDiffOn_convex h
  rw [interior_prod_eq, ball_interior, interior_univ]
  exact ⟨(0, 0), show len (0 : X 3) < 1 by simp, trivial⟩

omit hx hp in
private lemma phase_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Phase 3 → E} {y y' a b} {w : Phase 3}
    (hf : Moves f z w y a) (hg : Moves g z w y' b)
    (hx : len z.1 ≤ 1) (hp : z.2 ≠ 0)
    (h : ∀ᶠ q in 𝓝 z, len q.1 ≤ 1 → q.2 ≠ 0 → f q = g q) : a = b := by
  rw [← hf.velocity, ← hg.velocity]
  congr 1
  apply (unique_phase z ⟨hx, trivial⟩).eq hf.diff.hasFDerivAt.hasFDerivWithinAt
  apply hg.diff.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq _ (h.self_of_nhds hx hp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (h.and (continuous_snd.continuousAt.eventually_ne hp))]
    with q hq h using h.1 hq.1 h.2

/-- Differential of the Hamiltonian, even at the rim (away from center). -/
lemma d_constraint (w) :
    M.B z * fderiv ℝ M.e z w =
      J z ⬝ᵥ fderiv ℝ J z w - M.R z * omega w (M.stroke z) +
      deriv M.V (M.Y (len z.1)) * M.Y' (len z.1) * (ang z.1 ⬝ᵥ w.1) *
        M.Z z ^ 2 / 2 := by
  have j := Moves.of_diff (v := w) ((regJ z).differentiableAt (by decide))
  have e := Moves.of_diff (v := w) ((M.reg_e hx.2 hp).differentiableAt (by decide))
  have d := Moves.of_diff (v := w) ((M.reg_Z hx hp).differentiableAt (by decide))
  have p := ((Moves.id z w).fst.len_ang (len_pos.mp hx.1)).deriv_real (M.derW hx)
  have c := ((j.dot j).sub (((Moves.const _ _ 2).mul e).mul d)).add (p.mul (d.mul d))
  have h₂ := phase_eq c (.const _ _ 0) hx.2 hp (by
    filter_upwards [continuous_fst.continuousAt.eventually_ne (len_pos.mp hx.1)]
      with q hn hx hp
    exact (sq (M.Z q) ▸ M.constraint ⟨len_pos.mpr hn, hx⟩ hp))
  rw [dotProduct_comm (fderiv ℝ J z w)] at h₂
  rw [M.stroke_form, B, R]
  price +defeq only [h₂]

lemma stroke_spin (a) : omega (spin a z) (M.stroke z) = 0 := by
  have hw : ang z.1 ⬝ᵥ (spin a z).1 = 0 := ang_cross ..
  have hg : fderiv ℝ ang z.1 (spin a z).1 = a ⨯₃ ang z.1 :=
    rot_der (len_pos.mp hx.1) a
  have hk : ang z.1 ⬝ᵥ (spin a z).2 + (a ⨯₃ ang z.1) ⬝ᵥ z.2 = 0 := by
    change ang z.1 ⬝ᵥ (a ⨯₃ z.2) + _ = _
    rw [← triple_product_permutation z.2, ← cross_anticomm a (ang z.1),
      dotProduct_neg, dotProduct_comm, neg_add_cancel]
  have h := M.stroke_level hx hp (spin a z) hw
  rw [hg, hk, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (M.Y_pos hx).ne'

lemma stroke_ang : fderiv ℝ J z (M.stroke z) = 0 := by
  apply dot_ext
  intro a
  rw [dJ_omega, omega_flip, M.stroke_spin hx hp, dotProduct_zero, neg_zero]

lemma stroke_rad :
    M.Y' (len z.1) * (ang z.1 ⬝ᵥ (M.stroke z).1) = -M.d := by
  simpa only [omega, taut, dotProduct_zero, sub_zero, ContinuousLinearMap.map_zero,
    zero_dotProduct, ang_unit hx, add_zero, mul_one] using
    M.stroke_level hx hp (0, ang z.1) (dotProduct_zero ..)

lemma invariant (a) : fderiv ℝ M.e z (spin a z) = 0 := by
  have hw : ang z.1 ⬝ᵥ (spin a z).1 = 0 := ang_cross ..
  apply mul_left_cancel₀ (M.B_pos hx hp).ne'
  rw [M.d_constraint hx hp, hw, dJ_spin, dot_cross_self, M.stroke_spin hx hp]
  price only

lemma Z_rhs :
    fderiv ℝ M.Z z (M.rhs₀ z) =
      M.d * deriv M.V (M.Y (len z.1)) * M.Z z ^ 2 / (2 * M.B z) := by
  have h := M.d_constraint hx hp (M.stroke z)
  have o : omega (M.stroke z) (M.stroke z) = 0 := sub_self _
  rw [M.stroke_ang hx hp, dotProduct_zero, o, mul_zero, sub_zero, zero_add,
    mul_assoc _ (M.Y' _), M.stroke_rad hx hp, ← omega_hamil, omega_flip, M.stroke_form,
    d_hamil_self] at h
  unfold rhs₀
  price +ideal only [h, M.B_pos hx hp]

end deriv

lemma J_rhs (hx : len z.1 ≤ 1) (hp : z.2 ≠ 0) :
    fderiv ℝ J z (M.rhs₀ z) = 0 := by
  by_cases hc : z.1 = 0
  · rw [dJ, hc, LinearMap.map_zero, LinearMap.zero_apply, zero_add, (M.center hc hp).1, ang,
      map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  apply dot_ext
  intro a
  rw [dJ_omega, omega_flip, rhs₀, omega_hamil,
    (M.invariant ⟨len_pos.mpr hc, hx⟩ hp a), dotProduct_zero, neg_zero]

lemma pole_rhs (hi : len z.1 = 0.25) (hp : z.2 ≠ 0) (he : M.e z = 0) :
    M.rhs₀ z = (0, (M.s.sign * M.κ) • z.2) := by
  have hx : len z.1 ∈ Ioc 0 1 := hi ▸ hrad
  obtain ⟨hb, hg⟩ := M.generator hx hp hi he
  have hj : J z = 0 := len_eq_zero.mp (by
    price only [M.constraint_Z hx hp, M.horiz_R hi, he])
  apply omega_ext
  intro w
  rw [rhs₀, omega_hamil]
  change fderiv ℝ M.e z w = w.2 ⬝ᵥ 0 - ((M.s.sign * M.κ) • z.2) ⬝ᵥ w.1
  rw [hg, smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_zero]
  have h := M.d_constraint hx hp w
  rw [hb, hj, zero_dotProduct, M.horiz_R hi, he, zero_mul, hi, M.Y_zero, M.κ_eq] at h
  simp only [M.sign, smul_eq_mul]
  apply mul_left_cancel₀ ((M.B_pos hx hp).trans_eq hb).ne'
  rcases M.d_cases with e | e <;> rw [e] <;> price +defeq only [h]

abbrev ray := flow M.G 0

abbrev Seg (s t z) := Segment M.G s t z (tube 1)

lemma self (u z) : M.ray u u z = z := flow_self

lemma generator_ray (hi : len z.1 = 0.25) (hp : z.2 ≠ 0) (he : M.e z = 0) (u t) :
    M.ray u t z = dil (Real.exp (M.s.sign * M.κ * (t - u))) z := by
  let c := M.s.sign * M.κ
  let p (t : ℝ) := dil (Real.exp (c * (t - u))) z
  have hy : len z.1 ≤ 1 := by price only [hi]
  have h0 : p u = z := by simp [p, dil_one]
  have hg (t) : Ray.Good M.G 0 t (p t) := (M.rayGood hy hp t).to_dil (Real.exp_pos _)
  have sol : Sol M.G 0 p (uIcc u t) := by
    refine ⟨fun t _ => hg t, fun t _ => HasDerivAt.hasDerivWithinAt ?_⟩
    have he' : M.e (p t) = 0 := by
      unfold p
      rw [M.e_dil (Real.exp_pos _).le, he, mul_zero]
    rw [M.rhs_eq, M.pole_rhs (z := p t) hi (hg t).snd_ne he']
    apply HasDerivAt.prodMk (hasDerivAt_const t z.1)
    have d := (((hasDerivAt_id' t).sub_const u).const_mul c).exp.smul_const z.2
    rw [mul_one, mul_comm _ c, mul_smul] at d
    exact d
  change _ = p t
  exact h0 ▸ sol.flow_eq

lemma pole_ray {θ} (hθ : θ ∈ shell 3) (u t) :
    M.ray u t (M.pole θ) = dil (Real.exp (M.s.sign * M.κ * (t - u))) (M.pole θ) :=
  M.generator_ray (M.pole_r hθ) (M.pole_ne hθ) (M.pole_e hθ) u t

lemma hor_ray (u t : ℝ) {θ} (hθ : θ ≠ 0) :
    M.ray u t (horLift M.s sphereH u θ) =
      dil (Real.exp (M.s.sign * M.κ * (t - u))) (horLift M.s sphereH t θ) := by
  rw [M.lift u hθ, M.lift t hθ]
  exact M.pole_ray (ang_mem hθ) _ _

lemma hor_flow (u t : ℝ) {θ} (hθ : θ ≠ 0) :
    horFlow M.s M.G sphereH u t θ = ang θ := by
  change ang (M.ray u t _).1 = _
  rw [M.hor_ray _ _ hθ, M.lift t hθ]
  exact M.pole_ang (ang_mem hθ)

lemma hor_factor (u t : ℝ) {θ} (hθ : θ ≠ 0) :
    factor M.G u t (horLift M.s sphereH u θ) =
      Real.exp (M.s.sign * M.κ * (t - u)) := by
  unfold factor
  change freq (M.ray u t _) / _ = _
  rw [M.hor_ray _ _ hθ, M.lift t hθ, M.lift u hθ, freq_dil (Real.exp_pos _).le,
    M.pole_freq (ang_mem hθ), mul_one, div_one]

namespace Seg
variable {M} {u t : ℝ} (h : M.Seg u t z)
include h

lemma sub {s} (hs : s ∈ uIcc u t) : M.Seg u s z := h.mono hs

lemma ball : len (M.ray u t z).1 ≤ 1 := h.mem

lemma ne : (M.ray u t z).2 ≠ 0 := h.flows.good.snd_ne

lemma reg : CAt 2 (fun q => M.ray q.1 q.2.1 q.2.2) (u, t, z) :=
  h.reg_of (fun x hx => (M.h.good.good M.s x hx).1.of_le (by decide))

lemma smooth : CAt 2 (M.ray u t) z :=
  h.reg.right.right

lemma der : HasDerivAt (fun t => M.ray u t z) (M.rhs₀ (M.ray u t z)) t := by
  rw [← M.rhs_eq t]; exact h.flows.hasDerivAt

lemma tangent : Moves (fun t => M.ray u t z) t 1 (M.ray u t z) (M.rhs₀ (M.ray u t z)) :=
  Moves.of_deriv h.der

end Seg

lemma const_end {a b : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (h : ∀ t ∈ uIcc a b, HasDerivAt f 0 t) : f b = f a := by
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using
    (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun t ht => (h t ht).hasDerivWithinAt) (fun _ _ => norm_zero.le)
      left_mem_uIcc right_mem_uIcc

namespace Seg
variable {M} {u t : ℝ} (h : M.Seg u t z)
include h

lemma energy : M.e (M.ray u t z) = M.e z := by
  apply Eq.trans _ (congrArg M.e (M.self u z))
  apply const_end (f := fun t => M.e (M.ray u t z))
  intro s hs
  have hs := h.sub hs
  have hd := (M.reg_e hs.ball hs.ne).differentiableAt (by decide)
  exact ((hs.tangent.along hd).change rfl (d_hamil_self ..)).to_deriv

lemma angular : J (M.ray u t z) = J z := by
  apply Eq.trans _ (congrArg J (M.self u z))
  apply const_end (f := fun t => J (M.ray u t z))
  intro s hs
  have hs := h.sub hs
  exact ((hs.tangent.along ((regJ _).differentiableAt (by decide))).change rfl
    (M.J_rhs hs.ball hs.ne)).to_deriv

lemma Z_der (hx : 0 < len (M.ray u t z).1) :
    HasDerivAt (fun s => M.Z (M.ray u s z))
      (M.d * deriv M.V (M.Y (len (M.ray u t z).1)) * M.Z (M.ray u t z) ^ 2 /
        (2 * M.B (M.ray u t z))) t :=
  ((h.tangent.along ((M.reg_Z ⟨hx, h.ball⟩ h.ne).differentiableAt (by decide))).change rfl
    (M.Z_rhs ⟨hx, h.ball⟩ h.ne)).to_deriv

lemma y_der (hx : 0 < len (M.ray u t z).1) :
    HasDerivAt (fun s => M.Y (len (M.ray u s z).1))
      (M.d * M.R (M.ray u t z) / M.B (M.ray u t z)) t := by
  have hr := And.intro hx h.ball
  rw [← M.radial_speed hr h.ne]
  have i := h.tangent.fst.along (differentiableAt_len (len_pos.mp hx))
  exact (i.deriv_real (M.derY hr)).to_deriv

lemma angle_der (hx : 0 < len (M.ray u t z).1) :
    HasDerivAt (fun s => ang (M.ray u s z).1)
      ((M.B (M.ray u t z))⁻¹ • (J z ⨯₃ ang (M.ray u t z).1)) t := by
  rw [← h.angular, ← M.angle_speed ⟨hx, h.ball⟩ h.ne]
  exact (h.tangent.fst.ang (len_pos.mp hx)).to_deriv

end Seg

lemma side : GoodSide 20 M.s M.G := M.h.good.side _

lemma attracted {u t} (hx : len z.1 ≤ 1) (hp : z.2 ≠ 0)
    (hd : 0 ≤ M.s.sign * (t - u)) : M.Seg u t z :=
  M.side.segment (by decide) hp hx hd

namespace Seg
variable {M} {u t : ℝ} (h : M.Seg u t z)
include h

lemma push (w) :
    Moves (M.ray u t) z w (M.ray u t z) (fderiv ℝ (M.ray u t) z w) :=
  Moves.of_diff (v := w) (h.smooth.differentiableAt (by decide))

lemma angular_diff_attract (hd : 0 ≤ M.s.sign * (t - u)) (w) :
    fderiv ℝ J (M.ray u t z) (fderiv ℝ (M.ray u t) z w) = fderiv ℝ J z w := by
  have hi := (h.push w).along ((regJ _).differentiableAt (by decide))
  exact phase_eq hi (.of_diff ((regJ z).differentiableAt (by decide))) h.start h.flows.start.snd_ne
    (.of_forall fun _ hx hp => (M.attracted hx hp hd).angular)

lemma map_spin (hd : 0 ≤ M.s.sign * (t - u)) (a) :
    fderiv ℝ (M.ray u t) z (spin a z) = spin a (M.ray u t z) := by
  apply omega_ext
  intro w
  obtain ⟨w, rfl⟩ := (bijective_of_symplectic h.flows.symplectic).2 w
  apply (h.flows.symplectic w _).trans
  rw [← dJ_omega, ← dJ_omega, h.angular_diff_attract hd]

end Seg

section radial

/-- On a radial ray, signed position along its momentum axis. -/
def axial (z : Phase 3) := z.1 ⬝ᵥ ang z.2

lemma axial_pos (hp : z.2 ≠ 0) (hJ : J z = 0) :
    z.1 = axial z • ang z.2 := by
  rw [axial, dotProduct_comm]
  exact angular_basis hp (by rw [← cross_anticomm, ← J, hJ, neg_zero])
lemma axial_abs (hp : z.2 ≠ 0) (hJ : J z = 0) :
    |axial z| = len z.1 := by
  rw [axial_pos hp hJ, len_smul, len_ang hp, mul_one]

lemma axial_dil {c} (hc : 0 < c) (z) : axial (dil c z) = axial z :=
  congrArg (fun x => z.1 ⬝ᵥ x) (ang_smul hc z.2)

lemma axial_cont (hp : z.2 ≠ 0) : ContinuousAt axial z :=
  ((Moves.id z 0).fst.dot ((Moves.id z 0).snd.ang hp)).diff.continuousAt

namespace Seg
variable {M} {u t : ℝ} (h : M.Seg u t z)
include h

lemma axial_der (hJ : J z = 0) :
    HasDerivAt (fun t => axial (M.ray u t z))
      (M.e z / len (M.ray u t z).2) t := by
  let x := M.ray u t z
  have hg : x.2 ⬝ᵥ (M.rhs₀ x).1 = M.e z :=
    (M.rayGood h.ball h.ne 0).taut_rhs.trans h.energy
  refine ((h.tangent.fst.dot (h.tangent.snd.ang h.ne)).change rfl ?_).to_deriv
  rw [axial_pos h.ne (h.angular.trans hJ), smul_dotProduct, fderiv_ang h.ne,
    dotProduct_smul, dot_tanPart (ang_mem h.ne), smul_zero, smul_zero, zero_add,
    ang, dotProduct_smul, dotProduct_comm, hg, smul_eq_mul]
  price! only

lemma axial_mono (hJ : J z = 0) (he : 0 < M.e z) :
    StrictMonoOn (fun s => axial (M.ray u s z)) (uIcc u t) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun _ hs => ((h.sub hs).axial_der hJ).continuousAt.continuousWithinAt) ?_
  intro s hs
  have g := h.sub (interior_subset hs)
  rw [(g.axial_der hJ).deriv]
  exact div_pos he (len_pos.mpr g.ne)

end Seg

lemma radial_R (hx : len z.1 ∈ Ioc 0 1) (hp : z.2 ≠ 0)
    (hJ : J z = 0) {s : ℝ} (hs : |s| = 1)
    (ha : ang z.1 = s • ang z.2) : M.d * M.R z = s * M.e z := by
  have he : z.2 ⬝ᵥ (M.rhs₀ z).1 = M.e z :=
    (M.rayGood hx.2 hp 0).taut_rhs
  have h := M.radial_speed hx hp
  rw [fderiv_len_ang (len_pos.mp hx.1), ha, smul_dotProduct,
    ang, smul_dotProduct, he, smul_eq_mul, smul_eq_mul,
    mul_left_comm s, ← mul_assoc] at h
  -- Same absolute value (constraint) and sign (velocity pairing).
  have sq : |M.d * M.R z| = |s * M.e z| := by
    rw [abs_mul, abs_mul, M.abs_d, hs, one_mul, one_mul, ← sq_eq_sq_iff_abs_eq_abs,
      M.constraint_R hx hp, hJ, len_zero, zero_pow (by decide), mul_zero, sub_zero]
  suffices ∀ {x y c b : ℝ}, c * y = x / b → 0 < c → 0 < b → |x| = |y| → x = y from
    this h (mul_pos (M.Y_pos hx) (inv_pos.mpr (len_pos.mpr hp))) (M.B_pos hx hp) sq
  intro x y c b he hc hb hxy; price only [he, hc, hb, hxy]

structure Radial (e s : ℝ) (z : Phase 3) : Prop where
  pos : 0 < len z.1
  signed : axial z = len z.1 * s
  angle : ang z.1 = s • ang z.2
  velocity : M.d * M.R z = s * e

lemma center_J (hc : z.1 = 0) : J z = 0 := by
  rw [J, hc, LinearMap.map_zero]; rfl

/-- For a ray meeting the center, `s` labels the leg (+1 future, −1 past).
The signed radius is axial, and y velocity is `s * energy / B`. -/
lemma Seg.radial {M : Model} {u t} (h : M.Seg u t z)
    (hc : z.1 = 0) {s : ℝ} (hs : |s| = 1) (ht : 0 < s * (t - u)) :
    M.Radial (len z.2) s (M.ray u t z) := by
  have hp := h.flows.start.snd_ne
  have he := (M.center hc hp).2
  have j := center_J hc
  have ha : 0 < s * axial (M.ray u t z) := by
    have hm := h.axial_mono j (he.symm ▸ len_pos.mpr hp)
    have hu : axial (M.ray u u z) = 0 := by rw [M.self, axial, hc, zero_dotProduct]
    rcases lt_or_ge u t with hl | hl
    · price only [hm left_mem_uIcc right_mem_uIcc hl, ht, hu, hl]
    · have hl' : t < u := by price only [ht, hl]
      price only [hm right_mem_uIcc left_mem_uIcc hl', ht, hu, hl']
  have jj := h.angular.trans j
  have hr : 0 < len (M.ray u t z).1 := by price only [axial_abs h.ne jj, ha]
  have signed : axial (M.ray u t z) = len (M.ray u t z).1 * s :=
    by price only [axial_abs h.ne jj, ha, hs]
  have n : ang (M.ray u t z).1 = s • ang (M.ray u t z).2 := by
    apply smul_right_injective _ hr.ne'
    dsimp only
    rw [len_smul_ang, smul_smul]
    rw [← signed]; exact axial_pos h.ne jj
  refine ⟨hr, signed, n, ?_⟩
  rw [M.radial_R ⟨hr, h.ball⟩ h.ne jj hs n, h.energy, he]

end radial

section trapping

/-!
## No other trapped rays

Use the compact projective trapped set and three extrema: radius,
signed axial coordinate on radial rays, and finally energy/Z on all rays.
-/

def stay (t : ℝ) := {z | freq z = 1 ∧ M.Seg 0 t z}

def trapped := ⋂ t, M.stay t

lemma stay_mono {t u} (hle : M.d * t ≤ M.d * u) : M.stay u ⊆ M.stay t := by
  rintro z ⟨hz, h⟩
  refine ⟨hz, ?_⟩
  rcases le_total (M.d * t) 0 with ht | ht
  · exact M.attracted h.start h.flows.start.snd_ne (by price only [M.sign, ht])
  · apply h.sub
    change t ∈ Icc (min 0 u) (max 0 u)
    price only [M.d_cases, hle, ht]

lemma stay_late {t} (ht : 0 ≤ M.d * t) : IsCompact (M.stay t) := by
  let S : Set (Phase 3) := ball 1 ×ˢ shell 3
  have seg {z} (hz : z ∈ S) : M.Seg t 0 z :=
    M.attracted hz.1 (ne_zero_of_mem_shell hz.2) (by price only [ht, M.sign])
  have he : M.stay t = dflow M.G t 0 '' S := by
    ext z
    constructor
    · rintro ⟨hf, h⟩
      exact ⟨dflow M.G 0 t z, ⟨h.mem, h.flows.freq_dflow⟩, h.flows.dflow_symm.trans (dir_of_freq hf)⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(seg hw).flows.freq_dflow, (seg hw).dsymm⟩
  rw [he]
  apply ((ball_compact _).prod (isCompact_shell _)).image_of_continuousOn
  intro z hz
  have hc := (seg hz).flows.dreg.continuousAt.comp (f := fun z => (t, 0, z))
    (by fun_prop)
  exact hc.continuousWithinAt

lemma stay_compact (t) : IsCompact (M.stay t) := by
  rcases le_total 0 (M.d * t) with h | h
  · exact M.stay_late h
  have he : M.stay t = ball 1 ×ˢ shell 3 := by
    ext z
    exact ⟨fun h => ⟨h.2.start, h.1⟩,
      fun hz => ⟨hz.2, M.attracted hz.1 (ne_zero_of_mem_shell hz.2) (by price only [M.sign, h])⟩⟩
  rw [he]
  exact (ball_compact _).prod (isCompact_shell _)

lemma trapped_compact : IsCompact M.trapped :=
  (M.stay_compact 0).of_isClosed_subset
    (isClosed_iInter fun t => (M.stay_compact t).isClosed) (iInter_subset M.stay 0)

variable {M}

lemma past {u t} (h : M.Seg u t z) : M.Seg 0 (t - u) z :=
  ((M.h.periodic M.s u).segment 1).mp
    (by rw [zero_add, sub_add_cancel]; exact h)

lemma trap_at (hz : z ∈ M.trapped) (t) : M.Seg 0 t z := (mem_iInter.mp hz t).2

lemma trap_unit (hz : z ∈ M.trapped) : freq z = 1 := (mem_iInter.mp hz 0).1

lemma trap_hp (hz : z ∈ M.trapped) : z.2 ≠ 0 := (trap_at hz 0).flows.start.snd_ne

lemma trap_hx (hz : z ∈ M.trapped) : len z.1 ≤ 1 := (trap_at hz 0).start

lemma trap_dir (hz : z ∈ M.trapped) (t) : dir (M.ray 0 t z) ∈ M.trapped := by
  refine mem_iInter.mpr fun u => ⟨(trap_at hz t).flows.freq_dflow, ?_⟩
  have h := past ((trap_at hz t).dchange (trap_at hz (u + t)))
  rwa [add_sub_cancel_right] at h

lemma trap_inside (hz : z ∈ M.trapped) : len z.1 ≤ 0.25 := by
  obtain ⟨w, hw, hmax⟩ := M.trapped_compact.exists_isMaxOn
    (f := fun z => len z.1) ⟨_, hz⟩ (continuous_len.comp continuous_fst).continuousOn
  apply (hmax hz).trans
  by_contra! hr
  change 0.25 < len w.1 at hr
  have hx : len w.1 ∈ Ioc 0 1 := ⟨hrad.1.trans hr, trap_hx hw⟩
  have hm : IsLocalMax (fun t => len (M.ray 0 t w).1) 0 :=
    Eventually.of_forall fun t => by
      dsimp only
      rw [M.self]
      change len (dir (M.ray 0 t w)).1 ≤ _
      exact hmax (trap_dir hw t)
  have hd := (trap_at hw 0).tangent
  rw [M.self] at hd
  have e := hm.hasDerivAt_eq_zero (hd.fst.len_ang (len_pos.mp hx.1)).to_deriv
  have h := M.slope hx (M.null hx.2 (trap_hp hw)).le rfl
  unfold T at h
  change _ ≤ _ * (_ * (ang w.1 ⬝ᵥ (M.rhs₀ w).1)) at h
  rw [e, mul_zero, mul_zero] at h
  price only [h, M.W_neg hx hr]

lemma trap_pole_of_zero (hz : z ∈ M.trapped) (he : M.e z = 0) :
    ∃ θ ∈ shell 3, z = M.pole θ := by
  have hp := trap_hp hz
  have hn : z.1 ≠ 0 := fun hc => by price only [he, (M.center hc hp).2, len_pos.mpr hp]
  have hx : len z.1 ∈ Ioc 0 1 := ⟨len_pos.mpr hn, trap_hx hz⟩
  rcases (trap_inside hz).eq_or_lt with hi | hi
  · exact ⟨_, ang_mem hn, (dir_of_freq (trap_unit hz)).symm.trans
      (M.generator_pole hi hp he).2⟩
  · exact False.elim ((M.e_pos hx hp hi).ne' he)

lemma axial_pole {θ} (hθ : θ ∈ shell 3) :
    M.d * axial (M.pole θ) = -0.25 := by
  unfold axial pole
  dsimp only
  rw [ang_of_mem (M.sign_unit hθ), smul_dotProduct, dotProduct_smul, dot_of_mem_shell hθ,
    smul_eq_mul, smul_eq_mul]
  price +ideal only [M.sign, M.dsq]

lemma radial_max (hz : z ∈ M.trapped) (hj : J z = 0)
    (hm : IsMaxOn (fun z => M.d * axial z) (M.trapped ∩ {z | J z = 0}) z) :
    M.e z = 0 := by
  have h : IsLocalMax (fun t => M.d * axial (M.ray 0 t z)) 0 := by
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [M.self]
    have hs := trap_at hz t
    have ht : J (dir (M.ray 0 t z)) = 0 := by rw [dir, J_dil, hs.angular, hj, smul_zero]
    have he := hm ⟨trap_dir hz t, ht⟩
    change M.d * axial _ ≤ M.d * axial z at he
    have hf : 0 < freq (M.ray 0 t z) := hs.flows.freq_pos
    rwa [dir, axial_dil (inv_pos.mpr hf)] at he
  have hd := h.hasDerivAt_eq_zero (((trap_at hz 0).axial_der hj).const_mul _)
  rw [M.self] at hd
  price only [hd, M.abs_d, len_pos.mpr (trap_hp hz)]

lemma radial_zero (hz : z ∈ M.trapped) (hj : J z = 0) : M.e z = 0 := by
  let S := M.trapped ∩ {z | J z = 0}
  have hc : IsCompact S :=
    M.trapped_compact.inter_right (isClosed_eq
      (continuous_iff_continuousAt.mpr fun _ => (regJ _).continuousAt) continuous_const)
  obtain ⟨w, hw, hm⟩ := hc.exists_isMaxOn (f := fun z => M.d * axial z)
    ⟨_, hz, hj⟩ (fun _ h => (continuousAt_const.mul
      (axial_cont (trap_hp h.1))).continuousWithinAt)
  obtain ⟨θ, hθ, he⟩ := trap_pole_of_zero hw.1 (radial_max hw.1 hw.2 hm)
  have hb : M.d * axial w ≤ M.d * axial z := by
    rw [he, axial_pole hθ]
    price only [trap_inside hz, axial_abs (trap_hp hz) hj, M.d_cases]
  apply radial_max hz hj
  exact fun _ h => (hm h).trans hb

lemma trap_r (hz : z ∈ M.trapped) : len z.1 ∈ Ioc 0 1 := by
  refine ⟨len_pos.mpr (fun hc => ?_), trap_hx hz⟩
  price only [radial_zero hz (center_J hc), (M.center hc (trap_hp hz)).2,
    len_pos.mpr (trap_hp hz)]

lemma trap_Z (hz : z ∈ M.trapped) : 0 < M.Z z := by
  rcases (M.Z_nonneg (trap_r hz) (trap_hp hz)).eq_or_lt with h | h
  · have o := M.outgoing (trap_r hz) (trap_hp hz) h.symm
    exact False.elim (o.2.2.ne' (radial_zero hz o.1))
  exact h

lemma ratio_max (hz : z ∈ M.trapped) (hm : IsMaxOn (fun z => M.e z / M.Z z) M.trapped z) :
    M.e z = 0 := by
  have h : IsLocalMax (fun t => M.e z / M.Z (M.ray 0 t z)) 0 := by
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [M.self]
    have hs := trap_at hz t
    have hf : 0 < (freq (M.ray 0 t z))⁻¹ := inv_pos.mpr hs.flows.freq_pos
    have he := hm (trap_dir hz t)
    change M.e _ / M.Z _ ≤ M.e z / M.Z z at he
    rwa [dir, M.e_dil hf.le, M.Z_dil hf.le, mul_div_mul_left _ _ hf.ne', hs.energy] at he
  have hx := trap_r hz
  have hg := trap_Z hz
  have hd := (trap_at hz 0).Z_der (by rw [M.self]; exact hx.1)
  have he := h.hasDerivAt_eq_zero ((hasDerivAt_const (0 : ℝ) (M.e z)).div hd (by
    rw [M.self]
    exact hg.ne'))
  rw [M.self, zero_mul] at he
  have hdv := M.dec (M.Y_le hx (trap_inside hz))
  price only [he, hg, M.B_pos hx (trap_hp hz), hdv, M.abs_d]

lemma trap_pole (hz : z ∈ M.trapped) : ∃ θ ∈ shell 3, z = M.pole θ := by
  have hc : ContinuousOn (fun z => M.e z / M.Z z) M.trapped :=
    fun z h => ((M.reg_e (trap_hx h) (trap_hp h)).continuousAt.div
      (M.reg_Z (trap_r h) (trap_hp h)).continuousAt (trap_Z h).ne').continuousWithinAt
  obtain ⟨w, hw, hm⟩ := M.trapped_compact.exists_isMaxOn ⟨_, hz⟩ hc
  have he : M.e z / M.Z z ≤ M.e w / M.Z w := hm hz
  rw [ratio_max hw hm, zero_div, div_le_iff₀ (trap_Z hz), zero_mul] at he
  exact trap_pole_of_zero hz (le_antisymm he
    (M.e_nonneg (trap_r hz) (trap_hp hz) (trap_inside hz)))

variable (M)

theorem attracts : Attracts M.s M.G sphereH := by
  intro ε hε
  let V := ⋃ θ ∈ shell 3, Metric.ball (M.pole θ) ε
  have ho : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hem : M.stay 0 ∩ Vᶜ ∩ ⋂ t, M.stay t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨⟨_, hz⟩, hg⟩
    obtain ⟨θ, hθ, rfl⟩ := trap_pole (M := M) hg
    exact hz (mem_iUnion₂.mpr ⟨θ, hθ, Metric.mem_ball_self hε⟩)
  have hd : Directed (fun x y => x ⊇ y) M.stay := by
    intro u t
    rcases le_total (M.d * u) (M.d * t) with h | h
    · exact ⟨_, M.stay_mono h, Subset.rfl⟩
    exact ⟨_, Subset.rfl, M.stay_mono h⟩
  obtain ⟨p, hp⟩ := ((M.stay_compact 0).inter_right ho.isClosed_compl).elim_directed_family_closed
    M.stay (fun t => (M.stay_compact t).isClosed) (disjoint_iff_inter_eq_empty.mpr hem) hd
  refine ⟨max 1 (M.d * p), by price, ?_⟩
  intro a b w ht hs
  have hj : dflow M.G a b w ∈ M.stay (a - b) :=
    ⟨hs.flows.freq_dflow, past (M := M) hs.dsymm⟩
  have h0 : M.d * 0 ≤ M.d * (a - b) := by rw [M.sign] at ht; price only [ht]
  have h1 : M.d * p ≤ M.d * (a - b) := by rw [M.sign] at ht; price only [ht]
  have hv : dflow M.G a b w ∈ V := by
    by_contra hn
    exact disjoint_left.mp hp ⟨M.stay_mono h0 hj, hn⟩ (M.stay_mono h1 hj)
  obtain ⟨θ, hθ, h⟩ := mem_iUnion₂.mp hv
  refine ⟨θ, hθ, ?_⟩
  rw [M.lift b (ne_zero_of_mem_shell hθ), ang_of_mem hθ]
  exact h

end trapping

theorem growth {μ} (hμ : 0 < μ) : HorGrowth M.s M.G sphereH μ := by
  have hc : ContinuousOn (fderiv ℝ ang) (shell 3) := fun θ hθ =>
    ((contDiffAt_ang (k := 1) (ne_zero_of_mem_shell hθ)).continuousAt_fderiv
      (by decide)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_shell 3).exists_bound_of_continuousOn hc
  refine ⟨0, hμ, max 1 C, by price, fun t u θ hθ => ?_⟩
  have he : horFlow M.s M.G sphereH t u =ᶠ[𝓝 θ] ang := by
    filter_upwards [eventually_ne_nhds (ne_zero_of_mem_shell hθ)] with x hx
    exact M.hor_flow t u hx
  rw [he.fderiv_eq, zero_mul, Real.exp_zero, mul_one]
  exact le_max_of_le_right (hC θ hθ)

theorem gain {r} (hr : r < M.κ) : HorGain M.s M.G sphereH r := by
  refine ⟨_, hr, 0, fun a b hb θ hθ => ?_⟩
  rw [M.hor_factor _ _ (ne_zero_of_mem_shell hθ), Real.log_exp, sub_zero]
  have e := abs_of_nonneg hb
  rw [abs_mul, M.sign, abs_neg, M.abs_d, one_mul] at e
  rw [e, M.sign]
  price only

theorem attractor (k) : IsAttractor k M.s M.G sphereH where
  good := (M.h.good.of_le (by decide)).side _
  horizon := M.horizon _
  period := ⟨1, one_pos, M.h.periodic _ _, fun _ => rfl⟩
  attracts := M.attracts
  bunched := by
    let μ := M.κ / (bunch k + 1)
    have hb : 0 < bunch k + 1 := by unfold bunch; positivity
    have hp : 0 < μ := div_pos M.rate_pos hb
    refine ⟨μ, hp, M.growth hp, M.gain ?_⟩
    price only [hp, show μ * (bunch k + 1) = M.κ from div_mul_cancel₀ _ hb.ne']

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Model
