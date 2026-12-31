module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Sound
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Slant
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Station
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.MatrixJet

/-!
# The second pan

The second tour, through any piece at or after F.

* Pulling back signals.
* Shear test for passive pose.
* Lens adjustment.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.VV
open Hyperfinite hiding Ang
open Set Cadence BufferedCylinder LaunchDepth WindingPlacement LaunchLabels LaunchLabels.Address VR
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

@[expose] public section
section
variable [Scale]

/-- Rotor acting on footage points. -/
def Rotor.pan (z : Rotor) (x : Pt) : Pt :=
  (x.1, z.send x.2.1, x.2.2)

variable [k : Params]

abbrev width := (κ 0.981)⁻¹
abbrev crawl := (κ 0.982)⁻¹
abbrev fee := bill 799.1

variable [Day] [Act] [Address]

structure SecondTourBounds (d H : ℝ) (z : Rotor) (s : Screen) (Ω : Set AsymptoticVector3) : Prop where
  billd : bill 811 ≤ d
  dmax : d ≤ bill 871
  pays : Run.second.pays H
  bearing : Bearing .second d H z
  stays : BijOn z.send Ω Ω
  sub : Ω ⊆ disk
  patch : Patch s Ω
  tight {p} : p ∈ Ω → VR.tight s p → p ∈ active

namespace SecondTourBounds
variable {d H z s Ω} (a : SecondTourBounds d H z s Ω)
include a

theorem pos : 0 < d := (Real.exp_pos _).trans_le a.billd

theorem hpos : 0 < H := (Real.exp_pos _).trans_le a.pays.1

theorem hmax : H ≤ κ 0.979 := a.pays.2

section
variable [Separated k]

theorem fits_h : width ≤ H⁻¹ := by trop [a.hpos, a.hmax]

variable [Hall] [Encore] [GridOK] [AddressOK]

theorem cap_map {p} (hp : p ∈ disk) :
    PositiveOrderJetBound (window width rough⁻¹) z.send p (window width (flashRate d)⁻¹) := by
  refine a.bearing.maps hp (inv_nonneg.mpr (Real.exp_pos _).le)
    (inv_nonneg.mpr (Real.exp_pos _).le) (by trop []) ?_
    a.fits_h ?_ ?_ ?_ ?_ ?_
  · unfold flashRate
    trop [a.pos, a.dmax]
  · change _ ≤ (fee * (R₂ 0) ^ 2)⁻¹
    rw [GridOK.top₂]
    trop []
  · change _ ≤ (fee * d ^ 2)⁻¹
    trop [a.pos, a.dmax]
  · change _ * (fee * d) ≤ _
    trop [a.dmax, a.pos]
  · change fee / _ ≤ _; trop [a.billd]
  · change fee / _ ≤ _; unfold flashRate; trop [a.billd]

end

variable {I : Set 𝓡}

theorem maps : MapsTo z.pan (scope I Ω) (scope I Ω) :=
  fun _ hx => ⟨hx.1, a.stays.mapsTo hx.2.1, trivial⟩

theorem reg : RegularOn z.pan (scope I Ω) :=
  RegularOn.id.fst.prod ((a.bearing.place.reg.comp RegularOn.id.snd.fst
    (fun _ hx => a.sub hx.2.1)).prod RegularOn.id.snd.snd)

variable {p : AsymptoticVector3} {x : Pt}

theorem holds (hp : p ∈ Ω) (u : p ∈ active) : z.send p = p :=
  a.bearing.holds ⟨a.sub hp, u⟩

theorem still (hx : x.2.1 ∈ Ω) (u : x.2.1 ∈ active) : z.pan x = x := by
  rw [Rotor.pan, a.holds hx u]

theorem passive : MapsTo z.send (Ω \ active) (Ω \ active) := by
  intro p hp
  have t := a.stays.mapsTo hp.1
  refine ⟨t, fun e => hp.2 ?_⟩
  rwa [a.stays.injOn t hp.1 (a.holds t e)] at e

theorem dark (hp : p ∈ Ω \ active) : -0.9 < s.A p :=
  lt_of_not_ge fun e => hp.2 (a.tight hp.1 (.inl (e.trans (by norm_num))))

theorem air_zone (o : IsOpen I) (hx : x ∈ scope I (Ω \ active)) :
    ∀ᶠ y in 𝓝 x, y ∈ scope I Ω ∧ -0.9 < s.A y.2.1 := by
  exact a.patch.screen.hush_near (scope_open o a.patch.isOpen)
    ⟨hx.1, hx.2.1.1, trivial⟩ (a.dark hx.2.1)

/-- Comparing the rotor to pure horizontal translation. -/
theorem speck (hp : p ∈ Ω) :
    ‖z.send p - shift z.bias p‖ ≤ fee / d ^ 2 ∧ ‖z.send p 2 - p 2‖ ≤ fee / d ^ 4 := by
  have e := (a.bearing.err (a.sub hp)).norm
  have h : ‖z.send p 2 - p 2‖ ≤ fee / d ^ 4 := (a.bearing.hop (a.sub hp)).norm
  refine ⟨?_, h⟩
  rw [shift, ← sub_sub, norm_asymptoticVector3, map_sub, hor_mk3, Pi.sub_apply, mk3_two, sub_zero]
  refine max_le e (h.trans ?_)
  have one : 1 ≤ d := (Real.one_le_exp (k.B_pos _).le).trans a.billd
  trop [one]

/-- Estimates at a horizontal increment. -/
theorem gain (hp : p ∈ Ω) {q} (hq : q ∈ Ω) (flat : q 2 = p 2) :
    ‖z.send q - z.send p - (q-p)‖ ≤ fee / d ^ 2 ∧
      ‖z.send q 2 - z.send p 2‖ ≤ fee / d ^ 4 := by
  obtain ⟨e, h⟩ := a.speck hp
  obtain ⟨e', h'⟩ := a.speck hq
  constructor
  · have eq : shift z.bias q - shift z.bias p = q - p := by
      rw [shift, shift, flat, add_sub_add_right_eq_sub]
    rw [← eq, sub_sub_sub_comm]
    exact um_sub e' e
  · rw [← sub_sub_sub_cancel_right _ _ (p 2)]
    rw [flat] at h'
    exact um_sub h' h

section
variable [Separated k] [Hall] [Encore] [GridOK] [AddressOK]

open ContinuousLinearMap in
theorem pan_map (hx : x.2.1 ∈ Ω) (r) :
    PositiveOrderJetBound (cap s r rough x.2.1) z.pan x (air r (flashRate d)) := by
  have i := PositiveOrderJetBound.refl x (cap_zero (r := r) (v := rough) s x.2.1 (Real.exp_pos _).le)
  have g := (a.cap_map (a.sub hx)).comp (x := x) (f := lab)
    (i.clm lab fun _ hv => ⟨hv.2.1, hv.2.2.1⟩) (fun _ hv _ hw => window_add hv hw)
  have t := i.clm (fst 𝓡 _ _) (R := {v | ‖v‖ ≤ Real.exp (-r)}) (fun _ hv => hv.1)
  have b := i.clm ((snd 𝓡 _ _).comp (snd 𝓡 _ _)) (mapsTo_univ ..)
  exact (t.prod (g.prod b)).mono fun _ hv => ⟨hv.1, hv.2.1⟩

end

variable [ArcOK]

theorem local_id (hx : x.2.1 ∈ Ω) (u : x.2.1 ∈ active) :
    ∀ᶠ y in 𝓝 x, z.pan y = y := by
  filter_upwards [lab.continuous.continuousAt.eventually
    (a.bearing.local_id (a.sub hx) u)] with y hy
  exact congrArg (fun p => (y.1, p, y.2.2)) hy

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : Pt → E}

/-- The sharp vertical rate is only used where labels are unchanged. -/
theorem sharp {v} (h : Rates s I {p | p ∈ Ω ∧ VR.tight s p} v f) :
    Rates s I {p | p ∈ Ω ∧ VR.tight s p} v (f ∘ z.pan) := by
  exact h.congr fun _ hx =>
    (a.local_id hx.2.1.1 (a.tight hx.2.1.1 hx.2.1.2)).mono fun _ => congrArg f

variable [Separated k] [Hall] [Encore] [GridOK] [AddressOK]

/-- Passive pullback expenses.

* There is no uncompensated phase loss: on these panels the angles
  are locally irrelevant.
* We do lose vertical rate vs. a single epoch's rate, since we
  pull along errors inherited from potentially much deeper epochs.
  But we have uniform width horizontally; derivative costs from
  vertical displacements are controlled by the single epoch's rate
  (this is why we ask for passive `flashRate`). -/
theorem signal [ModelVectorSpace E E₀] (o : IsOpen I) (g : Signal s I Ω f)
    (h : Rates s I (Ω \ active) (flashRate d) f) :
    Signal s I Ω (f ∘ z.pan) where
  reg := g.reg.comp a.reg a.maps
  rates := by
    obtain ⟨r, b, h⟩ := h
    obtain ⟨r', b', h'⟩ := g.rates
    refine ⟨max r r', max b b', fun x hx => ?_⟩
    by_cases u : x.2.1 ∈ active
    · refine (((h' x hx).mono_set (cap_time (le_max_right ..))).mono
        (le_max_right ..)).congr ?_
      exact (a.local_id hx.2.1 u).mono (fun _ => congrArg f)
    · have y : z.pan x ∈ scope I (Ω \ active) := ⟨hx.1, a.passive ⟨hx.2.1, u⟩, trivial⟩
      have j := air_of_quiet (h _ y) ((a.air_zone o y).mono fun _ hy α =>
        g.quiet hy.1.1 hy.1.2.1 hy.2 α _)
      exact ((j.comp (a.pan_map hx.2.1 r)).mono_set (cap_time (le_max_left ..))).mono
        (le_max_left ..)
  quiet t p ht hp e α β := by
    apply g.quiet ht (a.stays.mapsTo hp)
    by_cases u : p ∈ active
    · rwa [a.holds hp u]
    · exact a.dark (a.passive ⟨hp, u⟩)
  period x hx i := by
    have e := g.period _ (a.maps hx) i
    rcases x with ⟨t, p, β⟩
    simpa only [Function.comp_apply, Rotor.pan, Prod.mk_add_mk, add_zero] using e

end SecondTourBounds

end

/-!
## Shear test at a passive pose

How much does the rotor change the matrix of the pose?
Take the label Jacobian `J` of the rotor, `D = J - 1`.
In pose coordinates the change is `F D F⁻¹`, where `F` is
the label Jacobian of the unrelabelled positioning.
This conjugate need not be small; in particular `D` may have
a large upper right shear entry from depth. But:

* the flash shear test controls the conjugation at low price;
* the conjugated change is stable at high precision.

Thus the relative variation bound survives.

The shear test is relevant when the rotor bias is zero:
even then the upper right entry need not be small, even though
the horizontal derivatives of the displacement are very small.
The bias derivative, on the other hand, costs almost a local depth,
but only needs to be applied to poses also at almost this depth.
-/

variable [Scale] [k : Params]

abbrev calm := κ (-0.001)
abbrev fine := bill 810.5
abbrev high := (bill 799.8)⁻¹

/-- From the passive flash information. -/
structure Frame (F : AsymptoticMatrix3) (R d : ℝ) : Prop where
  jac : F.det = 1
  levels : 1 ≤ R ∧ R ≤ d ∧ bill 811 ≤ d ∧ d ≤ bill 871
  inverse : ‖F⁻¹‖ ≤ fine * R
  horizontal (j : Fin 2) : ‖F *ᵥ asymptoticUnitVec j.castSucc‖ ≤ fine / R
  vertical : ‖F *ᵥ asymptoticUnitVec 2‖ ≤ fine * R ^ 2
  row : ‖axialRow F⁻¹‖ ≤ fine / R ^ 2
  shear (j : Fin 2) : ‖F *ᵥ asymptoticUnitVec j.castSucc‖ * ‖axialRow F⁻¹‖ ≤ bill 799

omit [Scale] [Params] in
theorem hv_induction {P : Fin 3 → Prop}
    (h : ∀ j : Fin 2, P j.castSucc) (v : P 2) (j : Fin 3) : P j := Fin.lastCases v h j

omit [Params] in
theorem le_col (F : AsymptoticMatrix3) (i j) : ‖F i j‖ ≤ ‖F *ᵥ asymptoticUnitVec j‖ := by
  rw [mulVec_asymptoticUnitVec]; exact norm_le_pi_norm (Fᵀ j) i

omit [Params] in
theorem triple_bound {F D B : AsymptoticMatrix3} {a : ℝ} (a0 : 0 ≤ a)
    (h : ∀ i j, ‖F *ᵥ asymptoticUnitVec i‖ * ‖D i j‖ * ‖B j‖ ≤ a) :
    ‖F * D * B‖ ≤ a := by
  refine (Matrix.norm_le_iff a0).mpr (fun i j => ?_)
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg a0
  intro l _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg a0
  intro m _
  rw [norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_col F i m) (norm_nonneg _))
    (norm_le_pi_norm _ j) (norm_nonneg _) (by positivity)).trans (h _ _)

theorem Frame.norm_F {F R d} (g : Frame F R d) : ‖F‖ ≤ fine * R ^ 2 := by
  rw [norm_matrix_le_iff_asymptoticUnitVec]; intro j
  induction j using hv_induction with
  | h j => trop [g.horizontal j, g.levels]
  | v => exact g.vertical

abbrev echo (F J : AsymptoticMatrix3) := F * J * F⁻¹

structure Drum (F J : AsymptoticMatrix3) (R d : ℝ) : Prop where
  frame : Frame F R d
  jac : J.det = 1
  sound : ‖echo F J‖ ≤ bill 799.2

namespace Drum
variable {F J : AsymptoticMatrix3} {R d : ℝ} (h : Drum F J R d)
include h

theorem sent : echo F J * F = F * J := by
  rw [echo, mul_assoc, inv_mul_of_det_one h.frame.jac, mul_one]

variable [Separated k]
attribute [local trop_rule] norm_mulVec_le norm_matMul_le

theorem return_fee : ‖(echo F J)⁻¹‖ ≤ bill 799.3 := by
  refine (norm_inv_matrix_unit ?_ h.sound).trans (by trop [])
  simp [echo, h.frame.jac, h.jac]

theorem position : ‖F * J‖ ≤ bill 872 := by
  rw [← h.sent]
  trop [h.sound, h.frame.norm_F, h.frame.levels]

theorem horizontal (j : Fin 2) : ‖(F * J) *ᵥ asymptoticUnitVec j.castSucc‖ ≤ bill 814 / R := by
  rw [← h.sent, ← Matrix.mulVec_mulVec]
  trop [h.sound, h.frame.horizontal j, h.frame.levels]

theorem back : ‖(F * J)⁻¹‖ ≤ ‖F⁻¹‖ * bill 799.3 := by
  rw [← h.sent, Matrix.mul_inv_rev]
  trop [h.return_fee]

theorem inverse : ‖(F * J)⁻¹‖ ≤ bill 810.6 * R :=
  h.back.trans (by trop [h.frame.inverse, h.frame.levels])

theorem on_velocity {G : AsymptoticMatrix3} (g : ‖G‖ ≤ bill 874) : ‖G * J‖ ≤ price := by
  have j := norm_matMul_le F⁻¹ (F * J)
  rw [← mul_assoc, inv_mul_of_det_one h.frame.jac, one_mul] at j
  trop [h.position, g, j, h.frame.inverse, h.frame.levels]

theorem relative {F₁ J₁ : AsymptoticMatrix3}
    (f : ‖(F₁ - F) * F⁻¹‖ ≤ high) (e : ‖echo F J₁ - echo F J‖ ≤ bill 799.2 * calm) :
    ‖(F₁ * J₁ - F * J) * (F * J)⁻¹‖ ≤ high := by
  have second :
      F₁ * (J₁-J) * (F * J)⁻¹ =
        F₁ * F⁻¹ * (echo F J₁ - echo F J) * (echo F J)⁻¹ := by
    rw [← h.sent, Matrix.mul_inv_rev, ← mul_assoc]
    unfold echo
    rw [← sub_mul, ← mul_sub, ← mul_assoc, ← mul_assoc _ F, mul_assoc F₁ F⁻¹,
      inv_mul_of_det_one h.frame.jac, mul_one]
  have fee₁ : ‖F₁ * F⁻¹‖ ≤ 1 := by
    rw [← sub_add_cancel F₁ F, add_mul, mul_inv_of_det_one h.frame.jac]
    trop [f]
  rw [← sub_add_sub_cancel (F₁ * J₁) (F₁ * J) (F * J), ← mul_sub, ← sub_mul, add_mul,
    second, ratio_cancel _ _ (by simp [h.jac])]
  trop [fee₁, e, f, h.return_fee]

end Drum

/-! ## Rotor certificate -/

abbrev Rotor.J (z : Rotor) (p : AsymptoticVector3) : AsymptoticMatrix3 := jacobianWithin univ z.send p

abbrev aperture := window width rough⁻¹

variable [Day] [Hall] [Act] [Address] [AddressOK]

namespace SecondTourBounds

variable {d H z s Ω} (a : SecondTourBounds d H z s Ω)
  {p q : AsymptoticVector3}
include a

omit a [Params] [Day] [Hall] [Act] [Address] [AddressOK] in
theorem asymptoticUnitVec_flat (j : Fin 2) : asymptoticUnitVec j.castSucc 2 = 0 :=
  Pi.single_eq_of_ne (Ne.symm (Fin.castSucc_lt_last j).ne) _

omit a [Params] [Day] [Hall] [Act] [Address] [AddressOK] in
theorem mk_entry (x : AsymptoticVector2) (v) (i : Fin 2) : mk3 x v i.castSucc = x i := by
  fin_cases i <;> rfl

theorem entry (hp : p ∈ disk) (i j) :
    (z.J p - 1) i j =
      mk3 (dirDerivWithin univ (asymptoticUnitVec j 2) z.bias
        (p 2) + dirDerivWithin univ (asymptoticUnitVec j) z.err p)
        (dirDerivWithin univ (asymptoticUnitVec j) z.hop p) i := by
  have b : (1 : AsymptoticMatrix3) i j =
    asymptoticUnitVec j i := by simp only [Matrix.one_apply, asymptoticUnitVec, Pi.single_apply]
  rw [Matrix.sub_apply, b, Rotor.J, jacobianWithin_apply,
    a.bearing.dirDerivWithin_send hp, Pi.add_apply,
    add_sub_cancel_left]

variable [Separated k]

/-- Conjugate the rotor Jacobian in the frozen frame. For
the shear entry:

* Vertical derivative of rotor error: use the shear *product* test,
  through even the passive tail.
* Bias derivative: larger, but only present when the frame depth is
  still near launch; the row and column estimates more than suffice. -/
theorem drum {R} (case : z.bias = 0 ∨ d ≤ bill 700 * R)
    {F} (g : Frame F R d) (hp : p ∈ disk) :
    Drum F (z.J p) R d where
  frame := g
  jac := a.bearing.place.vol p hp
  sound := by
    suffices h : ‖F * (z.J p - 1) * F⁻¹‖ ≤ bill 799.2 by
      rw [mul_sub, sub_mul, mul_one, mul_inv_of_det_one g.jac] at h
      rw [← sub_add_cancel (echo _ _) 1]
      trop [h]
    -- Test against the columns and inverse rows.
    have h (j : Fin 2) : ‖F⁻¹ j.castSucc‖ ≤ fine * R :=
      (norm_le_pi_norm (F⁻¹ : AsymptoticMatrix3) j.castSucc).trans g.inverse
    have r := g.row
    unfold axialRow at r
    have l := g.levels
    have price : Run.second.bill = fee := rfl
    have pos : 0 < width := by trop []
    have test (j : Fin 2) (c : 𝓡) (nc : ‖c‖ = width) :
        c • asymptoticUnitVec j.castSucc ∈ Run.second.rates H := by
      constructor
      · refine (norm_hor_le _).trans (le_trans ?_ a.fits_h)
        rw [norm_smul, nc, norm_asymptoticUnitVec, mul_one]
      · rw [Pi.smul_apply, asymptoticUnitVec_flat, smul_zero, norm_zero]
        unfold Run.bill
        positivity

    apply triple_bound (by trop [])
    intro i j
    rw [a.entry hp]
    induction i using hv_induction with
    | h i =>
      rw [mk_entry]
      induction j using hv_induction with
      | h j =>
        rw [asymptoticUnitVec_flat, dirDerivWithin_zero_dir, zero_add]
        have jet := (a.bearing.err hp).dirDerivWithin_of_width _ pos (test j)
        trop [l, price, g.horizontal i, h j, (jet.apply i).norm]
      | v =>
        rw [show asymptoticUnitVec (2 : Fin 3) 2 = 1 from Pi.single_eq_same .., Pi.add_apply]
        have e := (norm_le_pi_norm _ i).trans (a.bearing.err_z hp)
        rcases case with b | b
        · rw [b, Pi.zero_def, dirDerivWithin_const, Pi.zero_apply, zero_add]
          have s := g.shear i
          unfold axialRow at s
          trop [price, s, e]
        · have slope := (norm_le_pi_norm _ i).trans
            (a.bearing.bias.slopes (AddressOK.axis hp))
          trop [l, price, b, g.horizontal i, r, slope, e]
    | v =>
      rw [mk3_two]
      induction j using hv_induction with
      | h j =>
        have jet := (a.bearing.hop hp).dirDerivWithin_of_width _ pos (test j)
        trop [l, price, g.vertical, h j, jet.norm]
      | v => trop [l, price, g.vertical, r, a.bearing.hop_z hp]

variable [Encore] [GridOK]

/-- Interpolate the conjugated matrix itself (not the
unconjugated shear). This keeps the low price through the
full aperture; in particular we gain a power of κ on
the horizontal test. -/
theorem change {R} (case : z.bias = 0 ∨ d ≤ bill 700 * R)
    {F} (g : Frame F R d) (hp : p ∈ disk)
    (flat : q 2 = p 2) (tiny : ‖q - p‖ ≤ crawl) :
    ‖echo F (z.J q) - echo F (z.J p)‖ ≤ bill 799.2 * calm := by
  have o := AddressOK.region.isOpen
  have reg : RegularOn (fun x => echo F (z.J x)) disk :=
    ((RegularOn.const F).matMul (a.bearing.place.reg.jacobianWithin_univ o)).matMul (.const F⁻¹)
  have thick : JetThick disk aperture := by
    intro x hx y hy t ht
    apply AddressOK.margin hx
    rw [add_sub_cancel_left, norm_smul, norm_asymptoticVector3 y]
    trop [ht, hy.1, hy.2]
  have sub : Metric.closedBall 0 rough⁻¹ ⊆ aperture := by
    intro y hy
    rw [mem_closedBall_zero_iff, norm_asymptoticVector3, max_le_iff] at hy
    exact ⟨hy.1.trans (by trop []), hy.2⟩
  have inc : window width (flashRate d)⁻¹ ⊆ {w | ‖w‖ ≤ max width (flashRate d)⁻¹} :=
    fun _ hw => (norm_asymptoticVector3 _).trans_le (max_le_max hw.1 hw.2)
  have jet := reg.interp o Subset.rfl thick.step
    (fun _ hx => ((JetBound.const F).matMul (((a.cap_map hx).mono inc).cjac (by trop []) sub)).matMul
      (JetBound.const F⁻¹))
    (fun _ hx => (a.drum case g hx).sound)
  have seg : ∀ t ∈ Icc (0:𝓡) 1, p + t • (q-p) ∈ disk := by
    intro t ht
    apply AddressOK.margin hp
    rw [add_sub_cancel_left, norm_smul]
    trop [(norm_mono ht.1 ht.2).trans_eq (norm_one (α := 𝓡)), tiny]
  refine reg.step_to o seg fun _ ht =>
    ((jet _ (seg _ ht)).dirDerivWithin_of_cost _ (by trop []) ?_).norm
  intro c nc
  constructor
  · refine (norm_hor_le _).trans ?_
    rw [norm_smul]
    trop [nc, tiny]
  · rw [Pi.smul_apply, Pi.sub_apply, flat, sub_self, smul_zero, norm_zero]
    trop []

end SecondTourBounds
end

/-!
## Lens adjustment

Paper III RV. Registration in Col.

At the F gate we have nominal close-up data before the second relabel.
We already know the path through the stove in terms of its local charts.
It remains to point the lens so it registers on the new placement.

The bias of the rotor makes indeed a potentially significant change in
lens position. But this is just a change of origin on each slice; we
reserve the signal only for the remaining change (`skim`).
This signal stays cheap, including even in those patches where the
largest vertical rate may have to be used.
-/

open LayerGeneration Ticket Carriage

variable [Scale] [Ticket]

def drift (z : Rotor) (v : 𝓡) : AsymptoticVector2 := L v *ᵥ z.bias v

@[expose] public def sight (p : AsymptoticVector3) := hor (hat p)

def skim (z : Rotor) (p : AsymptoticVector3) := sight (z.send p) - sight p - drift z (p 2)

variable [k : Params] [Separated k] [Day] [Act] [Address] [Premiere] [Seat]

theorem w_big : 1 < ‖w‖ := by rw [Seat.w_norm]; trop []

theorem period_fits : rough⁻¹ ≤ ‖per‖ := by rw [Seat.per_norm]; trop []

variable {v : 𝓡}

theorem frame_jet : JetBound {d | ‖d‖ ≤ rough⁻¹} L v 1 :=
  (Seat.L_jet _).mono_set fun _ hv => le_trans hv period_fits

omit [Separated k] in
public theorem sight_reg : RegularOn sight disk := Seat.reg.clm hor

variable [Hall] [AddressOK]

public theorem sight_jet {p} (hp : p ∈ disk) :
    JetBound (window 1 ‖per‖) sight p ‖w‖ := by
  let W := window 1 ‖per‖
  have i := PositiveOrderJetBound.refl p (window_zero zero_le_one (norm_nonneg per))
  have π : PositiveOrderJetBound W (fun p => p 2) p {v | ‖v‖ ≤ ‖per‖} :=
    i.clm (ContinuousLinearMap.proj _) fun _ hv => hv.2
  have j : JetBound W hor p 1 :=
    (i.clm hor fun _ hv => hv.1).cjet (AddressOK.narrow hp)
  rw [show sight = _ from funext hor_hat]
  exact ((((Seat.L_jet _).comp π).mulVec j).add
    ((Seat.c_jet (AddressOK.axis hp)).comp (x := p) (f := fun t => t 2) π)).mono
      (max_le ((mul_one _).trans_le w_big.le) le_rfl)

public theorem sight_lip {x y} (q : x ∈ disk) (dist : ‖y - x‖ ≤ (bill 869)⁻¹) :
    ‖sight y - sight x‖ ≤ (bill 865)⁻¹ := by
  have seg : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • (y - x) ∈ disk := by
    intro t ht
    apply AddressOK.margin q
    rw [add_sub_cancel_left, norm_smul]
    trop [dist, (norm_mono ht.1 ht.2).trans_eq (norm_one (α := 𝓡))]
  have inc : Metric.closedBall 0 ‖per‖ ⊆ window 1 ‖per‖ := by
    intro v hv
    rw [mem_closedBall_zero_iff, norm_asymptoticVector3, max_le_iff] at hv
    exact ⟨hv.1.trans (by rw [Seat.per_norm]; trop []), hv.2⟩
  have close := sight_reg.lip_of_cjet AddressOK.region.isOpen seg
    (by rw [Seat.per_norm]; positivity) (fun _ hv => (sight_jet hv).mono_set inc)
  trop [dist, close, Seat.w_norm, Seat.per_norm]

namespace SecondTourBounds
variable {H d z s Ω} (a : SecondTourBounds d H z s Ω)
include a

omit [Hall] [AddressOK] [Separated k] in
theorem drift_reg : RegularOn (drift z) Address.axial :=
  (Seat.L_regular.mono (subset_univ _)).mulVec a.bearing.bias.reg

omit [Hall] [AddressOK] in
theorem drift_jet (hv : v ∈ Address.axial) :
    JetBound {v | ‖v‖ ≤ rough⁻¹} (drift z) v 1 := by
  have t : rough⁻¹ ≤ (fee * d ^ 2)⁻¹ := by trop [a.pos, a.dmax]
  have j := (a.bearing.bias.jets hv).mono_set (P' := {v | ‖v‖ ≤ rough⁻¹})
    (fun _ h => le_trans h t)
  refine (frame_jet.mulVec j).mono ?_
  change 1 * (fee / _) ≤ _
  trop []

omit [Separated k] in
theorem skim_reg : RegularOn (skim z) Ω := by
  have g := sight_reg.mono a.sub
  exact ((g.comp (a.bearing.place.reg.mono a.sub) a.stays.mapsTo).sub g).sub
    (a.drift_reg.comp (RegularOn.id.apply 2) (fun _ hp => AddressOK.axis (a.sub hp)))

theorem skim_jet [Encore] [GridOK] {p} (hp : p ∈ Ω) :
    JetBound (window width rough⁻¹) (skim z) p ‖w‖ := by
  have q := a.sub hp
  have fe : (flashRate d)⁻¹ ≤ ‖per‖ := by
    rw [Seat.per_norm]
    unfold flashRate
    trop [a.billd]
  have cheap : width ≤ 1 := by trop []
  have j := (sight_jet (a.sub (a.stays.mapsTo hp))).comp
    ((a.cap_map q).mono (window_mono cheap fe))
  have j' := (sight_jet q).mono_set (window_mono cheap period_fits)
  exact ((j.sub j').sub ((a.drift_jet (AddressOK.axis q)).comp_linear
    (ContinuousLinearMap.proj 2) (fun _ hv => hv.2))).mono (max_le (max_le le_rfl le_rfl) w_big.le)

theorem skim_signal [Encore] [GridOK] :
    Signal s univ Ω (skim z ∘ lab) where
  reg := a.skim_reg.comp RegularOn.id.snd.fst (fun _ hx => hx.2.1)
  rates := ⟨0, ‖w‖, fun _ hx =>
    (a.skim_jet hx.2.1).comp_linear lab (fun _ hv => ⟨hv.2.1, hv.2.2.1⟩)⟩
  quiet _ _ _ _ _ _ _ := rfl
  period _ _ _ := congrArg (skim z) (add_zero _)

/-- Small by the seam gain, even pointwise and with no
composition in the probe band. -/
theorem skim_tiny (f : bill 870 ≤ d) {p} (hp : p ∈ Ω) :
    ‖skim z p‖ ≤ (bill 865)⁻¹ := by
  let x := z.send p
  let y := shift z.bias p
  have q : x ∈ disk := a.sub (a.stays.mapsTo hp)
  have dist : ‖y - x‖ ≤ fee / d ^ 2 := (norm_sub_rev ..).trans_le (a.speck hp).1
  have add : sight y = sight p + drift z (p 2) := by
    rw [show sight = _ from funext hor_hat]
    dsimp only [y, shift, drift]
    rw [Pi.add_apply, mk3_two, add_zero, map_add, hor_mk3, Matrix.mulVec_add, add_right_comm]
  rw [skim, sub_sub, ← add, norm_sub_rev]
  exact sight_lip q (dist.trans (by trop [f]))

end SecondTourBounds

/-! ## Applying the lens -/

variable [Encore] {q : snapshots} {t : Tour} (stream : AsymptoticVector3 × Ang → 𝓡)

omit [Separated k] [Premiere] [Seat] [AddressOK] in
theorem residual_eq (x : AsymptoticVector3 × Ang) :
    (stage q t stream).residual x =
      offset q ((t.leg nodeF).send x.1, x.2) + skim (t.leg nodeF) x.1 := by
  let z := t.leg nodeF
  change _ - sight x.1 - drift z _ =
    _ - sight (z.send x.1) + (sight (z.send x.1) - sight x.1 - drift z _)
  rw [← add_sub_assoc, ← add_sub_assoc, sub_add_cancel]

variable {s : Screen} {H : ℝ} {c : Carriage}
variable (a : SecondTourBounds (R₂ nodeF) H (t.leg nodeF) s c.Ω)
include a

public theorem origin_near {p} (hp : p ∈ c.Ω) :
    ‖(stage q t stream).origin p - hor (hat p)‖ < ‖w‖ := by
  rw [hor_hat]
  change ‖(L _ *ᵥ _ + (_ + drift (t.leg nodeF) (p 2))) - _‖ < _
  rw [← add_assoc, add_sub_cancel_left]
  exact (a.drift_jet (AddressOK.axis (a.sub hp))).norm.trans_lt w_big

public theorem focus [LaunchDepth.Cabinet] [GridOK] [ArcOK] (b : c.Spotted s q) :
    (stage q t stream).Focus s c.Ω where
  off := by
    exact (norm_mono Seat.off_mem.1 Seat.off_mem.2).trans
      (by rw [Seat.per_norm]; trop [])
  covers hp := AddressOK.axis (a.sub hp)
  frame_reg := Seat.L_regular.mono (subset_univ _)
  bias_reg := Seat.c_reg.add a.drift_reg
  frame _ := frame_jet
  bias hv :=
    (((Seat.c_jet hv).mono_set (fun _ h => le_trans h period_fits)).add
      (a.drift_jet hv)).mono (by trop [Seat.w_norm])
  signal := by
    rw [show still (stage q t stream).residual = _ from funext fun x => residual_eq stream x.2]
    exact (a.signal isOpen_univ b.signal b.passive).add a.skim_signal
  bound x hx := by
    rw [residual_eq]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      (b.tiny _ (a.stays.mapsTo hx)) (a.skim_tiny GridOK.f.lo hx))
  decay x hx i := by
    simp only [still, residual_eq, Pi.add_apply]
    exact (b.decay _ (a.maps hx) i).add (.const _
      ((norm_le_pi_norm _ i).trans ((a.skim_tiny GridOK.f.lo hx.2.1).trans (by trop []))))

end PressureFeedback.VV

end

end OAI.MathematicalPhysics.NavierStokes
