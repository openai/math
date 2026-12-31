module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Profile
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple
import OAI.Analysis.AsymptoticField.VectorOps

/-!
# Chain of preparation pulses

This file sets up the geometry of the fifteen pulses, and the
recursion through them at frozen label and angles (`Address.film`).
These are **leading deformations** as in Paper III, before we get
to actual high-frequency solutions. But within this model use
the strokes themselves as update rule, not idealized shears.

* The axes (`GramTriple.mount`) are unimodular but have **negative**
  orientation. Here `e` stands for a unit horizontal direction;
  the axial vector is its quarter turn.
* In label coordinates, the pulse dose σ sets the cross product of
  normal `k` and angular launch-derivative `g` to be σ times the axial
  vector. With horizontal part of `k` normalized to `e`, take `g` =
  −σ dz; the last pulse instead uses vertical-unit normalization.
* First we check the axis and amplitude in their respective frames for
  two types of shots (called strong and weak) that will use two
  particular slopes on a given tilt.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField
open scoped FastCol Matrix

variable [Scale]

/-- A negatively oriented frame (for horizontal unit `e`) with vertical second leg. -/
def GramTriple.mount (e : AsymptoticVector2) (a : 𝓡) : GramTriple :=
  ((mk3 e a, asymptoticUnitVec 2), mk3 (![-e 1, e 0]) 0)

namespace ShearAmplifier

open GramTriple

namespace Sharp

abbrev EW (e : AsymptoticVector2) := mk3 e 0
abbrev axis (e : AsymptoticVector2) := (mount e 0).d

/-- Convenient weak (kick or brush) slope: normal annihilates
y − b x, where x has tilt a mounted and ab ≠ 1. -/
def tangentSlope (a b : 𝓡) := b / (1 - a * b)

end Sharp

namespace Loom

/-! ## Axes -/

open PlaneKinematics Sharp
variable {e : AsymptoticVector2} {a b : 𝓡}

lemma mount_x : (mount e a).x = mk3 e a := rfl
lemma mount_y : (mount e a).y = asymptoticUnitVec 2 := rfl
lemma mount_d : (mount e a).d = mk3 (![-e 1, e 0]) 0 := rfl

lemma mount_Ω (e : AsymptoticVector2) (a : 𝓡) : (mount e a).Ω = -(e ⬝ᵥ e) := by
  simp [Ω, mount_x, mount_y, mount_d, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    cross_apply, asymptoticUnitVec]
  ring

lemma mount_valid (he : e ⬝ᵥ e = 1) (a : 𝓡) : (mount e a).Valid := by
  rw [Valid, mount_Ω, he]; norm_num

lemma normal_ne (he : e ⬝ᵥ e = 1) (z : 𝓡) : mk3 e z ≠ 0 := by
  intro h
  have : e = 0 := by simpa using congrArg hor h
  simp [this] at he

lemma normal_dot_d (e : AsymptoticVector2) (a z : 𝓡) : mk3 e z ⬝ᵥ (mount e a).d = 0 := by
  rw [mount_d, dotProduct_mk3, mul_zero, add_zero]
  simp [dotProduct, Fin.sum_univ_two]
  ring

lemma vertical_dot_d (e : AsymptoticVector2) (a s : 𝓡) :
    (s • asymptoticUnitVec 2) ⬝ᵥ (mount e a).d = 0 := by
  simp [smul_dotProduct, mount_d, asymptoticUnitVec]

/-- Strong slot, tilted frame. -/
lemma lens_axis (he : e ⬝ᵥ e = 1) (ha : a ≠ 0) (s : 𝓡) :
    Stroke.Axis (mount e a) (mk3 e (-a⁻¹)) (-s • asymptoticUnitVec 2) := by
  refine ⟨mount_valid he _, normal_ne he _, ?_, normal_dot_d .., vertical_dot_d ..⟩
  simp [mount_x, he, ha]

lemma lens_amp (e : AsymptoticVector2) (ha : a ≠ 0) (s : 𝓡) :
    Stroke.amp (mount e a) (mk3 e (-a⁻¹)) (-s • asymptoticUnitVec 2) = s := by
  simp [Stroke.amp, mount_x, mount_y, smul_dotProduct, asymptoticUnitVec, ha]

export PlaneKinematics.Flag (kicker kicker_det)

private lemma pitch_id (h : 1 - a * b ≠ 0) :
    tangentSlope a b * (1 - a * b) = b := div_mul_cancel₀ _ h

/-- Weak slot, after rotating the tilted frame. -/
lemma kick_axis (he : e ⬝ᵥ e = 1) (h : 1 - a * b ≠ 0) (s : 𝓡) :
    Stroke.Axis ((mount e a).rotate (kicker b))
      (mk3 e (tangentSlope a b)) (-s • asymptoticUnitVec 2) := by
  refine ⟨(mount_valid he _).rotate (kicker_det b), normal_ne he _,
    ?_, normal_dot_d e a _, vertical_dot_d e a _⟩
  simp [rotate_x, kicker, leg, Flag.x, mount_x, mount_y, dotProduct_add, dotProduct_smul,
    he, asymptoticUnitVec]
  linear_combination pitch_id h

lemma kick_amp (he : e ⬝ᵥ e = 1) (h : 1 - a * b ≠ 0) (s : 𝓡) :
    Stroke.amp ((mount e a).rotate (kicker b))
      (mk3 e (tangentSlope a b)) (-s • asymptoticUnitVec 2) = s := by
  simp [Stroke.amp, rotate_x, rotate_y, kicker, leg, Flag.x, Flag.y, mount_x, mount_y,
    smul_dotProduct, dotProduct_add, dotProduct_smul, he, asymptoticUnitVec]
  linear_combination s * a * (pitch_id h)

/-- Relative flag after `kicker b`, returning to a tilt changed by δ. -/
abbrev incline (b δ : 𝓡) : Flag := ((δ, -(1 + δ * b)), (1, -b))

lemma incline_det (b δ : 𝓡) : (incline b δ).det = 1 := by
  simp [Flag.det, Flag.x, Flag.y]

/-- Tilting a mount. -/
lemma rotate_mount (e : AsymptoticVector2) (a b : 𝓡) :
    (mount e a).rotate ((1, b), (0, 1)) = mount e (a + b) := by
  apply GramTriple.ext
  · simp [rotate_x, leg, Flag.x, mount_x, mount_y]
    rw [smul_asymptoticUnitVec_two, mk3_add_height]
  · simp [rotate_y, leg, Flag.y, mount_y]
  · rfl

lemma return_tilt (e : AsymptoticVector2) (a b c : 𝓡) :
    ((mount e a).rotate (kicker b)).rotate (incline b (c - a)) = mount e c := by
  have step (δ) : (kicker b).compose (incline b δ) = ((1, δ), (0, 1)) := by
    simp [Flag.compose, Flag.mul, Flag.x, Flag.y]
  rw [← rotate_compose, step, rotate_mount, add_sub_cancel]

end Loom

namespace Sharp

open Loom
open Real (exp)
variable {e : AsymptoticVector2}

lemma norm_unit (h : e ⬝ᵥ e = 1) : ‖e‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← norm_dotProduct_self, h, norm_one, one_pow]

lemma mount_axis (e : AsymptoticVector2) (a : 𝓡) :
    (mount e a).d = axis e := by rw [axis, mount_d, mount_d]

lemma norm_axis (h : e ⬝ᵥ e = 1) : ‖axis e‖ = 1 := by
  change ‖mk3 (O2.spin2 e) 0‖ = 1
  simp [norm_unit h]

lemma mount_kx (h : e ⬝ᵥ e = 1) (a : 𝓡) :
    (mount e a).kx = EW e :=
  (mount_valid h a).test
    (by rw [(mount_valid h a).kx_x]; simp [mount_x, h])
    (by rw [kx_y, mount_y]; simp [asymptoticUnitVec])
    (by rw [kx_d, normal_dot_d])

lemma add_height (a : 𝓡) : mk3 e a = EW e + a • asymptoticUnitVec 2 := by
  rw [EW, smul_asymptoticUnitVec_two, ← mk3_add_height, zero_add]

lemma mount_ky (h : e ⬝ᵥ e = 1) (a : 𝓡) :
    (mount e a).ky = asymptoticUnitVec 2 - a • EW e := by
  apply (mount_valid h a).test
  · rw [ky_x, mount_x]
    simp [sub_dotProduct, smul_dotProduct, asymptoticUnitVec, h]
  · rw [(mount_valid h a).ky_y, mount_y]
    simp [asymptoticUnitVec]
  · rw [ky_d, sub_dotProduct, smul_dotProduct, normal_dot_d]
    simp [asymptoticUnitVec, mount_d]

/-! ## Stroke chain -/

variable [p : Params]

/-- Preparation pulse (indices before the final slot). -/
abbrev Shot := 𝓡 × 𝓡

def Shot.slope (q : Shot) := q.1
def Shot.dose (q : Shot) := q.2

/-- Slot pulse: Fin 14 earlier slots plus the final one. -/
abbrev I := Fin 15

export Apt (slot)

/-- At a point, an address is the list of the shots before the final slot,
and then only a dose (the final normal is fixed). -/
abbrev Address := (Fin 14 → Shot) × 𝓡

/-- Final normal. -/
def final (e : AsymptoticVector2) : AsymptoticVector3 := mk3 (-α₂ • e) 1

abbrev Path := 𝓡 → AsymptoticMatrix3

/-- One pulse. -/
def Shot.move (q : Shot) (e : AsymptoticVector2) (a : 𝓡) (F : Path) : Path :=
  (Stroke.flash F (mk3 e q.slope) (-q.dose • asymptoticUnitVec 2)).child a

namespace Address

def dose (q : Address) : I → 𝓡 :=
  Fin.lastCases q.2 fun i => (q.1 i).dose

def k (q : Address) (e : AsymptoticVector2) : I → AsymptoticVector3 :=
  Fin.lastCases (final e) fun i => mk3 e (q.1 i).slope

def g (q : Address) : I → AsymptoticVector3 :=
  Fin.lastCases ((q.2 / α₂) • asymptoticUnitVec 2) fun i => -(q.1 i).dose • asymptoticUnitVec 2

variable (q : Address) (e : AsymptoticVector2) (a : 𝓡) (F : Path)

/-- Deformation after the first i pulses. -/
def film : Fin 16 → Path :=
  Fin.induction F fun i parent => (Stroke.flash parent (q.k e i) (q.g i)).child a

def stroke (i : I) : Stroke :=
  Stroke.flash (q.film e a F i.castSucc) (q.k e i) (q.g i)

lemma film_zero : q.film e a F 0 = F := rfl
lemma film_succ (i) : q.film e a F i.succ = (q.stroke e a F i).child a := rfl

attribute [irreducible] film

end Address

/-- Last-flag shape with clock. -/
def state (e : AsymptoticVector2) (a : 𝓡) (F : Path) : 𝓡 → State :=
  let s t := ((GramTriple.mount e α₂).push (F t)).shape
  fun t => (s t, PlaneKinematics.Shape.clock s a t)

/-- State for measuring focus just before the final pulse. -/
def Address.focus (q : Address) (e : AsymptoticVector2) (a : 𝓡) (F : Path) : 𝓡 → State :=
  state e a (q.film e a F 14)

/-- Pre-final assignments: four clock/brush/reset triples, then lens, kick. -/
inductive Part
  | clock (j : Fin 4)
  | brush (j : Fin 4)
  | reset (j : Fin 4)
  | lens
  | kick
  deriving Fintype, DecidableEq

namespace Part

def index : Part → Fin 14
  | clock j => ⟨3 * j.val, by omega⟩
  | brush j => ⟨3 * j.val + 1, by omega⟩
  | reset j => ⟨3 * j.val + 2, by omega⟩
  | lens => 12
  | kick => 13

omit [Scale] p

def early (j : Fin 4) : Fin 3 → Part := ![clock j, brush j, reset j]

private theorem early_index (i : Fin 12) :
    (early (@Fin.divNat 4 3 i) (@Fin.modNat 4 3 i)).index = i.castLE (by decide) := by
  have h (k : Fin 4) (r : Fin 3) : (early k r).index.val = 3 * k.val + r.val := by
    fin_cases r <;> rfl
  apply Fin.ext
  rw [h]
  exact Nat.div_add_mod _ _

theorem index_bij : Function.Bijective index := by
  apply (Fintype.bijective_iff_surjective_and_card index).mpr
  constructor
  · intro i
    exact Fin.lastCases ⟨kick, rfl⟩ (Fin.lastCases ⟨lens, rfl⟩ (fun j => ⟨_, early_index j⟩)) i
  · decide

def ofIndex : Fin 14 ≃ Part := (Equiv.ofBijective index index_bij).symm

theorem ofIndex_index (r : Part) : ofIndex r.index = r := ofIndex.apply_symm_apply r

theorem ofIndex_early (i : Fin 12) :
    ofIndex (i.castLE (by decide)) = early (@Fin.divNat 4 3 i) (@Fin.modNat 4 3 i) := by
  rw [← early_index i, ofIndex_index]

abbrev place (r : Part) : I := r.index.castSucc

/-- Occupies a slow-angle gate: i.e., not a brush. -/
def holds : Part → Bool
  | brush _ => false
  | _ => true

/-- Strong (clock-type) pulse. -/
def strong : Part → Bool
  | brush _ | kick => false
  | _ => true

end Part

/-! Rate notation. -/

abbrev kp (x : ℝ) := exp (Expo.κ * x)
abbrev spn (x : ℝ) := exp (Expo.shear * x)
abbrev bp := kp 0.82

/-- Rates for the basic (not yet sharp) bounds along the pulse chain. -/
structure Address.Ordinary (q : Address) : Prop where
  slope (i) : ‖(q.1 i).slope‖ ≤ kp 1.642
  dose (i) : ‖q.dose i‖ ≤ spn 1.062
  brush (j) : ‖q.dose (Part.brush j).place‖ ≤ (cap 800.99)⁻¹

end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
