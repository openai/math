module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.FineTimeSmoothingOnClosedInterval
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.Analysis.AsymptoticField.Flow.Peano

/-!
# Geometry along the passage

The nominal charts have factorization estimates through the diagonal
stretch `D`. For spatial variations we'll need directions that get
**narrower** going either way from the anchor. We use `scout`: small
both before and after stretch.

Here `deck` adds margin to `a.domain`. It's still thin: `scout`
needn't be directions of thickness.

This file:

* Frames, directions and time-dependent costs.
* `Warp`: geometry invariant to propagate.
* The prescribed CW sweep, changed to Scope coordinates (`X`),
  has that geometry.
* For a Film, the drift in labels to correct the velocity of `X`.
-/

open OAI.Analysis AsymptoticField.Flow
open AsymptoticField.SeparatedParameters AsymptoticField.Tropical
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open AsymptoticField HarmonicTransfer TwoRegionControl Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix Topology

variable [Scale]

/-! ## Frames -/

lemma axesT_form (x : AsymptoticVector3) : axesᵀ *ᵥ x = ![x 0, -x 2, x 1] := by
  rw [transpose_axes]
  simp [dotProduct, Fin.sum_univ_succ]

def diagonal (k : 𝓡) : AsymptoticMatrix3 := Matrix.diagonal ![k⁻¹, k, 1]

@[simp] lemma diagonal_one : diagonal 1 = 1 := by
  simp [diagonal, Matrix.diagonal_fin_three, Matrix.one_fin_three]

lemma diagonal_mul (k r) : diagonal k * diagonal r = diagonal (k * r) := by
  rw [diagonal, diagonal, diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [mul_comm]

lemma diagonal_det {k} (hk : k ≠ 0) : (diagonal k).det = 1 := by
  simp [diagonal, Fin.prod_univ_succ, hk]

lemma diagonal_inv {k} (hk : k ≠ 0) : (diagonal k)⁻¹ = diagonal k⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [diagonal_mul, inv_mul_cancel₀ hk, diagonal_one])

lemma diagonal_act (k : 𝓡) (x : AsymptoticVector3) :
    diagonal k *ᵥ x = ![k⁻¹ * x 0, k * x 1, x 2] := by
  ext i
  rw [diagonal, Matrix.mulVec_diagonal]
  fin_cases i
  · rfl
  · rfl
  · exact one_mul _

lemma stretch_axes (k : 𝓡) (x : AsymptoticVector3) :
    stretch k (axesᵀ *ᵥ x) = axesᵀ *ᵥ diagonal k *ᵥ x := by
  rw [diagonal_act, axesT_form, axesT_form]; rfl

lemma norm_diagonal {k : 𝓡} (hk : 1 ≤ ‖k‖) : ‖diagonal k‖ ≤ ‖k‖ := by
  rw [diagonal, Matrix.norm_diagonal]
  exact norm_le_triplet (show ‖k⁻¹‖ ≤ ‖k‖ by trop) le_rfl (by simpa)

lemma norm_diagonal_inv {k : 𝓡} (hk : 1 ≤ ‖k‖) : ‖(diagonal k)⁻¹‖ ≤ ‖k‖ := by
  rw [diagonal_inv (norm_pos_iff.mp (zero_lt_one.trans_le hk)),
    diagonal, Matrix.norm_diagonal, inv_inv]
  exact norm_le_triplet le_rfl (show ‖k⁻¹‖ ≤ ‖k‖ by trop) (by simpa)

variable [p : Params]

section Deck

variable [FarApart]

/-- Label region, with margin. -/
abbrev deck := MaterialKernel.box (-a.q - 0.9 * a.β) (-0.999 * a.w)

lemma domain_deck : a.domain ⊆ deck := by
  apply MaterialKernel.box_subset <;> rw [← Real.exp_le_exp] <;> trop []

lemma open_deck : IsOpen deck := MaterialKernel.isOpen_box ..

lemma deck_roomy : Roomy deck (Q (-2)) where
  pos := Real.exp_pos _
  add hx hv := MaterialKernel.add_mem_box hx (domain_deck (raysWide_domain hv))

lemma deck_side {x : AsymptoticVector3} (hx : x ∈ deck) : axesᵀ *ᵥ x ∈ Dwell.sideBall := by
  rw [Dwell.sideBall, mem_closedBall_zero_iff, norm_axesT_mulVec]
  exact hx.1.trans (by trop [])

variable [Capacity] {d : Script} {x : AsymptoticVector3}

lemma Script.Sound.slot (h : d.Sound) (hx : x ∈ deck) : axesᵀ *ᵥ x ∈ aperture d.base.Q := by
  have n : ‖axesᵀ *ᵥ x‖ ≤ wi 0.969 := by
    rw [norm_axesT_mulVec]
    exact hx.1.trans (by trop [])
  refine ⟨(norm_le_pi_norm _ _).trans n, (norm_le_pi_norm _ _).trans n, ?_⟩
  rw [axesT_form]
  change ‖_ * x 1‖ ≤ _
  trop [hx.2, h.norm_Q]

lemma Script.Sound.tube (h : d.Sound) (hx : x ∈ deck) : axesᵀ *ᵥ x ∈ Shear.tube :=
  h.good.q.aperture_subset_tube (h.slot hx)

end Deck

section Phases

abbrev middle := Icc tDwell tDepart
abbrev swath := Ioo tTurn tDepart

lemma turn_depart : tTurn < tDepart := turn_lt_reset.trans reset_lt_depart
lemma dwell_depart : tDwell < tDepart := dwell_lt_turn.trans turn_depart
lemma dwell_pack : tDwell < tPack := dwell_depart.trans depart_lt_pack
lemma approach_depart : tApproach < tDepart := approach_lt_dwell.trans dwell_depart

lemma phases {t} (ht : t ∈ times) :
    t ∈ approachTime ∨ t ∈ Dwell.window ∨ t ∈ swath ∨ t ∈ departTime := by
  rcases le_total t tDwell with h | h
  · exact .inl ⟨ht.1, h⟩
  right
  rcases le_or_gt t tTurn with g | g
  · exact .inl ⟨h, g⟩
  right
  rcases lt_or_ge t tDepart with f | f
  · exact .inl ⟨g, f⟩
  · exact .inr ⟨f, ht.2⟩

lemma approach_times : approachTime ⊆ times := Icc_subset_Icc le_rfl dwell_pack.le
lemma middle_times : middle ⊆ times :=
  Icc_subset_Icc approach_lt_dwell.le depart_lt_pack.le
lemma depart_times : departTime ⊆ times := Icc_subset_Icc approach_depart.le le_rfl

lemma dwell_middle : Dwell.window ⊆ middle := Icc_subset_Icc le_rfl turn_depart.le
lemma shear_middle : Shear.window ⊆ middle := Icc_subset_Icc dwell_lt_turn.le le_rfl

omit p in
lemma dwell_left : tDwell ∈ Dwell.window := ⟨le_rfl, dwell_lt_turn.le⟩
lemma approach_left : tApproach ∈ approachTime := ⟨le_rfl, approach_lt_dwell.le⟩
lemma approach_right : tDwell ∈ approachTime := ⟨approach_lt_dwell.le, le_rfl⟩
lemma depart_left : tDepart ∈ departTime := ⟨le_rfl, depart_lt_pack.le⟩
lemma depart_right : tPack ∈ departTime := ⟨depart_lt_pack.le, le_rfl⟩

/-- Geometry price. -/
def toll (t : 𝓡) : ℝ := if t ∈ swath then e 195 ^ 3 else e 201

lemma cheap_approach {t} (ht : t ∈ approachTime) : toll t = e 201 :=
  ite_eq_right fun hm => (ht.2.trans dwell_lt_turn.le).not_gt hm.1
lemma cheap_depart {t} (ht : t ∈ departTime) : toll t = e 201 :=
  ite_eq_right fun hm => ht.1.not_gt hm.2
lemma cheap_dwell {t} (ht : t ∈ Dwell.window) : toll t = e 201 :=
  ite_eq_right fun hm => ht.2.not_gt hm.1

@[scoped trop_rule] lemma toll_bounds [FarApart] (t : 𝓡) :
    Trop.Trigger (toll t) (1 ≤ toll t ∧ toll t ≤ e 195 ^ 3) := by
  unfold toll Trop.Trigger
  split <;> constructor <;> trop []

end Phases

namespace Script

variable [Capacity]

/-- Stretch factor. -/
def k (d : Script) (t : 𝓡) : 𝓡 :=
  if t < tDwell then d.ramps.down t else if tDepart < t then d.ramps.up t else 1

def κ (d : Script) (t : 𝓡) : ℝ := Real.log ‖d.k t‖
def D (d : Script) (t : 𝓡) : AsymptoticMatrix3 := diagonal (d.k t)

variable {d : Script} {t u : 𝓡}

lemma k_middle (d : Script) (ht : t ∈ middle) : d.k t = 1 := by
  rw [k, ite_eq_right ht.1.not_gt, ite_eq_right ht.2.not_gt]

namespace Sound

variable (h : d.Sound)
include h

lemma k_down (ht : t ∈ approachTime) : d.k t = d.ramps.down t := by
  rcases ht.2.lt_or_eq with hl | rfl
  · rw [k, ite_eq_left hl]
  · rw [h.ramps.down_finish, d.k_middle (dwell_middle dwell_left)]

lemma k_up (ht : t ∈ departTime) : d.k t = d.ramps.up t := by
  rcases ht.1.lt_or_eq with hl | he
  · rw [k, ite_eq_right (dwell_depart.trans hl).asymm, ite_eq_left hl]
  · rw [← he, h.ramps.up_start, d.k_middle ⟨dwell_depart.le, le_rfl⟩]

lemma k_mem (ht : t ∈ times) : d.k t ∈ Icc 1 d.base.Q := by
  have down {t} (ht : t ∈ approachTime) : d.k t ∈ Icc 1 d.base.Q := by
    rw [h.k_down ht, ← h.ramps.down_finish, ← h.ramps.down_start]
    exact ⟨h.ramps.down_anti ht approach_right ht.2, h.ramps.down_anti approach_left ht ht.1⟩
  rcases le_total t tDwell with hl | hl
  · exact down ⟨ht.1, hl⟩
  rcases le_total t tDepart with hr | hr
  · rw [d.k_middle ⟨hl, hr⟩, ← d.k_middle (dwell_middle dwell_left)]
    exact ⟨le_rfl, (down approach_right).2⟩
  · have hu : t ∈ departTime := ⟨hr, ht.2⟩
    rw [h.k_up hu, ← h.ramps.up_start, ← h.ramps.up_finish]
    exact ⟨h.ramps.up_mono depart_left hu hr, h.ramps.up_mono hu depart_right ht.2⟩

lemma k_pos (ht : t ∈ times) : 0 < d.k t := zero_lt_one.trans_le (h.k_mem ht).1
lemma k_one (ht : t ∈ times) : 1 ≤ ‖d.k t‖ := by
  simpa using AsymptoticField.norm_mono zero_le_one (h.k_mem ht).1
lemma k_le (ht : t ∈ times) : ‖d.k t‖ ≤ Q 1 :=
  h.norm_Q ▸ AsymptoticField.norm_mono (h.k_pos ht).le (h.k_mem ht).2

lemma k_mono (ht : t ∈ times) (hu : u ∈ uIcc tDwell t) : ‖d.k u‖ ≤ ‖d.k t‖ := by
  have hs := times_sub dwell_mem_times ht hu
  apply AsymptoticField.norm_mono (h.k_pos hs).le
  rcases mem_uIcc.mp hu with g | g
  · rcases le_total u tDepart with hl | hl
    · rw [d.k_middle ⟨g.1, hl⟩]
      exact (h.k_mem ht).1
    · have a : u ∈ departTime := ⟨hl, hs.2⟩
      have b : t ∈ departTime := ⟨hl.trans g.2, ht.2⟩
      rw [h.k_up a, h.k_up b]
      exact h.ramps.up_mono a b g.2
  · have a : u ∈ approachTime := ⟨hs.1, g.2⟩
    have b : t ∈ approachTime := ⟨ht.1, g.1.trans g.2⟩
    rw [h.k_down a, h.k_down b]
    exact h.ramps.down_anti b a g.1

lemma exp_κ (ht : t ∈ times) : exp (d.κ t) = ‖d.k t‖ :=
  Real.exp_log (zero_lt_one.trans_le (h.k_one ht))

lemma det_D (ht : t ∈ times) : (d.D t).det = 1 :=
  diagonal_det (h.k_pos ht).ne'
lemma unit_D (ht : t ∈ times) : IsUnit (d.D t).det :=
  (h.det_D ht).symm ▸ isUnit_one

/-- Collected for tropical estimates. -/
lemma budget (ht : t ∈ times) :
    1 ≤ ‖d.k t‖ ∧ ‖d.k t‖ ≤ Q 1 ∧ exp (d.κ t) = ‖d.k t‖ ∧
    ‖d.D t‖ ≤ ‖d.k t‖ ∧ ‖(d.D t)⁻¹‖ ≤ ‖d.k t‖ :=
  ⟨h.k_one ht, h.k_le ht, h.exp_κ ht,
    norm_diagonal (h.k_one ht), norm_diagonal_inv (h.k_one ht)⟩

lemma ratio (ht : t ∈ times) (hu : u ∈ uIcc tDwell t) :
    ‖d.D t * (d.D u)⁻¹‖ ≤ ‖d.k t‖ / ‖d.k u‖ := by
  have hs := times_sub dwell_mem_times ht hu
  rw [D, D, diagonal_inv (h.k_pos hs).ne', diagonal_mul, ← div_eq_mul_inv, ← norm_div]
  exact norm_diagonal (by trop [h.k_one hs, h.k_mono ht hu])

lemma pullback (ht : t ∈ times) (x : AsymptoticVector3) :
    ‖x‖ ≤ ‖d.k t‖ * ‖d.D t *ᵥ x‖ := by
  conv_lhs => rw [← inv_mulVec _ (h.unit_D ht) x]
  trop [h.budget ht]

end Sound

variable [FarApart]

/-- Small both before and after stretch. -/
def scout (d : Script) (t : 𝓡) := MaterialKernel.box (-10 * a.ω - d.κ t) (-10 * a.ω)

lemma dirs_scout (d : Script) (t : 𝓡) : a.dirs (d.κ t) ⊆ d.scout t := by
  apply MaterialKernel.box_subset <;> rw [← Real.exp_le_exp] <;> trop [a.budget]

namespace Sound

variable (h : d.Sound)
include h

lemma scout_anti (ht : t ∈ times) (hu : u ∈ uIcc tDwell t) :
    d.scout t ⊆ d.scout u := by
  have hs := times_sub dwell_mem_times ht hu
  refine MaterialKernel.box_subset ?_ le_rfl
  rw [← Real.exp_le_exp]
  trop [h.exp_κ ht, h.exp_κ hs, h.k_mono ht hu]

lemma scout_D (ht : t ∈ times) {x} (hx : x ∈ d.scout t) :
    ‖d.D t *ᵥ x‖ ≤ exp (-10 * a.ω) := by
  rw [D, diagonal_act]
  apply norm_le_triplet
  · change ‖(d.k t)⁻¹ * x 0‖ ≤ _
    trop [norm_le_pi_norm x 0, hx.1, h.k_one ht]
  · change ‖d.k t * x 1‖ ≤ _
    trop [h.exp_κ ht, hx.2]
  · exact (norm_le_pi_norm x 2).trans hx.1

lemma scout_disk (ht : t ∈ times) :
    {x | ‖x‖ ≤ exp (-10 * a.ω - d.κ t)} ⊆ d.scout t := by
  intro x hx
  exact ⟨le_trans hx (by trop [h.exp_κ ht, h.k_one ht]), (norm_le_pi_norm _ _).trans hx⟩

lemma wide (ht : t ∈ times) : raysWide ⊆ d.scout t :=
  (disk_sub (by trop [h.exp_κ ht, h.k_le ht])).trans (h.scout_disk ht)

end Sound
end Script

/-! ## Warp: spatial geometry profile -/

section

variable [FarApart] [Capacity]

/-- The residual factor in the Jacobian, after stretch. -/
def frame (d : Script) (F : Field) (t : 𝓡) (x : AsymptoticVector3) :=
  jac F t x * (d.D t)⁻¹

/-- Spatial controls to maintain on an entire motion `F`.
Crucially, `shape` and `co` are measured after stretch;
all three main controls are cheap (`toll`) away from `swath`. -/
structure Warp (d : Script) (S : Set AsymptoticVector3) (F : Field) : Prop where
  sound : d.Sound
  roomy : Roomy S (Q (-2))
  joint : Joint times S F
  anchor : ∀ x ∈ S, F tDwell x = center + x
  offset : ∀ {t}, t ∈ times →
    Skin S (d.scout t) (fun x => F t x - center) (wi 0.01)
  shape : ∀ {t}, t ∈ times → Skin S (d.scout t) (frame d F t) (toll t)
  co : ∀ {t x y}, t ∈ times → x ∈ S → y ∈ S →
    ‖d.D t *ᵥ (x - y)‖ ≤ toll t * ‖F t x - F t y‖

/-- Incompressible Warp. -/
structure WarpOK (d : Script) (S : Set AsymptoticVector3) (F : Field) : Prop extends Warp d S F where
  det : ∀ {t x}, t ∈ times → x ∈ S → (jac F t x).det = 1

variable {d : Script} {S : Set AsymptoticVector3} {F : Field} {t : 𝓡} {x y : AsymptoticVector3}

namespace Warp

variable (h : Warp d S F)
include h

lemma skin (ht : t ∈ times) : Skin S (d.scout t) (F t) 1 := by
  have s := ((h.offset ht).add (Skin.const center)).mono (b := 1) (by trop [])
  simpa only [sub_add_cancel] using s

lemma wide (ht : t ∈ times) : Skin S raysWide (F t) 1 :=
  (h.skin ht).dirs (h.sound.wide ht)

lemma in_zone (ht : t ∈ times) (hx : x ∈ S) : F t x ∈ zone :=
  zone_iff.mpr (((h.offset ht).norm hx).trans (by trop []))

lemma after {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {u : AsymptoticVector3 → Y} {a : ℝ} (ht : t ∈ times)
    (hu : Skin zone inner u a) :
    Skin S (d.scout t) (fun x => u (F t x)) a := by
  refine hu.comp (h.skin ht).reg ?_ (fun _ hx => h.in_zone ht hx)
  intro x hx
  have hj := (((h.offset ht).jet x hx).mono (show _ ≤ wi 0.009 by trop [])).map
  simpa only [sub_add_cancel] using! hj.add_const center

lemma jac_joint : Joint times S (jac F) :=
  h.joint.jac h.roomy.fits fun _ ht => h.wide ht

lemma regAt (ht : t ∈ times) (hx : x ∈ S) : RegularAt (F t) x :=
  ((h.skin ht).jet x hx).reg

lemma jac_anchor (hx : x ∈ S) : jac F tDwell x = 1 := by
  rw [jac, jacobianWithin_congr (g := fun y => center + y) _]
  · simpa using jacobianWithin_affine 1 0 center x
  exact Filter.mem_of_superset (h.roomy.open.mem_nhds hx) fun y hy => h.anchor y hy

lemma lower (ht : t ∈ times) (hx : x ∈ S) (hy : y ∈ S) :
    Q (-2) * ‖x - y‖ ≤ ‖F t x - F t y‖ := by
  trop [h.co ht hx hy, h.sound.pullback ht (x - y), h.sound.k_le ht]

lemma lip (ht : t ∈ times) (hx : x ∈ S) (hy : y ∈ S) :
    ‖F t x - F t y‖ ≤ Q 2 * ‖x - y‖ := by
  trop [(h.wide ht).lip h.roomy hx hy]

lemma rate (v : Field)
    (hd : ∀ x ∈ S, CTraj v (fun t => F t x) times)
    (hv : ∀ t ∈ times, ∀ y ∈ zone, ‖v t y‖ ≤ old) :
    Rate S raysWide F old :=
  rate_dt h.roomy (fun _ ht => (h.wide ht).mono (by trop [])) h.joint
    (fun t x => v t (F t x)) (fun t ht x hx => (hd x hx).deriv t ht)
    (fun t ht _ hx => hv t ht _ (h.in_zone ht hx))

lemma factor (ht : t ∈ times) (x) : jac F t x = frame d F t x * d.D t :=
  (Matrix.nonsing_inv_mul_cancel_right _ _ (h.sound.unit_D ht)).symm

lemma jac_shape (ht : t ∈ times) :
    Skin S (d.scout t) (jac F t) (toll t * ‖d.k t‖) := by
  rw [funext (h.factor ht)]
  exact ((h.shape ht).matMul (Skin.const _)).mono (by trop [h.sound.budget ht])

lemma jac_skin (ht : t ∈ times) :
    Skin S (d.scout t) (jac F t) (Q 2) :=
  (h.jac_shape ht).mono (by trop [h.sound.k_le ht])

end Warp

namespace WarpOK

variable (h : WarpOK d S F)
include h

lemma unit (ht : t ∈ times) (hx : x ∈ S) : IsUnit (jac F t x).det :=
  (h.det ht hx).symm ▸ isUnit_one

lemma inv_eq (ht : t ∈ times) (hx : x ∈ S) :
    (jac F t x)⁻¹ = (jac F t x).adjugate :=
  inv_of_det_one (h.det ht hx)

lemma det_frame (ht : t ∈ times) (hx : x ∈ S) : (frame d F t x).det = 1 := by
  rw [frame, Matrix.det_mul, h.det ht hx, Matrix.det_nonsing_inv, h.sound.det_D ht]
  simp

lemma shape_inv (ht : t ∈ times) :
    Skin S (d.scout t) (fun x => (frame d F t x)⁻¹) (toll t ^ 2) :=
  (h.shape ht).adj.congr h.roomy.open fun _ hx => inv_of_det_one (h.det_frame ht hx)

lemma inv_shape (ht : t ∈ times) :
    Skin S (d.scout t) (fun x => (jac F t x)⁻¹) (toll t ^ 2 * ‖d.k t‖) := by
  simp only [h.factor ht, Matrix.mul_inv_rev]
  exact ((Skin.const _).matMul (h.shape_inv ht)).mono (by trop [h.sound.budget ht])

lemma inv_skin (ht : t ∈ times) :
    Skin S (d.scout t) (fun x => (jac F t x)⁻¹) (Q 2) :=
  (h.inv_shape ht).mono (by trop [h.sound.k_le ht])

lemma inv_joint : Joint times S (fun t x => (jac F t x)⁻¹) :=
  h.jac_joint.ni.matInv fun _ w => (h.unit w.1 w.2).ne_zero

/-- Moving a vector across times; lose one stretch in total, not two. -/
lemma transition (ht : t ∈ times) {u} (hu : u ∈ uIcc tDwell t) :
    Skin S (d.scout t) (fun x => jac F t x * (jac F u x)⁻¹)
      (e 195 ^ 10 * ‖d.k t‖) := by
  have hu' := times_sub dwell_mem_times ht hu
  have hw := (h.shape_inv hu').dirs (h.sound.scout_anti ht hu)
  have hg := (h.shape ht).matMul ((Skin.const (d.D t * (d.D u)⁻¹)).matMul hw)
  apply Skin.mono (hg.congr h.roomy.open ?_)
  · trop [h.sound.ratio ht hu, h.sound.k_one hu']
  · intro x hx
    simp only [h.factor ht, h.factor hu', Matrix.mul_inv_rev, mul_assoc]

lemma restrict {U} {G : Field} (hm : U ⊆ S) (hr : Roomy U (Q (-2)))
    (he : ∀ t ∈ times, EqOn (G t) (F t) U) :
    WarpOK d U G := by
  have je {t} (ht : t ∈ times) : EqOn (jac G t) (jac F t) U :=
    fun _ hx => jacobianWithin_congr (Filter.mem_of_superset (hr.open.mem_nhds hx) (he t ht))
  exact {
    sound := h.sound
    roomy := hr
    joint := (h.joint.mono Subset.rfl hm).congr he
    anchor := fun _ hx => (he _ dwell_mem_times hx).trans (h.anchor _ (hm hx))
    offset := fun ht =>
      ((h.offset ht).restrict hm).congr hr.open (fun _ hx => by rw [he _ ht hx])
    shape := fun ht =>
      ((h.shape ht).restrict hm).congr hr.open (fun _ hx => by rw [frame, frame, je ht hx])
    co := fun ht hx hy => by
      rw [he _ ht hx, he _ ht hy]
      exact h.co ht (hm hx) (hm hy)
    det := fun ht hx => by rw [je ht hx, h.det ht (hm hx)]
  }

end WarpOK

end

/-!
## The prescribed CW chart is the first warp

Read off the geometry and glue its two trajectory descriptions at the turn.
-/

variable [Capacity]

/-- CW sweep chart, in Scope coordinates. -/
def Script.X (d : Script) := move d.chart

namespace Script.Sound

variable [FarApart] {d : Script} (h : d.Sound) {t : 𝓡} {x y : AsymptoticVector3}
include h

lemma chart_regularAt (ht : t ∈ times) (hx : x ∈ deck) :
    RegularAt (d.chart t) (axesᵀ *ᵥ x) :=
  (h.sweep.reg t ht).regAt ((isOpen_aperture _).mem_nhds (h.slot hx))

lemma X_reg (ht : t ∈ times) : RegularOn (d.X t) deck :=
  regular_loc.after ((h.sweep.reg t ht).comp
    (RegularOn.id.clm (mv axesᵀ)) (fun _ hx => h.slot hx))

lemma X_loc (ht : t ∈ times) (hx : x ∈ deck) :
    ‖d.X t x - center‖ ≤ wi 0.01 := by
  rw [X, move, loc, add_sub_cancel_left, norm_axes_mulVec]
  exact h.sweep.loc t ht _ (h.slot hx)

open Metric

/-- Per-phase controls in CW format. -/
private lemma raw (ht : t ∈ times) (hx : x ∈ deck) (hy : y ∈ deck) :
    let v := axesᵀ *ᵥ x
    let w := axesᵀ *ᵥ y
    JetBound (closedBall 0 (toll t)⁻¹)
      (d.chart t ∘ stretch (d.k t)⁻¹) (stretch (d.k t) v) 1 ∧
    ‖stretch (d.k t) v - stretch (d.k t) w‖ ≤ toll t * ‖d.chart t v - d.chart t w‖ := by
  intro v w
  have hv := h.slot hx
  have hw := h.slot hy
  have hn := (isOpen_aperture _).mem_nhds hv
  rcases phases ht with f | f | f | f
  · have hs := h.sweep.approach t f
    rw [h.k_down f, cheap_approach f]
    exact ⟨hs.jet _ hv, hs.co hv hw⟩
  · rw [cheap_dwell f, d.k_middle (dwell_middle f), inv_one, stretch_one]
    have he := h.sweep.dwell t f
    have hs := h.good.dwell.side
    exact ⟨(hs.jet t f _ (deck_side hx)).congr (Filter.mem_of_superset hn he), by
      rw [he hv, he hw]
      exact (hs.bilip t f (deck_side hx) (deck_side hy)).2⟩
  · have fm : t ∈ Shear.window := ⟨f.1.le, f.2.le⟩
    rw [toll, ite_eq_left f, d.k_middle (shear_middle fm), inv_one, stretch_one]
    obtain ⟨G, hs, hag⟩ := h.sweep.shear
    have he := hag t fm
    constructor
    · have jet := hs.jet t fm _ (h.tube hx)
      exact ((jet.congr (Filter.mem_of_superset hn he)).mono (by trop [])).mono_set
        fun _ hy => (mem_closedBall_zero_iff.mp hy).trans (by trop [])
    · rw [he hv, he hw]
      exact (hs.bilip t fm (h.tube hx) (h.tube hy)).2
  · have hs := h.sweep.depart t f
    rw [h.k_up f, cheap_depart f]
    exact ⟨hs.jet _ hv, hs.co hv hw⟩

lemma X_co (ht : t ∈ times) (hx : x ∈ deck) (hy : y ∈ deck) :
    ‖d.D t *ᵥ (x - y)‖ ≤ toll t * ‖d.X t x - d.X t y‖ := by
  rw [X, move, move, loc_sub, norm_axes_mulVec]
  have co := (h.raw ht hx hy).2
  rw [stretch_axes, stretch_axes, ← Matrix.mulVec_sub, norm_axesT_mulVec,
    ← Matrix.mulVec_sub] at co
  exact co

/-- Additional directions accessible from CW estimates, small after stretch. -/
private def cap (d : Script) (t : 𝓡) :=
  {x : AsymptoticVector3 | ‖d.D t *ᵥ x‖ ≤ (toll t)⁻¹}

private lemma scout_cap (ht : t ∈ times) : d.scout t ⊆ cap d t :=
  fun _ hx => (h.scout_D ht hx).trans (by trop [])

private lemma rich (ht : t ∈ times) (hx : x ∈ deck) :
    JetBound (cap d t) (d.X t) x 1 := by
  let L := (mv axesᵀ).comp (mv (d.D t))
  have e y : stretch (d.k t) (axesᵀ *ᵥ y) = L y := stretch_axes ..
  have r := (h.raw ht hx hx).1
  rw [e] at r
  have hm : MapsTo L (cap d t) (closedBall 0 (toll t)⁻¹) := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    change ‖axesᵀ *ᵥ _‖ ≤ _
    rwa [norm_axesT_mulVec]
  have j : JetBound (cap d t) (fun y => d.chart t (axesᵀ *ᵥ y)) x 1 := by
    simpa only [Function.comp_def, ← e, stretch_inv (h.k_pos ht).ne']
      using r.comp_linear L hm
  exact ((JetBound.const center).add ((JetBound.const axes).mulVec j)).mono (by trop [])

lemma X_offset (ht : t ∈ times) :
    Skin deck (d.scout t) (fun y => d.X t y - center) (wi 0.01) := by
  refine ⟨(h.X_reg ht).sub (.const _), fun x hx => ?_⟩
  have j := (h.rich ht hx).sub (JetBound.const center)
  apply JetBound.of_dirDerivWithin j.reg (h.X_loc ht hx)
  intro v hv
  refine ((j.dirDerivWithin_of_cost v (r := wi 0.01) (by trop []) ?_).mono_set
    (h.scout_cap ht)).mono (by trop [])
  intro c hc
  change ‖_ *ᵥ (c • v)‖ ≤ _
  rw [Matrix.mulVec_smul]
  trop [h.scout_D ht hv, hc]

lemma X_shape (ht : t ∈ times) :
    Skin deck (d.scout t) (frame d d.X t) (toll t) := by
  refine ⟨((h.X_reg ht).jacobianWithin_univ open_deck).matMul (.const _), fun x hx => ?_⟩
  refine JetBound.of_entry (by trop []) (fun i j => ?_)
  let v := (d.D t)⁻¹ *ᵥ asymptoticUnitVec j
  have eq y : frame d d.X t y i j = dirDerivWithin univ v (d.X t) y i := by
    unfold v
    rw [frame, jac, ← jacobianWithin_mulVec, Matrix.mulVec_mulVec, mulVec_asymptoticUnitVec]
    rfl
  simp only [eq]
  refine ((((h.rich ht hx).dirDerivWithin_of_cost v (r := toll t) (by trop []) ?_).apply i).mono_set
    (h.scout_cap ht)).mono (one_mul _).le
  intro c hc
  change ‖d.D t *ᵥ (c • ((d.D t)⁻¹ *ᵥ asymptoticUnitVec j))‖ ≤ _
  rw [Matrix.mulVec_smul, mulVec_inv _ (h.unit_D ht), norm_smul, hc, norm_asymptoticUnitVec, mul_one]

lemma X_joint : Joint times deck d.X :=
  regular_loc.ni.after (Joint.app h.sweep.ni NearlyInternalOn.id.fst
    (NearlyInternalOn.id.snd.clm (mv axesᵀ)) fun _ w => ⟨w.1, h.slot w.2⟩)

lemma warp : WarpOK d deck d.X where
  sound := h
  roomy := deck_roomy
  joint := h.X_joint
  anchor x hx := by
    rw [X, move, h.sweep.dwell _ dwell_left (h.slot hx),
      h.good.dwell.side.start (deck_side hx), id_eq, loc, axes_axesT]
  offset := h.X_offset
  shape := h.X_shape
  co := h.X_co
  det ht hx := by
    rw [jac, X, jacobianWithin_move (h.chart_regularAt ht hx), Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, det_axes, h.sweep.det _ ht _ (h.slot hx), one_mul, one_mul]

lemma chart_traj {x} (hx : x ∈ aperture d.base.Q) :
    CTraj d.predicted (fun t => d.chart t x) times := by
  apply CTraj.Icc_union (b := tTurn)
  · refine (h.sweep.pre x hx).congr_field (fun t ht => h.predicted_left ht.2 ?_)
    exact (h.sweep.loc t ⟨ht.1, ht.2.trans turn_pack.le⟩ _ hx).trans (by trop [])
  · exact (h.sweep.sw x hx).congr_field fun t ht => by rw [predicted_right ht.1]

lemma X_traj (hx : x ∈ deck) : CTraj d.pred (fun t => d.X t x) times := by
  refine ⟨h.X_joint.curve hx, fun t ht => ?_⟩
  rw [pred, wind, X, move, out_loc]
  exact ((mv axes).hasFDerivAt.comp_hasDerivWithinAt t
    ((h.chart_traj (h.slot hx)).deriv t ht)).const_add center

lemma X_rate : Rate deck raysWide d.X old :=
  h.warp.rate d.pred (fun _ hx => h.X_traj hx)
    (fun _ ht _ hy => (h.skin_pred ht).norm hy)

open Filter

/-- Chain rule along the chart, jointly varying time and label.
The mixed remainder is higher order by spatial Lipschitz for
the time difference. -/
lemma along (ht : t ∈ times) {w : 𝓡 → AsymptoticVector3}
    {v : AsymptoticVector3} (wm : MapsTo w times deck)
    (wd : HasDerivWithinAt w v times t) :
    HasDerivWithinAt (fun s => d.X s (w s))
      (d.pred t (d.X t (w t)) + jac d.X t (w t) *ᵥ v) times t := by
  let F := d.X
  let R s := (F s - F t) (w s) - (F s - F t) (w t)
  have z : HasDerivWithinAt R 0 times t := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have e : ∀ᶠ s in 𝓝[times] t, old / Q (-2) * ‖w s - w t‖ < c := by
      have i := continuousWithinAt_const (b := old / Q (-2)) |>.mul
        (wd.continuousWithinAt.sub (continuousWithinAt_const (b := w t))).norm
      exact i.tendsto.eventually (gt_mem_nhds (by simpa))
    filter_upwards [self_mem_nhdsWithin, e] with s hs hi
    rw [smul_zero, sub_zero, show R t = 0 from sub_self _, sub_zero]
    exact ((h.X_rate.sub ht hs).lip deck_roomy (wm hs) (wm ht)).trans (by trop [hi])
  have dy := (h.warp.regAt ht (wm ht)).diff.hasFDerivAt.comp_hasDerivWithinAt t wd
  have dt := ((h.X_traj (wm ht)).deriv t ht).sub_const (d.X t (w t))
  rw [jac, jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ, ← zero_add (_ + _)]
  refine (z.add (dt.add dy)).congr_of_mem ?_ ht
  intro s _
  simp only [R, F, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
  abel

end Script.Sound

/-! ## Residual drift

Relabel to correct the velocity of `X`. Despite losses up to Q
powers the drift is very small even in scout directions.
-/

namespace Film

variable [FarApart] {c : Scene} (f : Film c) {t : 𝓡}

def error : Field := f.v - c.pred

/-- Velocity residual pulled back along the sweep chart. -/
def drift : Field :=
  fun t x => (jac c.X t x)⁻¹ *ᵥ f.error t (c.X t x)

include f

lemma script : c.toScript.Sound := f.sound.toSound

lemma warp : WarpOK c.toScript deck c.X := f.script.warp

lemma error_skin (ht : t ∈ times) : Skin zone inner (f.error t) (V (-0.93)) :=
  ((f.vel.skin ht).sub (f.script.skin_pred ht)).charge zone_roomy (f.forecast t ht)

lemma error_joint : Joint times zone f.error :=
  f.vel.reg.ni.onSet.sub f.script.joint_pred.ni

lemma drift_joint : Joint times deck f.drift :=
  f.warp.inv_joint.ni.mulVec
    (f.error_joint.after f.warp.joint (fun _ ht _ hx => f.warp.in_zone ht hx)).ni

lemma drift_skin (ht : t ∈ times) :
    Skin deck (c.scout t) (f.drift t) (V (-0.92)) :=
  ((f.warp.inv_skin ht).mulVec (f.warp.after ht (f.error_skin ht))).mono (by trop [])

lemma drift_lip (ht : t ∈ times) {x y} (hx : x ∈ deck) (hy : y ∈ deck) :
    ‖f.drift t x - f.drift t y‖ ≤ V (-0.91) * ‖x - y‖ :=
  (((f.drift_skin ht).dirs (f.script.wide ht)).lip deck_roomy hx hy).trans (by trop [])

lemma along {w : 𝓡 → AsymptoticVector3} (wm : MapsTo w times deck) (wd : CTraj f.drift w times) :
    CTraj f.v (fun t => c.X t (w t)) times := by
  refine ⟨f.warp.joint.app .id wd.ni (fun _ ht => ⟨ht, wm ht⟩), fun t ht => ?_⟩
  have h := f.script.along ht wm (wd.deriv t ht)
  rwa [drift, mulVec_inv _ (f.warp.unit ht (wm ht)),
    error, Pi.sub_apply, Pi.sub_apply, add_sub_cancel] at h

end Film

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
