module

public import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Implicit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Scalar lines and stretches

For loop arclength, axial and tip coordinates. Elementary facts for a
regular map of the scalar line with specified derivative (`Line`).
`Road` adds positivity of derivative and surjectivity. Including
inverse regularity with parameters, jet estimates in both directions.

Three ways of building stretches:
* primitive of a positive function with unit lower bound
* bounded perturbation of the identity with positive derivative
* lift of a circle diffeomorphism (`TurnLift`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.ScalarLine

open Set Filter Function
open scoped FastCol Topology

variable [Scale]

/-- Ball of allowed directions. -/
abbrev dirs {X : Type*} [Norm X] (a : ℝ) : Set X := {v | ‖v‖ ≤ a}

section

/-- A regular scalar map and specified derivative. -/
structure Line (f d : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  hd : ∀ x, HasDerivAt f (d x) x

variable {f d : 𝓡 → 𝓡}

theorem mk_line (h : Regular f) : Line f (deriv f) :=
  ⟨h, fun _ => (h.regAt univ_mem).diff.hasDerivAt⟩

namespace Line

theorem mvt (h : Line f d) {x y} (hxy : x ≤ y) :
    ∃ z ∈ Icc x y, f y - f x = d z * (y - x) :=
  h.reg.ni.onSet.mvt_Icc hxy (fun x _ => h.hd x)

theorem mvt' (h : Line f d) (x y) :
    ∃ z ∈ uIcc x y, f y - f x = d z * (y - x) :=
  h.reg.ni.onSet.mvt (fun x _ => h.hd x)

theorem mono (h : Line f d) (hd : ∀ x, 0 ≤ d x) : Monotone f :=
  fun _ _ hab => h.reg.ni.onSet.le_of_deriv_nonneg hab fun x _ => ⟨_, h.hd x, hd x⟩

theorem strict (h : Line f d) (hd : ∀ x, 0 < d x) : StrictMono f :=
  fun _ _ hab => h.reg.ni.onSet.lt_of_deriv_pos hab fun x _ => ⟨_, h.hd x, hd x⟩

theorem dirDerivWithin_eq (h : Line f d) (v : 𝓡) : dirDerivWithin univ v f = fun x => v * d x := by
  funext x
  rw [dirDerivWithin_as_smul_deriv, (h.hd x).deriv, smul_eq_mul]

theorem dirDerivWithin_one (h : Line f d) :
    dirDerivWithin univ 1 f = d := by simp [h.dirDerivWithin_eq]

theorem regular_d (h : Line f d) : Regular d :=
  h.dirDerivWithin_one ▸ h.reg.cd uniqueDiffOn_univ 1

variable {a b c : ℝ} {x : 𝓡}

theorem jetNorm (h : Line f d) (j : JetBound (dirs a) d x b)
    (hx : ‖f x‖ ≤ c) (hc : a * b ≤ c) : JetBound (dirs a) f x c :=
  JetBound.of_deriv h.reg.atPoint j (Eventually.of_forall h.hd) hx fun _ hv =>
    (mul_le_mul_of_nonneg_right hv j.nonneg).trans hc

theorem sub_const (h : Line f d) (z : 𝓡) : Line (fun x => f x - z) d :=
  ⟨h.reg.sub (.const z), fun x => (h.hd x).sub_const _⟩

theorem jetNorm_map (h : Line f d) (j : JetBound (dirs a) d x b)
    (hc : a * b ≤ c) (hc' : 0 ≤ c) : PositiveOrderJetBound (dirs a) f x (dirs c) := by
  have jm := (h.sub_const (f x)).jetNorm j (by simpa using hc') hc
  simpa using jm.map.add_const (f x)

theorem jetNorm_d (h : Line f d) (j : JetBound (dirs a) f x b) (ha : 0 < a) :
    JetBound (dirs a) d x (b / a) := by
  simpa [h.dirDerivWithin_one] using j.map.dirDerivWithin_ball ha 1

theorem odd (h : Line f d) (h0 : f 0 = 0) (he : ∀ x, d (-x) = d x) (x) :
    f (-x) = - f x := by
  have hc : Line (fun x => f (-x) + f x) (fun _ => 0) := by
    refine ⟨(h.reg.after (RegularOn.id.neg)).add h.reg, fun y => ?_⟩
    apply (((h.hd _).comp y (hasDerivAt_id' y).neg).add (h.hd y)).congr_deriv
    simp [he]
  obtain ⟨_, _, e⟩ := hc.mvt' 0 x
  simpa [h0, ← eq_neg_iff_add_eq_zero] using e

end Line

def prim (f : 𝓡 → 𝓡) (x : 𝓡) : 𝓡 := intervalIntegral 0 x f

@[simp] theorem prim_zero (f : 𝓡 → 𝓡) : prim f 0 = 0 := by simp [prim]

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

theorem prim_regular {f : X → 𝓡 → 𝓡} {x : X → 𝓡}
    (hf : Regular fun p : X × 𝓡 => f p.1 p.2) (hx : Regular x) :
    Regular fun p => prim (f p) (x p) :=
  RegularOn.ci (f := f) (hf.mono (subset_univ _)) (.const 0) hx
    (.of_isOpen isOpen_univ) uniqueDiffOn_univ

theorem prim_line (hf : Regular f) : Line (prim f) f :=
  ⟨regular_intervalIntegral_right hf _, hasDerivAt_intervalIntegral hf.ni _⟩

end

/-- An increasing function fixing zero, expanding by at least a given factor
on a ball: its image contains the corresponding ball. -/
theorem image_contains {f : 𝓡 → 𝓡} (hf : NearlyInternal f) (hf0 : f 0 = 0) {A B : ℝ} (hB : 0 < B)
    (hm : MonotoneOn f {x | ‖x‖ < A}) (he : ∀ x, ‖x‖ < A → B * ‖x‖ ≤ ‖f x‖)
    {y} (hy : ‖y‖ < B * A) :
    ∃ x, ‖x‖ < A ∧ f x = y := by
  obtain ⟨r, L, U⟩ := exists_between ((div_lt_iff₀' hB).mpr hy)
  have rpos : 0 < r := lt_of_le_of_lt (by positivity) L
  obtain ⟨h, hp, E⟩ := exists_col_pos rpos
  have z : ‖(0 : 𝓡)‖ < A := norm_zero.trans_lt (rpos.trans U)
  have u := E.trans_lt U
  have l := (norm_neg h).trans_lt u
  have hi : y < f h :=
    col_lt (hf0 ▸ hm z u hp.le)
      (lt_of_lt_of_le (E.symm ▸ (div_lt_iff₀' hB).mp L) (he _ u))
  have lo : f (-h) < y := by
    refine neg_lt_neg_iff.mp (col_lt (neg_nonneg.mpr
      (hf0 ▸ hm l z (neg_nonpos.mpr hp.le))) ?_)
    rw [norm_neg, norm_neg]
    exact lt_of_lt_of_le (by rw [norm_neg, E]; exact (div_lt_iff₀' hB).mp L) (he _ l)
  obtain ⟨x, hx, e⟩ := hf.onSet.ivt (Icc_subset_uIcc ⟨lo.le, hi.le⟩)
  exact ⟨x, (col_between_max hx).trans_lt (max_lt l u), e⟩

/-- Scalar diffeomorphisms (strictly increasing and onto). -/
structure Road (f d : 𝓡 → 𝓡) : Prop extends Line f d where
  pos : ∀ x, 0 < d x
  surj : Surjective f

namespace Road
variable {f d : 𝓡 → 𝓡}

theorem strict (h : Road f d) : StrictMono f := h.toLine.strict h.pos

theorem bij (h : Road f d) : Bijective f := ⟨h.strict.injective, h.surj⟩

theorem left (h : Road f d) (x) : invFun f (f x) = x := leftInverse_invFun h.bij.1 x
theorem right (h : Road f d) (y) : f (invFun f y) = y := rightInverse_invFun h.bij.2 y

theorem inv_add (h : Road f d) {a b : 𝓡} (hp : ∀ x, f (x + a) = f x + b) (y) :
    invFun f (y + b) = invFun f y + a :=
  h.bij.1 (by rw [h.right, hp, h.right])

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {F : X → 𝓡 → 𝓡}

theorem dirDerivWithin_right (hr : Regular (uncurry F)) {x} (h : Road (F x) d) (y v) :
    dirDerivWithin univ (0, v) (uncurry F) (x, y) = v * d y := by
  rw [← (hr.regAt univ_mem).dirDerivWithin_right]
  exact congrFun (h.dirDerivWithin_eq v) y

variable [ModelVectorSpace X X₀] {D : X → 𝓡 → 𝓡}

theorem regular_joint (hr : Regular (uncurry F)) (h : ∀ x, Road (F x) (D x)) :
    Regular fun p : X × 𝓡 => invFun (F p.1) p.2 := by
  rw [Regular, ← univ_prod_univ]
  refine (hr.mono (subset_univ _)).invFun_fiber .univ (fun x _ => (h x).bij) ?_
  exact fun x _ y => bijective_fderiv_of_deriv_ne (by
    rw [((h x).hd y).deriv]
    exact ((h x).pos y).ne')

theorem regular_solve {g : X → 𝓡}
    (hr : Regular (uncurry F)) (h : ∀ x, Road (F x) (D x)) (hg : Regular g) :
    Regular fun x => invFun (F x) (g x) :=
  (regular_joint hr h).after (RegularOn.id.prod hg)

end

theorem regular_inv (h : Road f d) : Regular (invFun f) :=
  regular_solve (F := fun _ => f) (h.reg.after RegularOn.id.snd) (fun _ => h) .id

theorem inverse (h : Road f d) :
    Road (invFun f) (fun y => (d (invFun f y))⁻¹) where
  reg := h.regular_inv
  hd _ := (h.hd _).of_local_left_inverse (h.regular_inv.regAt univ_mem).diff.continuousAt
    (h.pos _).ne' (Eventually.of_forall h.right)
  pos _ := inv_pos.mpr (h.pos _)
  surj := fun x => ⟨_, h.left x⟩

theorem comp {g e : 𝓡 → 𝓡} (h : Road f d) (k : Road g e) :
    Road (fun x => f (g x)) (fun x => d (g x) * e x) where
  reg := h.reg.after k.reg
  hd _ := (h.hd _).comp _ (k.hd _)
  pos _ := mul_pos (h.pos _) (k.pos _)
  surj := h.surj.comp k.surj

theorem norm_pos (h : Road f d) (x) : 0 < ‖d x‖ :=
  norm_pos_iff.mpr (h.pos x).ne'

/-- From reciprocal dilation scale to scale 1: jets of the map itself
from controlling the dilation. -/
theorem jetNorm_unit (h : Road f d) {x} (hj : JetBound (dirs ‖d x‖⁻¹) d x ‖d x‖) :
    PositiveOrderJetBound (dirs ‖d x‖⁻¹) f x (dirs 1) :=
  h.toLine.jetNorm_map hj (inv_mul_cancel₀ (h.norm_pos _).ne').le zero_le_one

/-- Turn around a `PositiveOrderJetBound` estimate when the scales
match up exactly under the linearization. -/
theorem jetNorm_inv_scale (h : Road f d) (y) {a b : ℝ} (hb : 0 ≤ b)
    (he : a * ‖d (invFun f y)‖ = b)
    (hf : PositiveOrderJetBound (dirs a) f (invFun f y) (dirs b)) :
    PositiveOrderJetBound (dirs b) (invFun f) y (dirs a) := by
  have hz : (0 : 𝓡) ∈ dirs b := norm_zero.trans_le hb
  refine PositiveOrderJetBound.of_comp h.regular_inv.atPoint hf.reg ?_ hz
    (fun _ h₁ _ h₂ => um_sub h₁ h₂)
    (fun ws hw hn => hf.maps ws hw (by rintro rfl; cases hn)) ?_
  · rw [show f ∘ invFun f = fun s => s from funext h.right]
    exact PositiveOrderJetBound.id hz Subset.rfl
  intro w hw
  rw [h.dirDerivWithin_eq, dirs, mem_ofPred, norm_mul, ← he,
    mul_le_mul_iff_left₀ (h.norm_pos _)] at hw
  exact hw

theorem jetNorm_inv (h : Road f d) (y)
    (hf : PositiveOrderJetBound (dirs ‖d (invFun f y)‖⁻¹) f (invFun f y) (dirs 1)) :
    PositiveOrderJetBound (dirs 1) (invFun f) y (dirs ‖d (invFun f y)‖⁻¹) :=
  h.jetNorm_inv_scale y zero_le_one (inv_mul_cancel₀ (h.norm_pos _).ne') hf

end Road

variable {f d : 𝓡 → 𝓡}

/-- Bounded displacement. -/
theorem Line.road (h : Line f d) (hp : ∀ x, 0 < d x) (disp : ∀ x, ‖f x - x‖ ≤ 1) :
    Road f d := by
  refine ⟨h, hp, fun y => ?_⟩
  obtain ⟨r, hr, big⟩ := exists_col_pos_gt 1
  have hi (x) : f x - x ≤ r := (col_lt hr.le ((disp x).trans_lt big)).le
  have lo (x) : x - f x ≤ r :=
    (col_lt hr.le (by rw [norm_sub_rev]; exact (disp x).trans_lt big)).le
  have a : f (y - r) ≤ y := by simpa using sub_le_iff_le_add'.mp (hi (y - r))
  have b : y ≤ f (y + r) := by simpa using sub_le_iff_le_add'.mp (lo (y + r))
  obtain ⟨x, _, e⟩ := h.reg.ni.onSet.ivt (Icc_subset_uIcc ⟨a, b⟩)
  exact ⟨x, e⟩

/-- With a unit lower bound on norm of the derivative. -/
theorem prim_expand (h : Regular d) (hl : ∀ x, 1 ≤ ‖d x‖) (x) : ‖x‖ ≤ ‖prim d x‖ := by
  obtain ⟨y, _, hy⟩ := (prim_line h).mvt' 0 x
  rw [prim_zero, sub_zero, sub_zero] at hy
  rw [hy, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (hl y)

theorem road_prim (h : Regular d) (hp : ∀ x, 0 < d x) (hl : ∀ x, 1 ≤ ‖d x‖) :
    Road (prim d) d := by
  refine ⟨prim_line h, hp, fun y => ?_⟩
  obtain ⟨x, _, e⟩ := image_contains (prim_line h).reg.ni (prim_zero d) zero_lt_one
    (((prim_line h).strict hp).monotone.monotoneOn _)
    (fun x _ => (one_mul _).trans_le (prim_expand h hl x))
    (by simp : ‖y‖ < 1 * (‖y‖ + 1))
  exact ⟨x, e⟩

end AsymptoticField.ScalarLine

namespace AsymptoticField
open Set Function
open scoped FastCol

variable [Scale]

/-- Lift of an orientation-preserving circle diffeomorphism. -/
structure TurnLift (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  step (x) : f (x + 1) = f x + 1
  pos (x) : 0 < deriv f x

namespace TurnLift

variable {f : 𝓡 → 𝓡} (h : TurnLift f)
include h

theorem add (x) {k} (hk : k ∈ cInt) : f (x + k) = f x + k :=
  have hp : Periodic (fun x => f x - x) 1 := fun _ => by simp [h.step]
  sub_left_inj.mp ((periodic_cInt_one (h.reg.ni.sub .id) hp hk x).trans
    (add_sub_add_right_eq_sub ..).symm)

theorem onto : Surjective f := by
  intro y
  let k := cfloor (y - f 0)
  have hk := h.add 0 (cfloor_mem (y - f 0))
  rw [zero_add] at hk
  have hm : y ∈ Icc (f k) (f (k + 1)) := by
    rw [h.step, hk, add_assoc]
    exact ⟨le_sub_iff_add_le'.mp (cfloor_le _), sub_le_iff_le_add'.mp (lt_cfloor_add_one _).le⟩
  obtain ⟨x, _, e⟩ := h.reg.ni.onSet.ivt (Icc_subset_uIcc hm)
  exact ⟨x, e⟩

theorem road : ScalarLine.Road f (deriv f) := ⟨ScalarLine.mk_line h.reg, h.pos, h.onto⟩

theorem inv : TurnLift (invFun f) where
  reg := h.road.regular_inv
  step _ := h.road.bij.1 (by rw [h.step, h.road.right, h.road.right])
  pos _ := (h.road.inverse.hd _).deriv ▸ h.road.inverse.pos _

end TurnLift
end AsymptoticField

end

end OAI.Analysis
