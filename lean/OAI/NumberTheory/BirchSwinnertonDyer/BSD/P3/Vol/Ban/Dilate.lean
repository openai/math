module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P3.Vol.Ban
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]
variable (X : Ban 𝕜 P) (A B : X.obj.Part) {U : P.C} {Y : Ban 𝕜 P}
variable {r s : ℝ}

/-- Dilation by a real factor. -/
@[expose] def dilate (r : ℝ) (A : X.obj.Part) : X.obj.Part :=
  A.image (X.scalar r)

/-- A real convex balanced part. -/
structure IsDisk (A : X.obj.Part) : Prop where
  neg : -A = A
  convex : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s →
    X.dilate r A + X.dilate s A ≤ X.dilate (r + s) A

@[simp] theorem dilate_one : X.dilate 1 A = A := by simp [dilate]

@[simp] theorem dilate_bot (r : ℝ) : X.dilate r ⊥ = ⊥ := Part.image_bot _

@[simp] theorem dilate_zero : X.dilate 0 A = ⊥ := by
  unfold dilate
  rw [RCLike.ofReal_zero, Scalars.zero]
  exact le_bot_iff.mp (Part.image_le_iff.mpr (by simp))

theorem dilate_mul (r s : ℝ) : X.dilate (r*s) A = X.dilate r (X.dilate s A) := by
  unfold dilate
  rw [RCLike.ofReal_mul, Scalars.mul, Part.image_comp]

theorem dilate_mono (r : ℝ) : Monotone (X.dilate r) :=
  fun _ _ h => Part.image_mono _ h

theorem dilate_add (r : ℝ) :
    X.dilate r (A+B) = X.dilate r A + X.dilate r B :=
  Part.image_add ..

theorem dilate_neg (r : ℝ) :
    X.dilate r (-A) = -X.dilate r A :=
  Part.image_neg ..

theorem dilate_neg_factor (r : ℝ) :
    X.dilate (-r) A = -X.dilate r A := by
  unfold dilate; rw [RCLike.ofReal_neg, Scalars.neg, Part.image_neg_hom]

theorem dilate_sub (r : ℝ) :
    X.dilate r (A-B) = X.dilate r A - X.dilate r B :=
  Part.image_sub ..

theorem dilate_image (f : X ⟶ Y) (r : ℝ) :
    Y.dilate r (A.image f.hom) = (X.dilate r A).image f.hom := by
  unfold dilate; rw [← Part.image_comp, ← Part.image_comp, f.comm]

theorem dilate_ball_abs (r s : ℝ) : X.dilate r (X.ball s) = X.ball (|r| * s) := by
  simpa [dilate] using X.gauge.image_ball_scalar (r : 𝕜) s

theorem dilate_ball (hr : 0 ≤ r) (s : ℝ) : X.dilate r (X.ball s) = X.ball (r*s) := by
  rw [dilate_ball_abs, abs_of_nonneg hr]

theorem mem_dilate (r : ℝ) {x : X.obj U} (hx : A x) :
    X.dilate r A (X.scalar r x) :=
  Part.mem_image _ hx

theorem dilate_add_factor_le (r s : ℝ) :
    X.dilate (r+s) A ≤ X.dilate r A + X.dilate s A := by
  apply Part.image_le_iff.mpr
  intro U x hx
  rw [RCLike.ofReal_add, Scalars.add]
  exact Part.mem_add (X.mem_dilate A r hx) (X.mem_dilate A s hx)

theorem dilate_inv_cancel (hr : r ≠ 0) :
    X.dilate r⁻¹ (X.dilate r A) = A := by
  rw [← dilate_mul, inv_mul_cancel₀ hr, dilate_one]

theorem dilate_inv_cancel' (hr : r ≠ 0) :
    X.dilate r (X.dilate r⁻¹ A) = A := by
  rw [← dilate_mul, mul_inv_cancel₀ hr, dilate_one]

theorem dilate_le_iff (hr : r ≠ 0) :
    X.dilate r A ≤ B ↔ A ≤ X.dilate r⁻¹ B :=
  ⟨fun h => by rw [← X.dilate_inv_cancel A hr]; exact X.dilate_mono _ h,
    fun h => by rw [← X.dilate_inv_cancel' B hr]; exact X.dilate_mono _ h⟩

theorem le_dilate_iff (hr : r ≠ 0) :
    A ≤ X.dilate r B ↔ X.dilate r⁻¹ A ≤ B := by
  rw [dilate_le_iff _ _ _ (inv_ne_zero hr), inv_inv]

theorem dilate_eq_preimage (hr : r ≠ 0) :
    X.dilate r A = A.preimage (X.scalar (r⁻¹ : ℝ)) := by
  refine eq_of_forall_le_iff fun _ => ?_
  rw [le_dilate_iff _ _ _ hr, ← Part.image_le_iff_le_preimage]
  rfl

theorem dilate_inf (r : ℝ) :
    X.dilate r (A ⊓ B) = X.dilate r A ⊓ X.dilate r B := by
  by_cases hr : r = 0
  · simp [hr]
  simp_rw [X.dilate_eq_preimage _ hr, Part.preimage_inf]

theorem dilate_preimage_le (r : ℝ) (f : Y ⟶ X) :
    Y.dilate r (A.preimage f.hom) ≤ (X.dilate r A).preimage f.hom := by
  rw [← Part.image_le_iff_le_preimage, ← dilate_image]
  exact X.dilate_mono _ (Part.image_le_iff_le_preimage.mpr le_rfl)

theorem dilate_preimage (hr : r ≠ 0) (f : Y ⟶ X) :
    Y.dilate r (A.preimage f.hom) = (X.dilate r A).preimage f.hom := by
  rw [Y.dilate_eq_preimage _ hr, X.dilate_eq_preimage _ hr,
    ← Part.preimage_comp, ← Part.preimage_comp, f.comm]

theorem h_dilate_le (r : ℝ) : h (X.dilate r A) (X.dilate r B) ≤ h A B :=
  h_image_le ..

theorem h_dilate (hr : r ≠ 0) : h (X.dilate r A) (X.dilate r B) = h A B :=
  le_antisymm (X.h_dilate_le ..) (by
    simpa only [X.dilate_inv_cancel _ hr] using
      X.h_dilate_le (X.dilate r A) (X.dilate r B) r⁻¹)

theorem isDisk_bot : X.IsDisk ⊥ where
  neg := Part.neg_bot
  convex := by simp

theorem isDisk_ball (t : ℝ) : X.IsDisk (X.ball t) := by
  rcases le_total t 0 with ht|ht
  · rw [ball, X.gauge.ball_nonpos ht]; exact X.isDisk_bot
  refine ⟨X.gauge.neg_ball t, fun {r s} hr hs => ?_⟩
  rw [X.dilate_ball hr, X.dilate_ball hs, X.dilate_ball (add_nonneg hr hs), add_mul]
  exact X.gauge.add_ball (mul_nonneg hr ht) (mul_nonneg hs ht)

variable {X A B}

theorem Space.dilate_part_le (S : X.Space) (r : ℝ) :
    X.dilate r S.part ≤ S.part :=
  Part.image_le_iff.mpr (fun _ _ hx => S.stable.scalar_mem _ hx)

theorem Space.dilate_part (S : X.Space) (hr : r ≠ 0) :
    X.dilate r S.part = S.part :=
  le_antisymm (S.dilate_part_le _) ((X.le_dilate_iff _ _ hr).mpr (S.dilate_part_le _))

private theorem conv {A : X.obj.Part} (hn : -A = A)
    (hc : ∀ {r s : ℝ}, 0 < r → 0 < s →
      X.dilate r A + X.dilate s A ≤ X.dilate (r + s) A) :
    X.IsDisk A :=
  ⟨hn, fun hr hs => by
    rcases hr.eq_or_lt with rfl|hr; · simp
    rcases hs.eq_or_lt with rfl|hs; · simp
    exact hc hr hs⟩

theorem Space.isDisk (S : X.Space) : X.IsDisk S.part := by
  refine conv S.sub.isGroup_part.neg_eq fun hr hs => ?_
  rw [S.dilate_part hr.ne', S.dilate_part hs.ne',
    S.dilate_part (add_pos hr hs).ne']
  exact S.sub.part_add_self.le

theorem isDisk_top (X : Ban 𝕜 P) : X.IsDisk ⊤ := by
  rw [← Space.part_top (X := X)]
  exact Space.isDisk _

namespace IsDisk

theorem add_factor (ha : X.IsDisk A) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    X.dilate (r+s) A = X.dilate r A + X.dilate s A :=
  le_antisymm (X.dilate_add_factor_le ..) (ha.convex hr hs)

theorem dilate_natCast (ha : X.IsDisk A) (n : ℕ) :
    X.dilate n A = n • A := by
  induction n with
  | zero => simpa using (Part.bot_eq_zero (X := X.obj))
  | succ n ih =>
    rw [Nat.cast_succ, ha.add_factor (Nat.cast_nonneg n) zero_le_one,
      succ_nsmul, ih, dilate_one]

theorem dilate_two (ha : X.IsDisk A) :
    X.dilate 2 A = A+A := by
  rw [← one_add_one_eq_two, ha.add_factor zero_le_one zero_le_one, dilate_one]

theorem dilate_mono (ha : X.IsDisk A) (hr : 0 ≤ r) (hrs : r ≤ s) :
    X.dilate r A ≤ X.dilate s A := by
  rw [← add_sub_cancel r s, ha.add_factor hr (sub_nonneg.mpr hrs)]
  exact Part.le_add_l ..

theorem image (ha : X.IsDisk A) (f : X ⟶ Y) : Y.IsDisk (A.image f.hom) where
  neg := by rw [← Part.image_neg, ha.neg]
  convex hr hs := by
    rw [dilate_image, dilate_image, dilate_image, ← Part.image_add]
    exact Part.image_mono _ (ha.convex hr hs)

theorem dilate (ha : X.IsDisk A) (r : ℝ) : X.IsDisk (X.dilate r A) :=
  ha.image (X.action r)

theorem preimage (ha : X.IsDisk A) (f : Y ⟶ X) : Y.IsDisk (A.preimage f.hom) := by
  refine conv (by rw [← Part.preimage_neg, ha.neg]) (fun hr hs => ?_)
  rw [X.dilate_preimage _ hr.ne', X.dilate_preimage _ hs.ne',
    X.dilate_preimage _ (add_pos hr hs).ne', ha.add_factor hr.le hs.le]
  exact Part.add_preimage_le ..

theorem add (ha : X.IsDisk A) (hb : X.IsDisk B) : X.IsDisk (A+B) where
  neg := by rw [neg_add, ha.neg, hb.neg]
  convex hr hs := by
    rw [dilate_add, dilate_add, dilate_add, add_add_add_comm]
    exact add_le_add (ha.convex hr hs) (hb.convex hr hs)

theorem inf (ha : X.IsDisk A) (hb : X.IsDisk B) : X.IsDisk (A ⊓ B) where
  neg := by
    change -A ⊓ -B = _
    rw [ha.neg, hb.neg]
  convex hr hs := by
    rw [dilate_inf, dilate_inf, dilate_inf]
    exact le_inf ((add_le_add inf_le_left inf_le_left).trans (ha.convex hr hs))
      ((add_le_add inf_le_right inf_le_right).trans (hb.convex hr hs))

end IsDisk

/-! ### Switching -/

variable {C : X.obj.Part}

theorem h_switch_left (ha : -A = A) (B C : X.obj.Part) :
    h C (A+B) + h C (A ⊓ B) ≤ h C A + h C B + h (C-C) C := by
  let f := X.obj.fst X.obj
  let g := X.obj.snd X.obj
  let D := A.preimage (f-g) ⊓ B.preimage g
  have h₁ : D.image f ≤ A+B := by
    apply Part.image_le_iff.mpr
    intro U x hx
    have t : A (f x - g x) := hx.1
    simpa using Part.mem_add t (show B (g x) from hx.2)
  have h₂ : D.preimage (pair 0 (𝟙 X.obj)) ≤ A ⊓ B := by
    intro U x hx
    refine ⟨?_, hx.2⟩
    have t : A (0-x) := hx.1
    change A x
    rw [← ha, Part.neg_apply]
    simpa using t
  refine (add_le_add (h_anti_right _ h₁) (h_anti_right _ h₂)).trans
    ((h_lower _ _ D).trans ((h_inf_le ..).trans ?_))
  rw [← h_image, ← h_image, Part.image_snd]
  rw [add_comm _ (h (C-C) C), ← add_assoc]
  refine add_le_add ((h_mono_left ?_ _).trans (h_triangle ..)) le_rfl
  exact Part.image_le_iff.mpr fun _ _ hx => Part.mem_sub hx.1 hx.2

private theorem shear_right (A B C : X.obj.Part) (hb : -B = B) :
    h (A+B) (C+C) + h (A ⊓ B) C ≤ h (A+A) C + h (B+B) C := by
  let f := X.obj.fst X.obj
  let g := X.obj.snd X.obj
  let q := pair (𝟙 X.obj) (-𝟙 X.obj)
  let S := (A ⊓ B).image q
  have e₁ : q ≫ (f+g) = 0 := by simp [q, f, g]
  have e₂ : q ≫ f = 𝟙 X.obj := by simp [q, f]
  have h₁ : h (A+B) (C+C) ≤ h (A.prod B) (C.prod C - S) := by
    apply le_trans _ (h_image_le _ _ (f+g))
    have z : S.image (f+g) = 0 := by
      unfold S
      rw [← Part.image_comp, e₁]
      exact le_bot_iff.mp (Part.image_le_iff.mpr (by simp))
    rw [Part.image_sub, z, sub_zero, Part.image_add_prod, Part.image_add_prod]
  have h₂ : h (A ⊓ B) C ≤ h S (C.prod C) := by
    apply le_trans _ (h_image_le _ _ f)
    rw [Part.image_fst]
    unfold S
    rw [← Part.image_comp, e₂, Part.image_id]
  have hs : S ≤ A.prod B := by
    apply Part.image_le_iff.mpr
    intro U x hx
    refine ⟨hx.1, ?_⟩
    change (-B) x
    rw [hb]
    exact hx.2
  refine (add_le_add h₁ h₂).trans ((h_shear ..).trans ?_)
  rw [← h_prod, ← Part.prod_add_prod]
  exact h_mono_left (add_le_add le_rfl hs) _

theorem h_switch_right (ha : X.IsDisk A) (hb : X.IsDisk B) (hc : X.IsDisk C) :
    h (A+B) C + h (A ⊓ B) C ≤ h A C + h B C + 3 * h (C+C) C := by
  calc
    _ ≤ h (A+B) (C+C) + h (C+C) C + h (A ⊓ B) C :=
      add_le_add (h_triangle ..) le_rfl
    _ ≤ h (A+A) C + h (B+B) C + h (C+C) C := by
      rw [add_right_comm]
      exact add_le_add (shear_right _ _ _ hb.neg) le_rfl
    _ ≤ (h (A+A) (C+C) + h (C+C) C) +
        (h (B+B) (C+C) + h (C+C) C) + h (C+C) C :=
      add_le_add (add_le_add (h_triangle ..) (h_triangle ..)) le_rfl
    _ = _ := by
      rw [← ha.dilate_two, ← hb.dilate_two, ← hc.dilate_two,
        h_dilate _ _ _ two_ne_zero, h_dilate _ _ _ two_ne_zero]
      ring

end BSD.P3.Vol.Ban

end OAI.NumberTheory.BirchSwinnertonDyer
