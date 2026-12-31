module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatOperations
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatStructure

/-!
# Comparing grows using shear

On a fixed window, push and pull along any morphism describe the lattice join
and meet with a shear (on the direct sum).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v : R.Place}

section Form

private theorem shear_iff {P Q : R.G} (f : Mor P Q)
    (x x' : Form P) (y y' : Form Q) :
    (x.bip y).reframe (bip.shear f) ≤ x'.bip y' ↔
      (x ≤ x' ∧ x.Integral y' f) ∧ y ≤ y' := by
  rw [Form.reframe_le_iff, Form.integral_from_bip_iff, Form.integral_to_bip_iff,
    Form.integral_to_bip_iff, bip.inl_shear_hom, bip.inr_shear_hom]
  simp [Mor.add_seq, ← Form.le_iff]

end Form

section

variable {A B : R.Bundle}

private theorem bip_le {x x' : v.Lat A} {y y' : v.Lat B} :
    x.bip y ≤ x'.bip y' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [← Lat.form_le_form, Lat.form_bip, Lat.form_bip, Form.bip_le_bip_iff,
    Lat.form_le_form, Lat.form_le_form]

private theorem lat_act_le {X Y : R.B} (e : IsoA X Y)
    (x : v.Lat (R.asBundle X)) (y : v.Lat (R.asBundle Y)) :
    Lat.act e x ≤ y ↔ x ≤ Lat.act e.symm y := by
  constructor <;> intro h
  · simpa only [← Lat.act_trans, IsoA.self_trans_symm, Lat.act_refl] using Lat.act_mono e.symm h
  · simpa only [← Lat.act_trans, IsoA.symm_trans_self, Lat.act_refl] using Lat.act_mono e h

private theorem bip_right {x : v.Lat A} {y y' : v.Lat B} {z : v.Lat (A.bip B)}
    (h : x.bip y ≤ z) (k : z ≤ x.bip y') : ∃ t : v.Lat B, z = x.bip t := by
  let e := bip.swap A.inB B.inB
  have h₁ := Lat.act_mono e h
  have h₂ := Lat.act_mono e k
  rw [Lat.act_swap] at h₁ h₂
  obtain ⟨t, ht⟩ := Lat.bip_interval h₁ h₂
  refine ⟨t, ?_⟩
  rw [← Lat.act_swap (A := A.inB) (B := B.inB)] at ht
  simpa only [e, ← Lat.act_trans, IsoA.self_trans_symm, Lat.act_refl]
    using congrArg (Lat.act e.symm) ht

end

variable (v) (a b : ℝ) (A B : R.Bundle)

private theorem grow_lat_between (X X' : Sb (v.reduce a b A.obj)) (t : v.Lat A)
    (h : v.grow a b A X ≤ t) (k : t ≤ v.grow a b A X') :
    ∃ T, v.grow a b A T = t := by
  obtain ⟨T, hT⟩ := (v.growEquiv a b A).surjective
    ⟨t, (v.grow_lower a b A X).trans h, k.trans (v.grow_upper a b A X')⟩
  exact ⟨T, congrArg Subtype.val hT⟩

variable (f : Mor A.obj B.obj) (X : Sb (v.reduce a b A.obj)) (Y : Sb (v.reduce a b B.obj))

local notation "σ" => bip.shear (A := A.inB) (B := B.inB) f

set_option backward.isDefEq.respectTransparency.types false in
theorem act_shear_grow_le (X' : Sb (v.reduce a b A.obj)) (Y' : Sb (v.reduce a b B.obj)) :
    Lat.act σ ((v.grow a b A X).bip (v.grow a b B Y)) ≤
      (v.grow a b A X').bip (v.grow a b B Y') ↔
    (X ≤ X' ∧ ((v.reduce a b).map f).push X ≤ Y') ∧ Y ≤ Y' := by
  rw [← Lat.form_le_form, Lat.form_act, gen_iso_shear, Lat.form_bip, Lat.form_bip, shear_iff,
    Lat.form_le_form, Lat.form_le_form, grow_le_grow, grow_le_grow, ← integral_grow_iff]
  rfl

theorem grow_pull_shear :
    (v.grow a b A (X ⊓ ((v.reduce a b).map f).pull Y)).bip (v.grow a b B Y) =
      (v.grow a b A X).bip (v.grow a b B Y) ⊓
        Lat.act (σ).symm ((v.grow a b A X).bip (v.grow a b B Y)) := by
  let z := (v.grow a b A X).bip (v.grow a b B Y) ⊓
    Lat.act (σ).symm ((v.grow a b A X).bip (v.grow a b B Y))
  have hz (T) :
      (v.grow a b A T).bip (v.grow a b B Y) ≤ z ↔
      T ≤ X ⊓ ((v.reduce a b).map f).pull Y := by
    erw [le_inf_iff, ← lat_act_le, act_shear_grow_le, bip_le, grow_le_grow, Mor.push_le_iff,
      le_inf_iff]
    simp only [le_refl, and_true]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have h := (hz _).mpr le_rfl
  refine le_antisymm h ?_
  change z ≤ _
  have k : z ≤ (v.grow a b A X).bip (v.grow a b B Y) := inf_le_left
  obtain ⟨t, ht⟩ := Lat.bip_interval h k
  rw [ht, bip_le] at h k ⊢
  obtain ⟨T, rfl⟩ := grow_lat_between v a b A _ _ _ h.1 k.1
  rw [grow_le_grow, ← hz, ht]
  exact ⟨le_rfl, le_rfl⟩

theorem grow_push_shear :
    (v.grow a b A X).bip (v.grow a b B (Y ⊔ ((v.reduce a b).map f).push X)) =
      (v.grow a b A X).bip (v.grow a b B Y) ⊔
        Lat.act σ ((v.grow a b A X).bip (v.grow a b B Y)) := by
  let z := (v.grow a b A X).bip (v.grow a b B Y) ⊔
    Lat.act σ ((v.grow a b A X).bip (v.grow a b B Y))
  have hz (T) :
      z ≤ (v.grow a b A X).bip (v.grow a b B T) ↔
      Y ⊔ ((v.reduce a b).map f).push X ≤ T := by
    rw [sup_le_iff, act_shear_grow_le, bip_le, grow_le_grow, grow_le_grow, sup_le_iff]
    simp only [le_refl, true_and]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1⟩⟩
  have k := (hz _).mpr le_rfl
  refine le_antisymm ?_ k
  change _ ≤ z
  have h : (v.grow a b A X).bip (v.grow a b B Y) ≤ z := le_sup_left
  obtain ⟨t, ht⟩ := bip_right h k
  rw [ht, bip_le] at h k ⊢
  obtain ⟨T, rfl⟩ := grow_lat_between v a b B _ _ _ h.2 k.2
  refine ⟨le_rfl, ?_⟩
  rw [grow_le_grow, ← hz, ht]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
