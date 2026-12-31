module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.Module

/-!
# Algebraic interior of a cone

The algebraic interior makes sense in a vector space of any dimension.
If a cone has an algebraic interior point `e`, any member of the dual-dual
added to `e` gives an algebraic interior point (`add_dualDual_mem_algInterior`).
We derive this from Riesz extension.
-/

@[expose] public section
noncomputable section

namespace OAI.LinearAlgebra.Langlands.PointedCone
open _root_.PointedCone
open Langlands

section

variable {k X Y : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [AddCommGroup X] [Module k X]

private lemma mem_of_absorbs {C : PointedCone k X} {x : X}
    (hx : ∀ y, ∃ r : k, 0 < r ∧ r • x + y ∈ C) : x ∈ C := by
  obtain ⟨r, hr, h⟩ := hx 0
  rwa [add_zero, C.smul_mem_iff hr] at h

/-- Algebraic interior of a cone: its order units. -/
def algInterior (C : PointedCone k X) : ConvexCone k X where
  carrier := {x | ∀ y, ∃ r : k, 0 < r ∧ r • x + y ∈ C}
  smul_mem' a ha x hx y := by
    obtain ⟨r, hr, h⟩ := hx y
    exact ⟨r / a, div_pos hr ha, by rwa [smul_smul, div_mul_cancel₀ _ ha.ne']⟩
  add_mem' x hx z hz y := by
    obtain ⟨r, hr, h⟩ := hz y
    exact ⟨r, hr, by rw [smul_add, add_assoc]; exact C.add_mem (C.smul_mem hr.le (mem_of_absorbs hx)) h⟩

variable {C D : PointedCone k X} {x y : X}

lemma mem_algInterior :
    x ∈ C.algInterior ↔ ∀ y, ∃ r : k, 0 < r ∧ r • x + y ∈ C := Iff.rfl

lemma mem_of_mem_algInterior (hx : x ∈ C.algInterior) : x ∈ C := mem_of_absorbs hx

lemma algInterior_mono (h : C ≤ D) : C.algInterior ≤ D.algInterior := by
  intro x hx y
  obtain ⟨r, hr, hr'⟩ := hx y
  exact ⟨r, hr, h hr'⟩

lemma add_mem_algInterior (hx : x ∈ C.algInterior) (hy : y ∈ C) : x + y ∈ C.algInterior := by
  rw [add_comm]
  intro z
  obtain ⟨r, hr, hr'⟩ := hx z
  exact ⟨r, hr, by rw [smul_add, add_assoc]; exact C.add_mem (C.smul_mem hr.le hy) hr'⟩

lemma mem_algInterior_iff :
    x ∈ C.algInterior ↔ ∀ y, ∃ r : k, 0 < r ∧ x + r • y ∈ C := by
  constructor
  · intro h y
    obtain ⟨r, hr, h⟩ := h y
    exact ⟨r⁻¹, inv_pos.mpr hr, by
      rwa [← C.smul_mem_iff hr, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
  · intro h y
    obtain ⟨r, hr, h⟩ := h y
    exact ⟨r⁻¹, inv_pos.mpr hr, by
      rwa [← C.smul_mem_iff hr, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩

lemma exists_small_mem_algInterior (hx : x ∈ C.algInterior) (y : X) :
    ∃ r : k, 0 < r ∧ x + r • y ∈ C.algInterior := by
  obtain ⟨r, hr, h⟩ := mem_algInterior_iff.mp hx y
  refine ⟨2⁻¹ * r, mul_pos (inv_pos.mpr zero_lt_two) hr, ?_⟩
  have : x + ((2:k)⁻¹ * r) • y = (2:k)⁻¹ • (x + (x + r • y)) := by module
  rw [this]
  exact C.algInterior.smul_mem (inv_pos.mpr zero_lt_two) (add_mem_algInterior hx h)

lemma algInterior_of_sub_mem {r : k} (hx : x ∈ C.algInterior)
    (hr : 0 < r) (h : y - r • x ∈ C) : y ∈ C.algInterior := by
  simpa using add_mem_algInterior (C.algInterior.smul_mem hr hx) h

lemma absorb_larger (hx : x ∈ C) {a b : k} (ha : a • x + y ∈ C)
    (h : a ≤ b) : b • x + y ∈ C := by
  simpa [← add_assoc, ← add_smul] using C.add_mem (C.smul_mem (sub_nonneg.mpr h) hx) ha

lemma absorb_strict (hx : x ∈ C.algInterior) {a b : k} (ha : a • x + y ∈ C)
    (h : a < b) : b • x + y ∈ C.algInterior := by
  simpa [← add_assoc, ← add_smul] using
    add_mem_algInterior (C.algInterior.smul_mem (sub_pos.mpr h) hx) ha

variable [AddCommGroup Y] [Module k Y]
  {D' : PointedCone k Y} {f : X →ₗ[k] Y}

lemma algInterior_preimage (hx : f x ∈ D'.algInterior) :
    x ∈ (D'.comap f).algInterior := by
  intro y
  obtain ⟨r, hr, h⟩ := hx (f y)
  refine ⟨r, hr, ?_⟩
  change f _ ∈ D'
  rwa [map_add, map_smul]

/-- A positive linear map whose image meets the algebraic interior takes
algebraic-interior points to algebraic-interior points. -/
lemma algInterior_mapsTo (h : Set.MapsTo f C D') (meets : ∃ z, f z ∈ D'.algInterior) :
    Set.MapsTo f C.algInterior D'.algInterior := by
  obtain ⟨z, hz⟩ := meets
  intro x hx
  obtain ⟨r, hr, h'⟩ := mem_algInterior_iff.mp hx (-z)
  exact algInterior_of_sub_mem hz hr (by
    have k := h h'
    rwa [smul_neg, ← sub_eq_add_neg, map_sub, map_smul] at k)

end

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {C : PointedCone ℝ X} {e x : X}

lemma exists_state (he : e ∈ C.algInterior) (h : -e ∉ C) :
    ∃ f : X →ₗ[ℝ] ℝ, f e = 1 ∧ ∀ y ∈ C, 0 ≤ f y := by
  have he0 : e ≠ 0 := by rintro rfl; simp at h
  let l : X →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton e 1 he0
  let e' : l.domain := ⟨e, Submodule.mem_span_singleton_self _⟩
  have hl : l e' = 1 := LinearPMap.mkSpanSingleton_apply ..
  refine (riesz_extension C l ?_ ?_).elim fun f ⟨hf, hf'⟩ => ⟨f, (hf e').trans hl, hf'⟩
  · intro z hz
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp z.property
    have hr' : 0 ≤ r := by
      by_contra! hn
      exact h ((C.smul_mem_iff (neg_pos.mpr hn)).mp (by
        rwa [neg_smul, smul_neg, neg_neg, hr]))
    rw [show z = r • e' from Subtype.ext hr.symm, LinearPMap.map_smul, hl]
    simpa
  · intro y
    obtain ⟨r, _, hr⟩ := he y
    exact ⟨r • e', hr⟩

/-- Separation of a point outside the algebraic interior. -/
lemma separate_algInterior (he : e ∈ C.algInterior) (hx : x ∉ C.algInterior) :
    ∃ f : X →ₗ[ℝ] ℝ, f e = 1 ∧ (∀ y ∈ C, 0 ≤ f y) ∧ f x ≤ 0 := by
  let D : PointedCone ℝ X :=
    { carrier := {y | ∃ r : ℝ, 0 ≤ r ∧ r • x + y ∈ C}
      zero_mem' := ⟨0, le_rfl, by simp⟩
      add_mem' := by
        rintro y z ⟨r,hr,h⟩ ⟨s,hs,k⟩
        exact ⟨r+s, add_nonneg hr hs, by
          rw [add_smul, add_add_add_comm]; exact C.add_mem h k⟩
      smul_mem' := by
        rintro ⟨a,ha⟩ y ⟨r,hr,h⟩
        refine ⟨a*r, mul_nonneg ha hr, ?_⟩
        change _ + a • y ∈ C
        rw [← smul_smul, ← smul_add]
        exact C.smul_mem ha h }
  have hCD : C ≤ D := fun y hy => ⟨0, le_rfl, by simpa⟩
  have hx' : -x ∈ D := ⟨1, zero_le_one, by simp⟩
  refine (exists_state (algInterior_mono hCD he) ?_).elim fun f ⟨hf, hf'⟩ =>
    ⟨f, hf, fun y hy => hf' y (hCD hy), by simpa using hf' _ hx'⟩
  · rintro ⟨r, hr, hr'⟩
    apply hx
    have h := add_mem_algInterior he hr'
    rw [add_comm (_ • x), ← add_assoc, add_neg_cancel, zero_add] at h
    rcases hr.eq_or_lt with hr | hr
    · rw [← hr, zero_smul] at h
      obtain ⟨_, _, hx⟩ := h x
      simpa using add_mem_algInterior h hx
    · simpa [hr.ne'] using C.algInterior.smul_mem (inv_pos.mpr hr) h

lemma add_dualDual_mem_algInterior (he : e ∈ C.algInterior)
    (hx : ∀ f : X →ₗ[ℝ] ℝ, (∀ y ∈ C, 0 ≤ f y) → 0 ≤ f x) :
    e + x ∈ C.algInterior := by
  by_contra h
  obtain ⟨f, hf, hf', k⟩ := separate_algInterior he h
  rw [map_add, hf] at k
  exact not_lt_of_ge k (add_pos_of_pos_of_nonneg zero_lt_one (hx f hf'))

end OAI.LinearAlgebra.Langlands.PointedCone
