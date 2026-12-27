module

public import OAI.NumberTheory.BirchSwinnertonDyer.DetTorsion
public import OAI.NumberTheory.BirchSwinnertonDyer.DetGrid
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Homology

/-!
# Augmenting a two-periodic complex in degree 0

`Det.torsion_augment`: compute the torsion after adjoining a term in degree
zero that kills off the homology in degree 1. All witnesses to cycles,
boundaries and homology are arbitrary, for ease of applying a determinant
theory after a coefficient functor.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] {P : ObjectProperty C}

section

variable {X Y Z V : C} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace CategoryTheory.ObjectProperty.SES
open _root_.CategoryTheory.ObjectProperty

lemma post (s : P.SES f g) {h : Z ⟶ V} (e : P.GoodIso h) : P.SES f (g ≫ h) :=
  s.of_goodIso (P.goodIso_id s.left) (P.goodIso_id s.mid) e (by simp) (by simp)

lemma change_mid (s : P.SES f g) {h : Y ⟶ V} [IsIso h] (e : P.GoodIso h) :
    P.SES (f ≫ h) (inv h ≫ g) :=
  s.of_goodIso (P.goodIso_id s.left) e (P.goodIso_id s.right) (by simp) (by simp)

end CategoryTheory.ObjectProperty.SES

namespace BSD.SharedCat.Det

variable (D : Det P)
lemma ses_post (s : P.SES f g) {h : Z ⟶ V} (e : P.GoodIso h) :
    D.ses f (g ≫ h) = D.ses f g - D.iso h := by
  have := e.isIso
  have t := D.naturality s (s.post e) (𝟙 X) (𝟙 Y) h (by simp) (by simp)
  rw [D.toPreDet.iso_id s.left, D.toPreDet.iso_id s.mid] at t
  linear_combination t

lemma ses_change_mid (s : P.SES f g) {h : Y ⟶ V} [IsIso h] (e : P.GoodIso h) :
    D.ses (f ≫ h) (inv h ≫ g) = D.ses f g + D.iso h := by
  have t := D.naturality s (s.change_mid e) (𝟙 X) h (𝟙 Z) (by simp) (by simp)
  rw [D.toPreDet.iso_id s.left, D.toPreDet.iso_id s.right] at t
  linear_combination t

end BSD.SharedCat.Det
end

namespace BSD.SharedCat.Det

variable [P.IsClosedUnderIsomorphisms]
  (D : Det P)
  {Y₀ Y₁ : C} (X : CochainComplex C (ZMod 2)) {J Z₀ Z₁ B₀ B₁ H₀ H₁ : C}
  {i₀ : Y₀ ⟶ X.X 0} {i₁ : Y₁ ⟶ X.X 1} {π : X.X 0 ⟶ J}
  {z₀ : Z₀ ⟶ Y₀} {z₁ : Z₁ ⟶ Y₁} {b₁ : Y₀ ⟶ B₁}
  {j₁ : B₁ ⟶ Z₁} {q₁ : Z₁ ⟶ H₁}

lemma torsion_augment' {b₀ : Y₁ ⟶ Z₀}
    (s : P.SES i₀ π) (hi : P.GoodIso i₁)
    (s₀ : P.SES z₀ b₁) (s₁ : P.SES z₁ b₀)
    (t₁ : P.SES j₁ q₁)
    (d₀ : b₁ ≫ j₁ ≫ z₁ ≫ i₁ = i₀ ≫ X.d 0 1)
    (d₁ : b₀ ≫ z₀ ≫ i₀ = i₁ ≫ X.d 1 0)
    (δ : J ⟶ H₁) [IsIso δ] (p : X.X 0 ⟶ Z₁)
    (dp : p ≫ z₁ ≫ i₁ = X.d 0 1) (eqδ : π ≫ δ = p ≫ q₁) :
    P.StrictAcyclic X ∧
    D.torsion X = D.ses i₀ π - D.iso i₁ +
      D.ses z₀ b₁ - D.ses z₁ b₀ - D.ses j₁ q₁ - D.iso δ := by
  have := hi.isIso
  have := s₁.mono
  have hδ := P.goodIso_of_left δ s.right
  have w : b₁ ≫ j₁ = i₀ ≫ p := by
    rw [← cancel_mono (z₁ ≫ i₁), Category.assoc i₀, dp, Category.assoc b₁, d₀]
  have v : p ≫ q₁ ≫ inv δ = π := by rw [← Category.assoc, ← eqδ, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]
  have endseq := t₁.post hδ.inv
  have u := s₀.flag₃ s endseq rfl w v
  have r := s₁.change_mid hi
  have dr : (inv i₁ ≫ b₀) ≫ z₀ ≫ i₀ = X.d 1 0 := by
    rw [Category.assoc, d₁, IsIso.inv_hom_id_assoc]
  refine ⟨.of_ses₂ X u r dp dr, ?_⟩
  rw [D.torsion_eq X u r dp dr, D.ses_change_mid s₁ hi]
  have e := D.assoc s₀ s u endseq rfl w v
  rw [D.ses_post t₁ hδ.inv, D.toPreDet.iso_inv hδ] at e
  linear_combination -e

lemma torsion_augment {b₀ : Y₁ ⟶ B₀} {j₀ : B₀ ⟶ Z₀} {q₀ : Z₀ ⟶ H₀}
    (s : P.SES i₀ π) (hi : P.GoodIso i₁)
    (s₀ : P.SES z₀ b₁) (s₁ : P.SES z₁ b₀)
    (t₀ : P.SES j₀ q₀) (t₁ : P.SES j₁ q₁)
    (d₀ : b₁ ≫ j₁ ≫ z₁ ≫ i₁ = i₀ ≫ X.d 0 1)
    (d₁ : b₀ ≫ j₀ ≫ z₀ ≫ i₀ = i₁ ≫ X.d 1 0)
    (zero : IsZero H₀)
    (δ : J ⟶ H₁) [IsIso δ] (p : X.X 0 ⟶ Z₁)
    (dp : p ≫ z₁ ≫ i₁ = X.d 0 1) (eqδ : π ≫ δ = p ≫ q₁) :
    P.StrictAcyclic X ∧
    D.torsion X = D.ses i₀ π - D.iso i₁ +
      (D.ses z₀ b₁ + D.ses j₀ q₀) - (D.ses z₁ b₀ + D.ses j₁ q₁) +
      D.zero H₀ - D.iso δ := by
  have h₀ := t₀.goodIso_f zero
  obtain ⟨hx, e⟩ := D.torsion_augment' X s hi s₀ (s₁.post h₀) t₁ d₀
    (by rw [Category.assoc, d₁]) δ p dp eqδ
  refine ⟨hx, ?_⟩
  rw [e, D.ses_post s₁ h₀, D.toPreDet.ses_of_isZero_right t₀ zero]
  linear_combination

open FM

omit [P.IsClosedUnderIsomorphisms] in
lemma of_acyclic_augment {b₀ : Y₁ ⟶ B₀} {j₀ : B₀ ⟶ Z₀} {q₀ : Z₀ ⟶ H₀}
    (s : P.SES i₀ π) (hi : P.GoodIso i₁)
    (s₀ : P.SES z₀ b₁) (s₁ : P.SES z₁ b₀)
    (t₀ : P.SES j₀ q₀) (t₁ : P.SES j₁ q₁)
    (d₀ : b₁ ≫ j₁ ≫ z₁ ≫ i₁ = i₀ ≫ X.d 0 1)
    (d₁ : b₀ ≫ j₀ ≫ z₀ ≫ i₀ = i₁ ≫ X.d 1 0)
    (δ : J ⟶ H₁) (p : X.X 0 ⟶ Z₁)
    (dp : p ≫ z₁ ≫ i₁ = X.d 0 1) (eqδ : π ≫ δ = p ≫ q₁)
    (hx : X.Acyclic) : IsZero H₀ ∧ IsIso δ := by
  have := hi.isIso
  have := s₁.mono
  have := s₀.mono
  have := s.mono
  have := s.epi
  have := s₀.epi
  have := t₁.epi
  have w : i₀ ≫ p = b₁ ≫ j₁ := by
    rw [← cancel_mono (z₁ ≫ i₁), Category.assoc i₀, dp, Category.assoc b₁, d₀]
  have fill (x : El (X.X 0)) (h : ap p x = 0) :
      ∃ y, ap (z₀ ≫ i₀) (ap j₀ y) = x := by
    obtain ⟨y,rfl⟩ := (exactAt_iff_el X 1 0 1 (by simp) (by simp)).mp (hx 0) x
      (by rw [← dp, ap_comp, h, map_zero])
    obtain ⟨y,rfl⟩ := surjective_ap i₁ y
    exact ⟨ap b₀ y, by rw [← ap_comp i₁, ← d₁, ap_comp b₀, ap_comp j₀]⟩
  have surj : Function.Surjective (ap p) := by
    intro x
    obtain ⟨y,hy⟩ := (exactAt_iff_el X 0 1 0 (by simp) (by simp; rfl)).mp (hx 1)
      (ap (z₁ ≫ i₁) x) (by
        rw [← ap_comp, Category.assoc, ← d₁, s₁.zero_assoc, zero_comp, ap_zero])
    exact ⟨y, injective_ap (z₁ ≫ i₁) (by rw [← ap_comp, dp, hy])⟩
  constructor
  · have hj : Epi j₀ := by
      rw [FM.epi_iff_surjective]
      intro x
      obtain ⟨y,hy⟩ := fill (ap (z₀ ≫ i₀) x) (by
        rw [← ap_comp, Category.assoc, w, s₀.zero_assoc, zero_comp, ap_zero])
      exact ⟨y, injective_ap (z₀ ≫ i₀) hy⟩
    have := t₀.mono
    exact t₀.shortExact.isIso_f_iff.mp (isIso_of_mono_of_epi j₀)
  · rw [FM.isIso_iff_bijective]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x h
      obtain ⟨x, rfl⟩ := surjective_ap π x
      obtain ⟨z, hz⟩ := (exact_mk_iff ..).mp t₁.exact (ap p x)
        (by rwa [← ap_comp, ← eqδ, ap_comp])
      obtain ⟨z, rfl⟩ := surjective_ap b₁ z
      obtain ⟨y, hy⟩ := fill (x - ap i₀ z) (by
        rw [map_sub, ← ap_comp, w, ap_comp, hz, sub_self])
      have e := congrArg (ap π) hy
      rw [← ap_comp, Category.assoc, s.zero, comp_zero, ap_zero, map_sub, ← ap_comp,
        s.zero, ap_zero, sub_zero] at e
      exact e.symm
    · intro y
      obtain ⟨y, rfl⟩ := surjective_ap q₁ y
      obtain ⟨y, rfl⟩ := surj y
      exact ⟨ap π y, by rw [← ap_comp, eqδ, ap_comp]⟩

end BSD.SharedCat.Det

end OAI.NumberTheory.BirchSwinnertonDyer
