module

public import OAI.NumberTheory.BirchSwinnertonDyer.Fubini
public import OAI.NumberTheory.BirchSwinnertonDyer.DetGrid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Assoc


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


open SharedCat
open OAI.NumberTheory.BirchSwinnertonDyer

variable [P.Saturated]

theorem defect_assoc {X Y Z A V B : P.RAb}
    {i : X ⟶ Y} {j : Y ⟶ Z} {k : X ⟶ Z}
    {q : Y ⟶ A} {p : Z ⟶ V} {a : A ⟶ V}
    {b : V ⟶ B} {r : Z ⟶ B}
    (h₁ : LC.SES i q) (h₂ : LC.SES j r) (h₃ : LC.SES k p) (h₄ : LC.SES a b)
    (hk : i ≫ j = k) (ha : q ≫ a = j ≫ p) (hr : p ≫ b = r) :
    defect i q + defect j r = defect k p + defect a b := by
  exact Impl.defect_assoc h₁ h₂ h₃ h₄ hk ha hr

variable (P)

def haarPreDet : PreDet (LC (P := P)) where
  iso := logDet
  ses := defect
  iso_comp hf hg := by
    have := hf.isIso
    have := hg.isIso
    exact hf.left.logDet_comp ..
  naturality s s' a b c _ _ _ := s.defect_naturality s' a b c
  assoc := defect_assoc

theorem haarPreDet_symmetric : (haarPreDet P).Symmetric := by
  intro X Y hX hY
  exact (LC.ses_inr hX hY).defect_symm (LC.ses_inl hX hY) (by simp) (by simp)

def haarDet : Det (LC (P := P)) :=
  (haarPreDet P).toDet (haarPreDet_symmetric P)

variable {P} {X Y Z : P.RAb}

theorem haarDet_iso (f : X ⟶ Y) : (haarDet P).iso f = logDet f := rfl

theorem haarDet_ses (f : X ⟶ Y) (g : Y ⟶ Z) :
    (haarDet P).ses f g = defect f g := rfl

theorem haarDet_zero (h : IsZero X) : (haarDet P).zero X = 0 := by
  have hX : LC X := .of_isZero h
  have s := (LC.goodIso_id hX).ses_left h hX
  rw [(IsZero.iff_id_eq_zero X).mp h] at s
  rw [PreDet.zero, haarDet_ses, s.defect_of_isZero h h h, neg_zero]

theorem defect_of_isZero_right {f : X ⟶ Y} {g : Y ⟶ Z} (s : LC.SES f g) (h : IsZero Z) :
    defect f g = logDet f := by
  rw [← haarDet_ses, (haarDet P).ses_of_isZero_right s h, haarDet_zero h, sub_zero, haarDet_iso]

theorem defect_of_isZero_left {f : X ⟶ Y} {g : Y ⟶ Z} (s : LC.SES f g) (h : IsZero X) :
    defect f g = -logDet g := by
  rw [← haarDet_ses, (haarDet P).ses_of_isZero_left s h, haarDet_zero h, sub_zero, haarDet_iso]

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
