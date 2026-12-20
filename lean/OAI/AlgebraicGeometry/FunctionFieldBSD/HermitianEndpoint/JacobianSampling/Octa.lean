module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutResidual

/-!
# Octahedral short exact sequences on schemes
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {A B C P Q R : X.Mod}

lemma ShortExact.exists_desc {i : A.Hom B} {p : B.Hom C} (h : ShortExact i p)
    (v : B.Hom Q) (hv : ∀ x a, v x (i x a) = 0) :
    ∃ w : C.Hom Q, ∀ x b, w x (p x b) = v x b := by
  obtain ⟨w, hw⟩ := Hom.exists_desc_of_ker_le (v := v) h.surj (by
    intro x b hb
    obtain ⟨a, rfl⟩ := (h.exact x b).mp hb
    exact hv x a)
  exact ⟨w, fun x b ↦ congr($(hw) x b)⟩

lemma ShortExact.octa {i : A.Hom B} {j : B.Hom C}
    {p : B.Hom P} {q : C.Hom Q} {r : C.Hom R}
    (h : ShortExact i p) (g : ShortExact j q) (s : ShortExact (j.comp i) r) :
    ∃ (u : P.Hom R) (v : R.Hom Q), ShortExact u v ∧
      u.comp p = r.comp j ∧ v.comp r = q := by
  obtain ⟨u, hu⟩ := h.exists_desc (r.comp j) (fun x ↦ (s.exact x).apply_apply_eq_zero)
  change ∀ x b, u x (p x b) = r x (j x b) at hu
  obtain ⟨v, hv⟩ := s.exists_desc q fun x _ ↦ (g.exact x).apply_apply_eq_zero _
  refine ⟨u, v, ⟨?_, ?_, ?_⟩, by ext; exact hu .., by ext; exact hv ..⟩
  · intro x
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b, rfl⟩ := h.surj x a
    rw [hu, s.exact] at ha
    obtain ⟨a, ha⟩ := ha
    exact (h.exact x b).mpr ⟨a, g.inj x ha⟩
  · intro x d
    constructor
    · intro hd
      obtain ⟨c, rfl⟩ := s.surj x d
      rw [hv, g.exact] at hd
      obtain ⟨b, rfl⟩ := hd
      exact ⟨_, hu ..⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := h.surj x a
      rw [hu, hv, (g.exact x).apply_apply_eq_zero]
  · intro x c
    obtain ⟨c, rfl⟩ := g.surj x c
    exact ⟨_, hv ..⟩

end OAI.NumberTheory.Transcendence.ModSh
