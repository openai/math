module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Blowup
import OAI.AlgebraicGeometry.Resolution.Supported
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! Discharge the resolution hypothesis via supported log resolution. -/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.Scheme IdealSheafData

public instance : Available where
  resolve {k} _ _ pos {X} _ s _ U hne sm := by
    let a := vanishingIdeal U.compl
    have supp : a.support = U.compl := rfl
    have ng : ∀ J : X.IdealSheafData, J.support = U.compl → J ≠ ⊥ := by
      rintro J h rfl
      obtain ⟨x,hx⟩ := hne
      have : x ∈ U.compl := by rw [← h, support_bot]; trivial
      exact this hx
    have reg (x : X) (hx : x ∉ a.support) : IsRegularLocalRing (X.presheaf.stalk x) := by
      rw [supp] at hx
      have hu : x ∈ U := not_not.mp hx
      have hs : s.SmoothAt x := Hom.SmoothAt.of_open (f := U.ι) (g := s) (x := ⟨x,hu⟩) ((U.ι ≫ s).smoothAt ⟨x,hu⟩)
      exact hs.isRegularLocalRing
    have := IsProjective.isProper s
    have := LocallyOfFiniteType.isLocallyNoetherian s
    obtain ⟨_, Y, f, -, hf, h, -⟩ := OAI.AlgebraicGeometry.Resolution.supported_log_resolution k pos X s a
      (ng a supp) reg ∅ Set.finite_empty (by simp)
    have := h.integral
    have := h.proper
    have iso : IsIso (f ∣_ U) := by
      have e : a.support.compl = U := by rw [supp]; exact SetLike.ext fun _ => not_not
      rw [← e]
      exact h.iso
    have : IsDominant U.ι := by
      rw [isDominant_iff, DenseRange, Opens.range_ι]
      exact U.isOpen.dense hne
    have : IsDominant ((f ⁻¹ᵁ U).ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
    have := IsDominant.of_comp (f ⁻¹ᵁ U).ι f
    exact ⟨Y,f,h.integral,projective_of_blowup hf s,h.smooth,iso,this⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution
