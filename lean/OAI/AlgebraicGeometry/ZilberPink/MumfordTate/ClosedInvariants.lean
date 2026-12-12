module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.FixesTensor
public import OAI.AlgebraicGeometry.ZilberPink.Period.Retract

/-! # Neighborhoods of sector-marked points -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open _root_.Topology Filter

variable {i : FI} {X : AffineSystem i}

lemma near_sector (h : X.Good) {j s} (m : X.place s ∈ X.U j)
    (r : X.lift j (X.place s) = s) :
    ∀ᶠ t in 𝓝 s, X.place t ∈ X.U j ∧ X.lift j (X.place t) = t := by
  obtain ⟨g,-,e⟩ := h.ambient_glass s
  have u : ∀ᶠ t in 𝓝 s, X.place t ∈ X.U j :=
    ((h.isOpen j).preimage (X.continuous_place.subtype_mk X.place_mem_base)).mem_nhds m
  have w : Tendsto (X.lift j ∘ X.place) (𝓝 s) (𝓝 s) :=
    ((h.continuousOn j _ m).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨X.continuous_place.continuousAt,u⟩)).mono_right (le_of_eq (congrArg _ r))
  filter_upwards [u,e,w.eventually e] with t ht et gt
  rw [Function.comp_apply,h.section_lift j _ ht,et] at gt
  exact ⟨ht,gt.symm⟩

lemma open_here (h : X.Good) : IsOpen {s | X.Here s} :=
  isOpen_iff_mem_nhds.mpr (fun _ ⟨j,m,r⟩ => (near_sector h m r).mono (fun _ t => ⟨j,t⟩))

lemma closed_keeps (h : X.Good) (e v) :
    IsClosed {s | FixesTensor (X.V.fiber s).mt e v} := by
  simp only [keeps_iff_std h, ← pan_P, Set.ofPred_and]
  exact (Submodule.closed_of_finiteDimensional _ |>.preimage continuous_const).inter
    (Submodule.closed_of_finiteDimensional _ |>.preimage
      ((Units.continuous_val.comp (sound_pan e h.sound).cont.inv).matrix_mulVec continuous_const))

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
