module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Encore
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Pad
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Gallery

/-!
# A film over a gallery
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Light ED
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {χ : Rates K} {A : Chart (Pole K)} {w : Widths}
variable {R : Type} [CommRing R] [IsReduced R]
variable {B : Budget R (Cost (Pole K))} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [RadAPI]
variable {M : ℕ} [NeZero M]
variable {x y : ℕ}

lemma from_gallery (ne : x ≠ y) (gallery : χ.catalog.Gallery A w B E)
    (h : Excellent A w B E) (width : A.width = Pole.width)
    {m : Band → ℝ}
    (pos : ∀ I : Band, I.Pos →
      (pad χ (.standard A w (m I)) (B.aura E I) x y).Lit χ)
    {r : ℝ}
    (pulse : (pad χ (.standard A w r) (B.slot E (J M)) x y).Lit χ) :
    ∃ p, Encore χ A w B E M x y (χ.catalog.seamShape B x y) p := by
  refine ⟨pad χ (.standard A w r) (B.slot E (J M)) x y,
    ne, fun hf => gallery.sound x y hf, fun {I} hi => ?_, ?_⟩
  · refine ⟨pad χ (.standard A w (m I)) (B.aura E I) x y,
      ⟨fun _ => rfl, fun _ => rfl⟩, pos I hi, fun _ => rfl,
      fun _ => rfl, width, rfl, fun {F} hf d t => ?_,
      fun hf => (screen_aura h hi).valid (gallery.sound x y hf)⟩
    apply Submodule.toAddSubgroup_injective
    rw [auraRead, (gallery.sound x y hf).aura_add, gallery.cone x y hf]
    simp only [pad, Catalog.seam_toAddSubgroup, h.radial.aura_add, Real.toNNReal_coe]
  · refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, pulse, fun _ => rfl,
      fun _ => rfl, width, rfl, fun {F} hf d t => ?_,
      fun hf => (screen_slot h (J M)).valid (gallery.sound x y hf)⟩
    rw [slotRead, gallery.slot x y hf, Real.toNNReal_coe]; rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
