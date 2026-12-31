module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carriage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Sculpt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Ghost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Mark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Pad
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rate
import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.PackProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.MarketProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.MaskRectProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.DyeTint
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Outer
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Portal
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Calcium

/-!
# Produce the gauge package
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Light ED Filter
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {χ : Rates K} {A : Chart (Pole K)} {w : Widths}
variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {B : Budget R (Cost (Pole K))} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]

theorem get_carriage
    (h : Excellent A w B E) (width : A.width = Pole.width)
    (freq : ∃ᶠ x in atTop, w.b x = 1)
    (ma : MarkAPI χ) (gh : GhostAPI χ)
    (gallery : χ.catalog.Gallery A w B E)
    (pos : ∀ (I : Band), I.Pos →
      ∀ (W : Cost (Pole K) → Submodule E.R R),
        (∀ d, (W d).toAddSubgroup = B.ray I d) →
      ∀ {x y}, x ≠ y →
      (pad χ (.standard A w (I.mass 0)) W x y).Lit χ)
    (pulse : ∀ (G : Type) [AddCommGroup G] [Finite G] {x y}, x ≠ y →
      (pad χ (.standard A w (Real.log (Nat.card G))) (B.slot E G) x y).Lit χ) :
    (B.dye E w).Sculpt χ ∧
    ((∃ C, ∀ (M : ℕ) [NeZero M], CatalystInput A w B E M C) → Carriage χ A w B E) := by
  have film (M : ℕ) [NeZero M] {x y} (ne : x ≠ y) :=
    from_gallery ne gallery h width (m := fun I => I.mass 0)
      (fun I hi => pos I hi _ (fun _ => h.radial.aura_add ..) ne) (pulse (J M) ne)
  have hc := h.radial.closed
  have sharp : (B.dye E w).Sculpt χ :=
    ⟨B.dye_rectangle (fun M => get_maskRect M Pack.proved h) hc width,
      B.dye_phantasm h Pack.proved gh (fun M _ {_ _} ne => ⟨_, film M ne⟩)⟩
  refine ⟨sharp, ?_⟩
  rintro ⟨C, hC⟩
  have market (M : ℕ) [NeZero M] := get_market M Pack.proved h
  have core (M : ℕ) [NeZero M] := (market M).radius (hC M)
  exact {
    ok := ⟨_, fun M => B.dye_swatch (core M) hc width freq
      (by linarith [C.cast_nonneg (α := ℝ)])⟩
    oil := ⟨_, fun M => B.ember_radius (core M) hc⟩
    face := sharp.face (by
      intro M _ d r s hrs y hy
      exact Budget.mem_dye.mpr ((Budget.mem_dye.mp hy).mono hc hrs))
    market := market
    vertical := by
      intro M _ x y ne v _ b _ apart unit _ _ rated
      obtain ⟨p, k⟩ := film M ne
      exact k.ward h (market M) ma ⟨apart, unit⟩ b rated
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
