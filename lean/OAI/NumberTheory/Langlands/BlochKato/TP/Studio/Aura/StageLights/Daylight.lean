module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.VeilRows
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Spectrum
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Velvet

/-!
# The rectangular ruler
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.StageLights

open Analysis.Langlands

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
include h

variable {I J : ℕ → Type} {d : ∀ n, I n → Paint K}

theorem ruler (hd : Sheet A.P A.b d) :
    Ruler (A.ink.number I) (A.ink.system.w d) (fun r => (A.veil r).val d) := by
  have t := A.T.lobe_ruler (h.gauge hd) (hd.clean A.T h.fits_ink)
  exact t

theorem plumb (hd : Sheet A.P A.b d)
    (hl : Limited (uf.cls (sheetMass A.P A.b d))) :
    Plumb (A.ink.number I) (A.ink.system.w d) (fun r => (A.veil r).val d) := by
  have t := A.T.lobe_plumb (h.gauge hd) (hd.clean A.T h.fits_ink) (hd.short A.T h.fits_ink hl)
  exact t

theorem velvet : A.ink.Velvet A.veil where
  rect := h.veilRect
  ruler hd := h.ruler (A.sheet_of_rectDomain hd)

lemma veil_mem (hd : Sheet A.P A.b d) {r} (hr : 1 ≤ r) {x} :
    x ∈ (A.veil r).val d ↔ x ∈ A.ink.system.w d ∧ A.T.Smudge (A.cloud d) r x :=
  A.T.lobe_mem (h.gauge hd) hr

lemma veil_read {e : ∀ n, J n → Paint K}
    (hd : Sheet A.P A.b d) (he : Sheet A.P A.b e)
    {x : A.ink.ambient I} {z : A.ink.ambient J} (hz : z ∈ A.ink.system.w e)
    {l : ℕ → ℝ} (hl : ∀ᶠ i in uf.f, 1 ≤ l i)
    (hf : ∀ᶠ ω in A.T.env, ∀ (a : ℤ) (t : ℝ), 1 ≤ t →
      a • A.T.rep x ω ∈ A.cloud d _ t →
      A.E.Force 1 (fun m => m • a • A.T.rep z ω ∈ A.cloud e _ (l (A.T.idx ω) * t)))
    {r r' c : HR} (hr : 1 ≤ r) (hr' : 1 ≤ r') (hc : QP c) (hle : uf.cls l * r ≤ c*r')
    (hx : x ∈ (A.veil r).val d) :
    z ∈ (A.veil r').val e :=
  A.T.lobe_read (h.gauge hd) (h.gauge he) hz hl hf hr hr' hc hle hx

end Aura.StageLights

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
