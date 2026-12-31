module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Sculpt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Encore
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.ZoomLens
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Tints

/-!
# Transfer to rectangular film blocks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open Studio ED Pad
open Cap hiding Cost
open TP.Light Y

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {χ : Rates K}
variable {R : Type} [CommRing R] [Algebra K0 R]
variable {A : Chart (Pole K)} {w : Widths} {B : Budget R (Cost (Pole K))}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

lemma dye_phantasm [Quartic] [Package] [IsReduced R] [B.Scalar]
    [SMulCommClass K0 E.R R] [RadAPI]
    (h : Excellent A w B E) (pack : Pack.Statement) (gh : GhostAPI χ)
    (encore : ∀ (M : ℕ) [NeZero M] {x y}, x ≠ y → ∃ f p, Encore χ A w B E M x y f p) :
    (B.dye E w).PhantasmSharp χ := by
  intro M _ x y ne v a b ha hb σ _ e hc hp d wx wy H r hH hr z hz
  obtain ⟨f, p, k⟩ := encore M ne
  have width := k.pulse.width
  obtain ⟨out, ho, fit, hf⟩ := k.mask h pack gh ha hb
    (v := v) (e := e) ⟨by positivity, by positivity, hc, hp⟩
    (d := bench d) (by rw [Chart.wide_bench w width]; exact wx)
    (by rw [Chart.wide_bench w width]; exact wy)
    hH (one_pos.trans_le hr) (fun i => B.includeCadre E w (Coef.pair M) (z i))
    (fun i => mem_dye.mp (hz i))
  change out ∈ B.slot E (Coef.pair M) (bench d) at ho
  rw [← B.bench_X E w] at ho
  obtain ⟨t, ht, rfl⟩ := ho
  rw [Chart.vol_bench w width] at hf
  refine ⟨t, ht, fun i => ?_, force_dye hf⟩
  let X := (B.cadre E w).rect (Coef.pair M)
  have zoom : ZoomLens (X.film x y) p (B.includeCadre E w (Coef.pair M)) bench := {
    inj := B.includeCadre_injective ..
    x a := (k.pulse.x_eq a).symm
    y b := (k.pulse.y_eq b).symm
    span d := by rw [k.pulse.plain]; exact B.bench_X ..
  }
  have read : ZoomLens.Reader (X.film x y) := fun _ _ _ => X.le_J
  apply B.includeCadre_reflect E w (Coef.pair M)
  rw [map_sub]
  -- LHS map's source is syntactically the film's ambient type for ZoomLens.
  erw [zoom.block v read k.pulse.lit.read]
  · exact fit i
  · exact fun j n => (hc j).gentle _ n

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
