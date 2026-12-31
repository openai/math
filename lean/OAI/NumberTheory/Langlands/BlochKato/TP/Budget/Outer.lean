module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Tints
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Sculpt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Selvedge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Nibs

/-!
# The rectangular estimate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open Studio ED Pad
open Cap hiding Cost
open Y

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [CommRing R] [Algebra K0 R]
variable {A : Chart (Pole K)} {w : Widths} {B : Budget R (Cost (Pole K))}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [Quartic] [Package]

lemma dye_rectangle (mask : ∀ (M : ℕ) [NeZero M], MaskRect A w B E M)
    (hc : B.Closed) (ha : A.width = Pole.width) : (B.dye E w).RectangleSharp := by
  intro M _ x y ne ι κ _ _ p q hp xp hq yq d wx wy H r hH hr z hz
  have ux : A.width (∑ i, p i) ≤ A.wide w (.inl x) (bench d) := by
    rw [Chart.wide_bench w ha, ha]; exact wx
  have uy : A.width (∑ j, q j) ≤ A.wide w (.inl y) (bench d) := by
    rw [Chart.wide_bench w ha, ha]; exact wy
  obtain ⟨out, ho, fit, hf⟩ := rug (mask M) hc (fresh_room ha) ne
    ⟨hp, xp⟩ ⟨hq, yq⟩ ux uy hH (one_pos.trans_le hr)
    (fun i j => B.includeCadre E w (Coef.pair M) (z i j)) (fun i j => mem_dye.mp (hz i j))
  have ho' : out ∈ B.slot E (Coef.pair M) (bench d) := (B.mem_slot hc).mpr ho
  rw [← B.bench_X E w] at ho'
  obtain ⟨t, ht, rfl⟩ := ho'
  rw [Chart.vol_bench w ha] at hf
  refine ⟨t, ht, fun i j => ?_, force_dye hf⟩
  apply B.includeCadre_reflect E w (Coef.pair M)
  rw [Submodule.map_sup, B.bench_X, B.bench_X, map_sub, map_sub, map_sub,
    bench_single, bench_single]
  obtain ⟨u, hu, v, hv, e⟩ := AddSubgroup.mem_sup.mp (fit i j)
  exact Submodule.mem_sup.mpr ⟨u, (B.mem_slot hc).mpr hu, v, (B.mem_slot hc).mpr hv, e⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
