module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Layer.MeshRay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rate

/-! # Mesh sampling of rectangles -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
  [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {s c : Cost P} {I : Band} {S : Finset Axis}
variable {R : Type} [CommRing R] {B : Budget R (Cost P)} {E : Point} [Module E.R R]
  [B.toSpectrum.Resonates E] [B.FiniteLength E]

theorem Excellent.tracks (hx : Excellent A w B E)
    (hi : I.Pos) (hf : A.Flat w S s) (hc : On S c) :
    B.toSpectrum.Tracks E I (B.ray I (s+c)) (B.layer.sample s c) :=
  (B.measured E).tracks_of_mass hx.radial.closed hi S.card (A.vol w (s+c))
    (hx.dime_ray hi _).le (fun J hj => hx.dime_sample (hi.mono hj) hf hc _ J.lo_nonneg)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
