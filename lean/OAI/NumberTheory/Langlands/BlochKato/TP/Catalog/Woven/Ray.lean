module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Shape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Input
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Triangle
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Sampling
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular.Sampling
import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Model

/-!
# From plateau sharpness to homogeneous rays

Sample at flat slope s (zero effective width on the two-axis window).
The key lower tracking comparison for seams is by plateau pullback:
inside the unrelaxed wire, membership in a relaxed sample seam recovers
the unrelaxed sample seam, because both are on the same plateau.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Pad
open scoped NNReal

variable {P D R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [CommRing R]
  [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable [AddCommMonoid D] [Module ℝ≥0 D]
variable {c : Catalog D P} {A : Chart P} {w : Widths}
variable {B : Budget R (Cost P)} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

theorem Woven.front (h : c.Woven B) (hc : c.Triangular)
    (hw : c.width = A.width)
    (hx : Excellent A w B E) (hp : c.Panes A w B E)
    (hm : ∀ x y d, c.Good d →
      ∃ hr : (c.seamShape B x y d).Regular, hr.layer.Measured E)
    {I : Band} (hi : I.Pos) :
    c.Front (B.ray I) A w E.dime (I.mass 0) := by
  intro i s hf
  let W (J : Band) (p : Bool → P) := B.ribbon J s (seat i p)
  refine sharp_of_tracks (A := B.toSpectrum) hi 2 (fun J p => W J (J.lo • p))
    (fun J d p => c.z (W J) (J.lo.toNNReal • d) (J.lo • p)) ?_ ?_ ?_
  · intro p
    simp only [W, map_smul]
    exact hx.tracks hi hf (on_seat i p)
  · intro d hd p
    obtain ⟨hr,hm'⟩ := hm (i false) (i true) d hd
    rw [z_seat, ← h.cone_one _ _ hd]
    simp only [W, z_direct, ← h.strip _ _ hd, map_smul]
    let e := p ⊔ 0
    have hy := hr.tracks_pull hm' hi (show (0:ℝ) ≤ 1 from zero_le_one)
      (hx.tracks hi hf (on_seat i p)) (e := seat i e)
      ((seat_nonneg i).mpr le_sup_right) ((seat_le_seat i).mpr le_sup_left)
    simp only [smul_eq_mul, mul_one] at hy
    refine hy (fun J hj => ?_)
    rw [h.strip _ _ hd, h.strip _ _ hd,
      ← map_smul, ← map_smul, ← map_add,
      ← z_direct, ← z_direct]
    exact ((hp.zero i (hi.mono hj) hf).pull (hc.scale hd _) (le_add_of_nonneg_right
      (smul_nonneg J.span_nonneg (show 0 ≤ e from le_sup_right)))).le
  · intro J hj
    have H := hc.sharp_scale (hp.zero i (hi.mono hj) hf) hw J.lo.toNNReal
      (Real.toNNReal_pos.mpr (hi.mono hj))
    rw [Real.coe_toNNReal _ J.lo_nonneg, mul_left_comm] at H
    exact H

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
