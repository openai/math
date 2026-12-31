module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Rig.RigShape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Shape

/-!
# Single seam formulas
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open scoped NNReal
open Pad
variable {P D R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [CommRing R]
variable [AddCommMonoid D] [Module ℝ≥0 D]

variable {c : Catalog D P} {d : D}

omit [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
theorem Pairing.single_valid {Pair} (h : c.Pairing Pair) (hd : c.Good d) :
    (single Pair d).Valid :=
  ⟨fun i => (h.nn hd i.2).1, fun i => (h.nn hd i.2).2, fun _ => Shape.rate_id⟩

omit [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
theorem Pairing.seam_shape {Pair} (h : c.Pairing Pair) (hc : c.Triangular)
    (hd : c.Good d) (B : Budget R (Cost P)) (x y : ℕ) :
    c.seamShape B x y d = (single Pair d).shape B x y :=
  Shape.ext (by funext; exact (h.single_level hc hd ..).symm)

variable {B : Budget R (Cost P)} {E : Point} [Module E.R R]
  [B.Resonates E] [B.FiniteLength E] [IsReduced R] [RadAPI]

variable (hc : c.Triangular) (hr : B.Radial E)
include hc hr

theorem Triangular.woven : c.Woven B where
  cone x y _ hd _ _ _ := by
    obtain ⟨_,h⟩ := hc.pairs
    rw [h.seam_shape hc hd, (h.single_valid hd).cone hr, h.single_level hc hd]
  strip x y _ hd _ _ _ _ := by
    obtain ⟨_,h⟩ := hc.pairs
    rw [h.seam_shape hc hd, (h.single_valid hd).strip hr, h.single_level hc hd]

theorem Triangular.sound (x y : ℕ) (hd : c.Good d) :
    (c.seamShape B x y d).Sound E := by
  obtain ⟨_,h⟩ := hc.pairs
  rw [h.seam_shape hc hd]
  exact (h.single_valid hd).sound hr ..

theorem Triangular.seam_pulse (hs : B.Shimmers) (x y : ℕ) (hd : c.Good d)
    (G : Type) [AddCommGroup G] [Finite G] (p : Cost P) (s : ℝ) :
    (c.seamShape B x y d).pulse G p s = c.seam (B.pulse G) x y (s.toNNReal • d) p := by
  obtain ⟨_,h⟩ := hc.pairs
  rw [h.seam_shape hc hd, (h.single_valid hd).pulse hr x y hs, h.single_level hc hd]

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
