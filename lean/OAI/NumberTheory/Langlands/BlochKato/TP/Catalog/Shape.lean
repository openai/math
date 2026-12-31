module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.SeamDefs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Shape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rays
public import Mathlib.Basic.NNReal.Basic

/-!
# Single-seam shape
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open scoped NNReal
open Pad

variable {D P R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [CommRing R]
variable (c : Catalog D P) (B : Budget R (Cost P))

section
variable [SMul ℝ≥0 D]

/-- Seam shape at a pair of arithmetic axes, depth scaled by positive part. -/
def seamShape (x y : ℕ) (d : D) : Shape B ℝ where
  level I p t := c.seam (B.wire I) x y (t.toNNReal • d) p

theorem seamShape_level (x y : ℕ) (d : D) (I : Band) (p : Cost P) (t : ℝ) :
    (c.seamShape B x y d).level I p t = c.seam (B.wire I) x y (t.toNNReal • d) p :=
  rfl

/-- The seam shape computes literal seam cuts at rays and ribbons. -/
structure Woven : Prop where
  cone (x y : ℕ) {d : D} : c.Good d → ∀ I p t,
    (c.seamShape B x y d).cone I p t = c.seam (B.ray I) x y (t.toNNReal • d) p
  strip (x y : ℕ) {d : D} : c.Good d → ∀ I s p t,
    (c.seamShape B x y d).strip I s p 0 t =
      c.seam (B.ribbon I s) x y (t.toNNReal • d) p

end

section

variable {c B} [AddCommMonoid D] [Module ℝ≥0 D] {d : D}

theorem Woven.cone_one (h : c.Woven B) (x y : ℕ) (hd : c.Good d) (I : Band) (p : Cost P) :
    (c.seamShape B x y d).cone I p 1 = c.seam (B.ray I) x y d p := by
  rw [h.cone _ _ hd, Real.toNNReal_one, one_smul]

theorem Woven.strip_one (h : c.Woven B) (x y : ℕ) (hd : c.Good d) (I : Band) (s p : Cost P) :
    (c.seamShape B x y d).strip I s p 0 1 = c.seam (B.ribbon I s) x y d p := by
  rw [h.strip _ _ hd, Real.toNNReal_one, one_smul]

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
