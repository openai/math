module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Catalog

/-!
# Seam cuts in rectangles on infinite axes

A pair catalog gives triangular tests on two arithmetic axes, here
applied with all other axes as spectators. Basic definitions working
in any complete lattice. Compare PC2 in TP.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Pad

variable {P D : Type} [AddCommGroup P] [Module ℝ P]
variable {L : Type*} [CompleteLattice L]

namespace Catalog

variable (c : Catalog D P) (W : Cost P → L)

/-- Test cut on arithmetic axes x and y. -/
def seam (x y : ℕ) (d : D) (p : Cost P) : L :=
  W p ⊓ ⨅ a, ⨅ b, ⨅ (_ : c.Test d a b),
    (W (p - poi x a) ⊔ W (p - poi y b))

variable {x y : ℕ} {d : D} {p : Cost P}

theorem le_seam {Z : L} :
    Z ≤ c.seam W x y d p ↔ Z ≤ W p ∧ ∀ a b, c.Test d a b →
      Z ≤ W (p - poi x a) ⊔ W (p - poi y b) := by
  simp only [seam, le_inf_iff, le_iInf_iff]

theorem seam_le (x y : ℕ) (d : D) (p : Cost P) : c.seam W x y d p ≤ W p := inf_le_left

theorem seam_le_test {a b} (h : c.Test d a b) :
    c.seam W x y d p ≤ W (p - poi x a) ⊔ W (p - poi y b) :=
  ((c.le_seam W).mp le_rfl).2 _ _ h

theorem seam_translate (x y : ℕ) (d : D) (s p : Cost P) :
    c.seam (fun q => W (s+q)) x y d p = c.seam W x y d (s+p) := by
  simp only [seam, add_sub_assoc]

theorem z_seat (i : Bool ↪ ℕ) (d : D) (s : Cost P) (a : Bool → P) :
    c.z (fun p => W (s + seat i p)) d a =
      c.seam W (i false) (i true) d (s + seat i a) := by
  simp only [z, seam, map_sub, seat_single, add_sub_assoc]

variable [Lattice P]

/-- Sharpness on a plate (varying two axes). -/
def Seated (len : L → ℝ) (i : Bool ↪ ℕ) (s : Cost P) (f : ℝ) : Prop :=
  let W' := fun p => W (s + seat i p)
  c.Sharp W' (c.z W') len f

/-- Pair sharpness at all flat backgrounds, with spectator normalization `f`. -/
def Front (A : Chart P) (w : Widths) (len : L → ℝ) (f : ℝ) : Prop :=
  ∀ (i : Bool ↪ ℕ) (s : Cost P), A.Flat w (row i) s →
    c.Seated W len i s (A.rest w (row i) s * f)

end Catalog
end OAI.NumberTheory.Langlands.BlochKato.TP
