module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Shape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Submodule
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass

/-!
# Output of seam transfer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open scoped NNReal
open Pad
variable {P D R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [CommRing R]
variable [AddCommMonoid D] [Module ℝ≥0 D]

structure Gallery (c : Catalog D P) (A : Chart P) (w : Widths)
    (B : Budget R (Cost P)) (E : Point) [Module E.R R] [B.Resonates E] [B.FiniteLength E] :
    Prop extends c.Woven B where
  sound (x y : ℕ) {d : D} : c.Good d → (c.seamShape B x y d).Sound E
  pulse (x y : ℕ) {d : D} : c.Good d → ∀ (G : Type) [AddCommGroup G] [Finite G] p t,
    (c.seamShape B x y d).pulse G p t = c.seam (B.pulse G) x y (t.toNNReal • d) p
  slot (x y : ℕ) {d : D} : c.Good d → ∀ (G : Type) [AddCommGroup G] [Finite G] p t,
    (c.seamShape B x y d).slot E G p t = c.seam (B.slot E G) x y (t.toNNReal • d) p
  front_ray {I : Band} : I.Pos → c.Front (B.ray I) A w E.dime (I.mass 0)
  front_pulse (G : Type) [AddCommGroup G] [Finite G] :
    c.pulse.Front (B.pulse G) A w E.dime (Real.log (Nat.card G))
  front_slot (G : Type) [AddCommGroup G] [Finite G] :
    c.pulse.Front (B.slot E G) A w E.coin (Real.log (Nat.card G))

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
