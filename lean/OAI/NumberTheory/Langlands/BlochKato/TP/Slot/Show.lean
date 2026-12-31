module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall.Column
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Epoch

/-!
# Output of wall-slot transfer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

open scoped NNReal
open Pad ED ED.Code

variable {P D V R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [Division] [TorsionData] [Phases] [CommRing R] [Algebra K0 R]

/-- Turn with x,y interchanged. -/
def Turn.swap (g : Turn V) : Turn V :=
  ⟨g.y,g.x,g.z,g.v,g.u,g.w,g.xy.symm,g.yz,g.xz⟩

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [SMul ℝ≥0 D]

structure Show (A : Chart P) (w : Widths) (c : Catalog D P) (μ : Mix D V)
    (B : Budget R (Cost P)) (E : Point) [Module E.R R] [B.Resonates E] [B.FiniteLength E]
    (h : V → ℝ) (m : ℕ → V → Mark R) : Prop where
  sound (g : Turn V) : 0 < h g.w → ∀ η, ((g.wall m).shape B η).Sound E
  column (g : Turn V) : 0 < h g.w → (g.wall m).Column B
  swap (g : Turn V) : (g.swap.wall m).shape B = (g.wall m).shape B
  ray {I : Band} : I.Pos →
    Correct A w c μ h E.dime (I.mass 0) (B.ray I)
      (fun g p η => ((g.wall m).shape B η).cone I p)
  pulse (G : Type) [AddCommGroup G] [Finite G] :
    Correct A w c μ h E.dime (Real.log (Nat.card G)) (B.pulse G)
      (fun g p η => ((g.wall m).shape B η).pulse G p)

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
