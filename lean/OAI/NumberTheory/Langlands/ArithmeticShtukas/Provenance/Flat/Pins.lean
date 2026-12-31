module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat.Moves
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Unbent

/-! # Pinning motion by a denominator-free move -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat
open LatticeModifications PIT Emission _root_.CategoryTheory Supply Filter

variable {K : Ac.{0}} [Tensor K] {I : Type}
variable {E : Costumer K}
variable {S T : Theme I}
variable {x : Costume.Yearly E S} {v : ∀ i, (x i).View}
variable {y : Costume.Yearly E T} {w : ∀ i, (y i).View}
variable {Z : ∀ i, Chime (x i) (v i) y w}
variable [Serre.Available.{0}]
variable {U : UFrame I} {k : Shift (x.years v) (.id U) (y.years w)}
variable {p : (x.years v).Buttons} {q : (y.years w).Buttons} {s : ℕ → ℕ}
variable {F : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable (mode : Seal.Mode) [BareLaw] [UniqueLaw] [DayLaw] [CastLaw] [CanvasLaw]

lemma pins_moves (h : k.Air p q s F m n r) (z : Ensemble Z k)
    (d : ∀ i, DetectsIso (y i) (w i)) :
    Pins
      (Moves (.id U) (fun i => score Z i (m i) n)
        mode ((x.years v).screen U F m) ((y.years w).screen U F n) r)
      ((bareDepot K mode).emit k F m n) :=
  pins_moves_aux mode h z d fun c a => ⟨⟨_,Years.id_legal _⟩, rfl, h.tgt.key_id mode c a⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat
