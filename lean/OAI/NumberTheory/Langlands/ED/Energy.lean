module

public import OAI.NumberTheory.Langlands.ED.Framed.TileShift
public import OAI.Analysis.Langlands.PSquare
import OAI.Analysis.Langlands.Square.SquareDecomp

/-!
# Signed paths of small energy
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED

open Analysis.Langlands

variable {d : Type}
variable {H : Type*} [NormedAddCommGroup H]
  (f : (d → GaussRat) →+ H)

@[expose] public def pathEnergy (l : List (d → GaussRat)) :=
  (l.map (fun x => 2 * ‖f x‖ ^ 2)).sum

@[expose] public def Signed.energy (g : Signed d) : ℝ :=
  pathEnergy f g.rise + pathEnergy f g.fall

private lemma exists_path_finset {ι : Type*} (r : ι → ℚ) (v : ι → d → GaussRat)
    (hr : ∀ i, r i = 2 ∨ r i = -2) (s : Finset ι) :
    ∃ g : Signed d, g.shape = ∑ i ∈ s, r i • Square.sq ℚ (v i) ∧
      g.energy f = ∑ i ∈ s, 2 * ‖f (v i)‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨⟨[], []⟩, ?_⟩
      simp [Signed.energy, pathEnergy, Signed.shape]
  | @insert i s h ih =>
      obtain ⟨g, hg, e⟩ := ih
      rw [Finset.sum_insert h, Finset.sum_insert h, ← hg, ← e]
      rcases hr i with hi | hi
      · refine ⟨⟨v i :: g.rise, g.fall⟩, ?_, ?_⟩
        · simp [Signed.shape, hi, shapeStep, add_sub_assoc]
        · simp [Signed.energy, pathEnergy, add_assoc]
      · refine ⟨⟨g.rise, v i :: g.fall⟩, ?_, ?_⟩
        · simp only [Signed.shape, List.map_cons, List.sum_cons, hi, neg_smul, shapeStep]
          abel
        · simp [Signed.energy, pathEnergy, add_left_comm]

public lemma exists_path [InnerProductSpace ℝ H] {a : Shape d} {e : ℝ} (he : ‖Square.mapP_rat ℝ f a‖ < e) :
    ∃ g : Signed d, g.shape = a ∧ g.energy f < e := by
  obtain ⟨n, r, v, hr, h, hlt⟩ := Square.exists_twice_rat f a he
  obtain ⟨g, hg, hg'⟩ := exists_path_finset f r v hr Finset.univ
  exact ⟨g, hg.trans h, hg'.trans_lt hlt⟩

public lemma exists_signed (a : Shape d) : ∃ g : Signed d, g.shape = a := by
  obtain ⟨g, hg, _⟩ := exists_path (H := ℝ) 0 (a := a) (lt_add_one _)
  exact ⟨g, hg⟩

open FundamentalCurve

namespace Framed

variable [Division] [Fintype d] {k B : Type} [Field k] [Algebra K0 k] [CommRing B] [Algebra k B]

public lemma toll_le (p : Framed k d B) (β : Trop k B →+o ℝ) {r : ℝ}
    (h : ∀ W x, β (p.system W x).term ≤ 2 * ‖f x‖ ^ 2 * r) (W V) (g : Signed d) :
    β (p.toll W V g).term ≤ g.energy f * r := by
  have path (W l) : β (p.pathSystem W l).term ≤ pathEnergy f l * r := by
    induction l generalizing W with
    | nil => simp [pathEnergy]
    | cons x l ih =>
        rw [pathSystem_cons, Trop.System.term_mul, map_add, pathEnergy, List.map_cons,
          List.sum_cons, add_mul]
        exact add_le_add (h ..) (ih _)
  rw [toll, Trop.System.term_mul, map_add, Signed.energy, add_mul]
  exact add_le_add (path ..) (path ..)

end Framed
end OAI.NumberTheory.Langlands.ED
