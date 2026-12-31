module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap
public import OAI.NumberTheory.Langlands.CutLimit

/-!
# Mapping spans
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set

namespace Cut

variable {ι : Type*}

section
variable {S T : PP Mat}

@[simp] protected theorem map_finset_sup (e : S.Hom T) (s : Finset ι) (X : ι → Cut S) :
    (s.sup X).map e = s.sup fun i => (X i).map e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => simp only [Finset.sup_insert, Cut.map_sup, ih]
end

variable {S T : RankPP Mat} [S.Complete]

theorem map_span {e : S.Hom T} (c : Continuous (Cut.map e))
    {X : ι → Cut S} (b : BddAbove (range X)) :
    (span X).map e = span (fun i => (X i).map e) := by
  symm
  apply span_eq
  constructor
  · rintro _ ⟨i, rfl⟩
    exact map_mono _ (le_span b i)
  · intro Z hZ
    apply span_induction (P := fun Y => Y.map e ≤ Z) b
    · simp
    · intro x y hx hy
      rw [Cut.map_sup]
      exact sup_le hx hy
    · exact isClosed_le c continuous_const
    · exact fun i => hZ ⟨i, rfl⟩

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
