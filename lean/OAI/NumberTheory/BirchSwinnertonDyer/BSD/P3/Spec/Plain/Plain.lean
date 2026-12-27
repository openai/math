module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Lifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections

/-!
# Plain short stars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Plain

open BSDSpec Laurent Laurent.Impact Stars Raw

abbrev base (I : Finset ℝ) : Base ℝ Laurent.G := ⟨I, .mono _⟩

variable {S : Finset Nat.Primes} {I : Finset ℝ} {ℓ : ℝ} {L : Set ℝ}

lemma valid_le (h : ↑I ⊆ L) (n : Node) : (base I).Valid ≤ (n.base L).Valid := by
  intro A e
  refine ⟨e.1.trans h, fun i => ?_⟩
  obtain ⟨w,t⟩ := e.2 i
  rw [t]
  exact Palette.const _ _

lemma ok (h : ↑I ⊆ L) (k : ℓ ≤ reach S) :
    (base I).Short ℓ ≤ (Node.glob S).Ok L :=
  fun A e => ⟨valid_le h _ A e.1, ((base I).short_le k A e).2⟩

lemma short_iff {a : Laurent.Shape I} :
    (base I).Short ℓ (spokes a) ↔ a.Plain ∧ a.Short ℓ := by
  refine ⟨fun e => ⟨fun i g h => ?_, e.2⟩,
    fun e => ⟨⟨a.sub, fun i => ?_⟩, e.2⟩⟩
  · obtain ⟨w,t⟩ := e.1.2 i
    exact congrArg Window.toFun ((congrFun t g).trans (congrFun t h).symm)
  · exact ⟨(spokes a).wind i 1, funext (fun g => window_inj (e.1 i g 1))⟩

abbrev turn (a : Lifts.Test (world S) I ℓ) : Subtype ((base I).Short ℓ) :=
  ⟨spokes a.val, short_iff.mpr a.prop.2⟩

lemma bijective (k : ℓ ≤ reach S) :
    Function.Bijective (turn (S := S) (I := I) (ℓ := ℓ)) := by
  refine ⟨fun _ _ h => Subtype.ext (spokes_injective (congrArg Subtype.val h)), ?_⟩
  rintro ⟨A,e⟩
  have g := ok (Set.Subset.refl _) k A e
  obtain ⟨a,rfl⟩ := exists_spokes (m := Mode.glob (W := world S)) g e.1.1
  exact ⟨⟨a, (ok_iff (Set.Subset.refl _)).mpr g, short_iff.mp e⟩, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Plain
