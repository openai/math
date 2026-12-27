module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Rating
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerateAPI

/-! Ordinary plots specified by countably many increasing tests. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound

namespace BSD.Log

variable {R α : Type*} [Ring R]

abbrev Plot.Counted (L : Plot R) : Prop :=
  Bound.Counted (fun u x => L.Tame (.basic u) x)

theorem Budget.counted_fits :
    Bound.Counted (fun u x => (Budget.basic u).Fits x) :=
  (Counted.moderate.comp (fun x : Shape => (Fintype.card x : ℝ))).congr
    fun _ _ => ScaledModerate.zero_iff.symm

theorem Plot.Counted.good {L : Plot R} (h : L.Counted)
    {m n : α → Shape} (f : ∀ a, Matrix (m a) (n a) R) :
    Bound.Counted (fun u x => L.Good (.basic u) (fun i => f (x i))) :=
  ((Budget.counted_fits.comp m).and ((Budget.counted_fits.comp n).and
    (h.entries (fun a (j : (m a) × (n a)) => f a j.1 j.2)))).congr fun _ _ =>
      ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
