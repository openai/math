module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Reading
import OAI.NumberTheory.Langlands.BlochKato.Hedge.Assay
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure

/-!
Closure of slab recovery.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section _root_.Filter

variable
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {F : Fam B.D} {R : Radar F} {M : F.Model}
    {L : Filter ℝ} [L.NeBot] {c : ℝ}

theorem recovery
    (hf : F.Valid) (jet : R.JetLaws) (hm : M.Admissible)
    (deep : L ≤ atTop) (hc : 0 ≤ c) :
    Recovery R M L c := by
  let : F.Sound := ⟨hf⟩
  let := Closed.basic
  let := Closed.axis
  let := Closed.rr
  intro S m X h
  exact recovery_of_jet jet hm deep hc h

theorem readings
    (hf : F.Valid) (jet : R.JetLaws) (hm : M.Admissible) (b : Transverse.Leaves R M)
    (deep : L ≤ atTop) (hc : 0 ≤ c) :
    Readings R M L c := by
  let : F.Sound := ⟨hf⟩
  let := Closed.basic
  let := Closed.axis
  let := Closed.rr
  intro S m X A d h
  exact readings_of_leaves jet hm b deep hc h

end OAI.NumberTheory.Langlands.BlochKato.Hedge
