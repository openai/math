module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Book
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Fold
import OAI.NumberTheory.Langlands.BlochKato.Transverse.World
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Cover
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure

/-!
Closure of the variance resolution.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section

theorem book {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D}
    (hb : B.score.Valid) (hfin : B.goodᶜ.Finite)
    (hf : F.Valid) (c : Corners F) :
    ∃ R : Radar F, Resolution R c := by
  let : F.Sound := ⟨hf⟩
  let := Closed.basic
  let := Closed.axis
  let := Closed.rr
  let := Closed.ordinary
  let := Closed.room
  let := Closed.sun
  let := Closed.energy
  let := Closed.point
  obtain ⟨R,h⟩ := fold hb hfin c
  exact ⟨R, h, fun M hm => coverage (h.leaves M hm).fair,
    fun M hm => half_line h.valid.toJetLaws hm (h.leaves M hm)⟩

end OAI.NumberTheory.Langlands.BlochKato.Transverse
