module

public import OAI.NumberTheory.Langlands.BlochKato.Energy
public import OAI.NumberTheory.Langlands.BlochKato.OpticsDefs
public import OAI.NumberTheory.Langlands.BlochKato.Mirror
public import OAI.NumberTheory.Langlands.EN.SplitDefs
import OAI.NumberTheory.Langlands.BlochKato.Change

/-!
# Combined engine laws at consumer tier
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Analysis.Langlands

open _root_.MeasureTheory Lab EN TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}

/-- All eye laws. -/
structure Clear (E : Engine B) : Prop where
  law_rel : E.rel.Law (kappa G)
  law_axis (i) {p} (hp : p ∈ B.good) : (E.axis i p).Law (phaseMeasure G p)
  law_ray {p} (hp : p ∈ B.good) {t} (ht : 0 < t) : (E.ray p t).Law (legMeasure G p)
  prism_rel : E.rel.Prismatic
  prism_axis (i) {p} (hp : p ∈ B.good) : (E.axis i p).Prismatic
  prism_ray {p} (hp : p ∈ B.good) {t} (ht : 0 < t) : (E.ray p t).Prismatic

/-- Engine laws for Theater. -/
structure Fine (E : Engine B) : Prop extends E.Sound, E.Clear where
  split : Split E.X

variable {E : Engine B} [IsCone E.X]

theorem Clear.flip (h : E.Clear) : E.flip.Clear where
  law_rel := h.law_rel.change (Measure.measurePreserving_inv _).quasiMeasurePreserving
    (fun z => Age.u_pos z⁻¹) ((Age.continuous_u.comp continuous_inv).measurable.aemeasurable)
  law_axis i _ hp := h.law_axis (!i) hp
  law_ray {_} hp {_} ht := (h.law_ray hp (inv_pos.mpr ht)).change
    Measure.measurePreserving_swap.quasiMeasurePreserving (fun _ => ht) aemeasurable_const
  prism_rel := h.law_rel.change_prismatic h.prism_rel (fun z => Age.u_pos z⁻¹)
  prism_axis i _ hp := h.prism_axis (!i) hp
  prism_ray {_} hp {_} ht := (h.law_ray hp (inv_pos.mpr ht)).change_prismatic
    (h.prism_ray hp (inv_pos.mpr ht)) (fun _ => ht)

end OAI.NumberTheory.Langlands.BlochKato.Engine
