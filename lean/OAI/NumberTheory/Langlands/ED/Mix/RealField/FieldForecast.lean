module

public import OAI.NumberTheory.Langlands.ED.Mix.RealField
public import OAI.NumberTheory.Langlands.ED.Mix.SceneAPI

/-! # Field forecasts from jet geometry -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix.RealField
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}

  {c : Bool} {m : AddMap (s.D.sub.horiz c).R R}
  {N : m.Mover (s.D.sub.horiz c).F R.nInclT}
  (h : RealField l s c N w g) (X : Pool s.D c)

local notation "pt" => viaMover s.D c
include h

theorem exact_forecast (e : Scene.Exact l s w g) :
    Forecast.Exact g t.mult (l.slots.slot w g).deg (fun z => X.patch (pt z)) (X.patch N) := by
  refine Forecast.exact_reduce h.toPointLaw.priced X h.valid.generates h.slot ?_
  intro F fits u f hu hf rate hr
  obtain ⟨D,p,raw⟩ := h.display F
  have sl := D.display raw
  exact sl.degree.symm.trans_le (e D (sl.le fits) hu hf
    (fun z hz => ⟨(p z).rank.trans (rate z hz).rank,
      (p z).degree.trans_le (rate z hz).top⟩) (sl.rank.trans hr))

theorem cost_forecast {k p} (e : Scene.Cost l s w g k p) :
    Forecast.Cost g t.mult (l.slots.slot w g).deg k p
      (fun z => X.patch (pt z)) (X.patch N) := by
  refine Forecast.cost_reduce h.toPointLaw.priced X h.valid.generates h.slot ?_
  intro F fits u f hu hf rate
  obtain ⟨D,q,raw⟩ := h.display F
  have sl := D.display raw
  rw [← sl.degree, ← sl.rank]
  exact e D (sl.le fits) hu hf (fun z hz => (q z).budget (rate z hz))

end OAI.NumberTheory.Langlands.ED.Mix.RealField
