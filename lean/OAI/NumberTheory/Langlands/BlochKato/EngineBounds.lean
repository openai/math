module

public import OAI.NumberTheory.Langlands.BlochKato.Peak
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous

/-! # Height and support bounds on scripts -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit}

lemma Surface.Slot.age_compact {d : B.D} (hd : B.Slot d) : (B.age d).Compact := by
  cases hd with
  | rel _ hw =>
    obtain ⟨_,_,-,h⟩ := hw
    simpa using h.compact (Metric.isBounded_Icc _ _)
  | axis =>
    simp only [Surface.age_axis]
    exact .zero

namespace Script

open Analysis.Langlands

lemma Chart.Good.total_age_compact {C : Chart B A} (hc : C.Good) :
    (B.age C.total).Compact := by
  rw [total, map_sum]
  exact Finset.sum_induction _ _ (fun _ _ => Age.Compact.add) .zero
    fun j _ => (hc.slot j).age_compact

lemma Valid.peak_age_compact {s : Script B.D A} (hs : s.Valid) :
    (B.age s.peak).Compact := by
  obtain ⟨C,h,e⟩ := hs.peak_chart
  exact e ▸ h.1.total_age_compact

variable (s : Script B.D A)

lemma rel_vanish {z} (h : B.age s.peak z ≤ 0) : s.rel z = 0 := by
  funext a b
  exact abs_nonpos_iff.mp ((s.abs_see_le_peak (B.readRel z) a b).trans h)

lemma rel_bounded : ∃ C, ∀ z a b, |s.rel z a b| ≤ C :=
  (B.age s.peak).bounded.imp fun _ hc z a b =>
    (s.abs_see_le_peak (B.readRel z) a b).trans ((le_abs_self _).trans (hc z))


lemma axis_bounded (i p) : ∃ C, ∀ z a b, |s.axis i p z a b| ≤ C :=
  (B.depth p (B.side i s.peak)).bounded.imp fun _ hc z a b =>
    (s.abs_see_le_peak (B.readAxis i p z) a b).trans ((le_abs_self _).trans (hc.2 z))

lemma rel_state_bounded (X) : ∃ C, ∀ z, dist ((s.rel z).state X) 0 ≤ C :=
  let ⟨_, h⟩ := s.rel_bounded
  ⟨_,fun z => Tone.dist_state_zero_le _ (h z)⟩

lemma axis_state_bounded (X i p) : ∃ C, ∀ z, dist ((s.axis i p z).state X) 0 ≤ C :=
  let ⟨_, h⟩ := s.axis_bounded i p
  ⟨_,fun z => Tone.dist_state_zero_le _ (h z)⟩

end Script
end OAI.NumberTheory.Langlands.BlochKato
