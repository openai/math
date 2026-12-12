module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationCriterion
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcCertification
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.DetectorCriterion
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Pairing
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Generation
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.FormalDetector
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.DetectorProbes

/-!
# Stable realization of flags from geometric detectors
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

variable [Tangent.Current]

private theorem lifts : Lifts := by
  unfold Lifts
  eventually M =>
  rintro _ _ _ S _ X _ _ c p g t B d m th b ⟨n,_,Y,L,j,e,A,C,F,G,h⟩

  -- Read the arcs. Choose W in case precision is wanted.
  obtain ⟨_,cert⟩ := h.cert
  have perf := c.perform cert
  have cen := centered Y j (g:=g) h perf
  obtain ⟨W,u⟩ : ∃ W : ModuleFlag ℚ n.E, m = 0 → W.Good ∧
      Full g (detectorPanel Y L) (detectorComparison Y j A F W) ∧
      ∀ q ∈ g.low,
        Matches S.dust (rootK S.k) (W.tensor (dualF W)) (Y.duo S j q) := by
    by_cases k : m = 0
    · obtain ⟨W,good,wt,low⟩ := perf.sharp (h.sharp k)
      exact ⟨W,fun _ => ⟨good, ‡detectorComparison_full W h wt, fun q w => low q (h.low k q w)⟩⟩
    exact ⟨⊥,fun z => absurd z k⟩

  -- The bettiComparison argument gives formal detection and nilpotence.
  let Z := detectorComparison Y j A F W
  have acts := ‡detectorComparison_acts (g:=g) W h cen
  obtain ⟨f,home,proj,out⟩ := ‡projection p th b h acts
  obtain ⟨N,msk⟩ := ‡residueCompatibility (g:=g) h
  have s := ‡bettiComparison p h home
  obtain ⟨kill,nz,nil⟩ := s.pass
  obtain ⟨_,V,zero,l⟩ := h.arcs.cue 0
  have E : V.F = Z.L := l.trans h.arcs.zero

  refine ⟨_,_,_,Z,f,C,N,G,proj,(cen p).1,msk,‡internalResidue_horizontal th h acts,
    kill,nz,nil,‡detects (g:=g) c p h perf s,h.arcs.double,h.arcs.griff,
    ?_,?_,?_,fun k => out (u k).2.1,fun k => (u k).1,?_⟩

  -- All arc conditions from availability.
  · intro a
    obtain ⟨_,_,q,eq⟩ := h.arcs.cue a
    exact eq ▸ q.ready.good.anti
  · intro a
    obtain ⟨_,_,q,eq⟩ := h.arcs.cue a
    rw [←eq,←E]
    exact (perf.measured q zero).forget
  · intro k a
    obtain ⟨_,_,q,eq⟩ := h.log k nil a
    change _ = RealizationRules.logFlag Z C a at eq
    rw [←eq,←E]
    exact (perf.measured q zero).forget
  · intro k
    rw [← E]
    exact ⟨_,perf.measured zero zero,
      fun q => (perf.cost q).relax ((gaugeCost S).mono (Nat.mul_le_mul_left _ (h.cheap k))),
      (u k).2.2⟩

public theorem exists_stable_realization (back : ArcCertification) :
    ∃ R, DegreeEstimates.Stable R ∧ Builds R ∧ Criterion R :=
  ⟨RealizableData, stable, builds back, criterion_of lifts⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
