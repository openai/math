module

public import OAI.NumberTheory.Langlands.BlochKato.Surveyed
public import OAI.NumberTheory.Langlands.BlochKato.TransverseAPI.TransverseAPI
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Anchor
public import OAI.NumberTheory.Langlands.Degree.EnergyAPI
import OAI.NumberTheory.Langlands.BlochKato.Transverse.AdmitFinish
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine.Extract
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Calibration
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey.SurveyFinish
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey.ContactFinish
import OAI.NumberTheory.Langlands.BlochKato.Transverse.AffinityFinish
import OAI.NumberTheory.Langlands.BlochKato.Transverse.EnvelopeFinish
import OAI.NumberTheory.Langlands.BlochKato.Transverse.SpectrumFinish
import OAI.NumberTheory.Langlands.BlochKato.Transverse.MixedLower
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Valid
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Diamond
import OAI.NumberTheory.Langlands.BlochKato.Transverse.MoorFinish
import OAI.NumberTheory.Langlands.BlochKato.Vertical
import OAI.NumberTheory.Langlands.PhaseNeZero

/-!
# Partial assembly

Combines transverse detector, contact, envelope, spectrum,
ray and anchoring constructions. The `Moored` certificate is
for the energy stage.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


public theorem starter [F.Sound] [SecondCountableTopology G] [T2Space G]
    [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
    [Degree.EnergyAPI.{0}] [PointLift.API.{0}]
    (hb : B.score.Valid) (hk : B.goodᶜ.Finite) (c : Corners F) :
    ∃ R : Radar F, R.symm = c.Lifts ∧ R.Surveyed c ∧ R.Calibrated c ∧ ProjectionLaws R ∧
      R.JetLaws ∧ R.Core ∧ R.AnchorLaws ∧
      ∀ p ∈ B.good, ∃ L, Moored R p L := by
  have resp := responses c.scalar
  let : Machine.API := Machine.api
  obtain ⟨r,a,cal⟩ := calibration c
  obtain ⟨J,j,survey⟩ := Survey.exists_survey c
  let L p := Classical.choice (PointLift.nonempty (legMeasure G p))
  let R : Radar F := {
    symm := c.Lifts
    rel := r
    axis := a
    J := J
    j := j
    rayHt := fun p s => Design.height p s (L p) (j p)
    anchor := fun p s => anchor p s (j p)
    dark := fun p s x z => Design.dark p s (j p z) x
  }
  have adm := resp.toAdmFacts
  have jet : R.JetLaws := Survey.jet survey hb.toSound adm
  have aff := affine resp jet hb.toSound hk
  have cv := covers jet resp
  have deck : Deck c R := ⟨adm,survey,jet,cal,hb.rich⟩
  obtain ⟨q,hq⟩ : B.good.Nonempty := by simpa using hk.infinite_compl.nonempty
  have pr := deck.projection hq
  have day {p} (hp : p ∈ B.good) {s} (hs : 0 < s) : Day R p s (L p) :=
    Dawn.day ⟨hp,hs,jet,adm.free,rfl,fun _ _ => rfl⟩
  have k {p} (hp : p ∈ B.good) : Moored R p (L p) :=
    Current.moored ⟨hp,adm,jet,pr,⟨c,cal⟩,day hp⟩ fun _ => rfl
  refine ⟨R,rfl,survey,cal,pr,jet,?_,?_,fun _ hp => ⟨_,k hp⟩⟩
  · exact {
      affine := aff
      rel_laws := cal.relFit.laws
      rel_val := cal.relFit.val
      axis_laws := fun i _ hp => (cal.axisFit i hp).laws
      axis_val := fun i _ hp => (cal.axisFit i hp).val
      axis_change := fun hp _ ht h _ hx =>
        (cal.axisFit _ hp).change ht h (F.rr.regular_good hx).1
      rel_change := fun hm hn _ hf => deck.rel_change hq hm hn hf
      spectral := deck.spectral pr hb hk aff cv
      ray_valid := fun hp _ hs => (day hp hs).valid
      ray_meas := fun hp _ hs => (day hp hs).meas
      ray_invariant := fun hp _ hs => (day hp hs).invariant
      dark_bot := fun hp _ hs => (day hp hs).dark_bot
      dark_top := fun hp _ hs => (day hp hs).dark_top
      dark_nonneg := fun hp _ hs _ _ => (day hp hs).dark_nonneg _
      dark_integrable := fun hp _ hs => (day hp hs).dark_integrable
      dark_invariant := fun hp _ hs _ hσ _ _ => (day hp hs).dark_invariant hσ _
      shade_diamond := fun hp _ hs _ _ h => (day hp hs).shade_diamond jet adm.free h
    }
  · have mv {M} (hm : M.Tame) (le : F.free ≤ M) : Move F.free M :=
      ⟨.free adm,hm,le⟩
    exact {
      anchor_track := fun hp _ hs _ hm le => ((k hp).choice hs (mv hm le)).track
      moor_free := fun hp _ hs => (k hp).moor_free hs
      moor_le := fun hp _ hs _ _ hm hn le h => (k hp).moor_le hs (mv hm le) ⟨hm,hn,h⟩
      moor_line := fun hp _ hs _ hd hc => (k hp).moor_line hs ⟨hd,hc⟩
      moor_rk := fun hp _ hs _ hm le => (k hp).moor_rk hs (mv hm le)
      depth_nonneg := fun hp _ hs _ hm le _ hx => (k hp).depth_nonneg hs (mv hm le) hx
      contact_le := fun hm hn h _ hd hc _ hp => deck.mixed_lower hp pr ⟨hm,hn,h⟩ ⟨hd,hc⟩
      triangle_cok := fun hm hn h _ hp => deck.triangle_cok hp ⟨hm,hn,h⟩
    }

end OAI.NumberTheory.Langlands.BlochKato.Transverse
