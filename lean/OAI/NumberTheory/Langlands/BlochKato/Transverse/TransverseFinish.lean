module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Starter
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Uniform
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Limit
import OAI.NumberTheory.Langlands.BlochKato.Transverse.MoorFinish
import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-!
# Energy laws and conclusion
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M N : F.Model} {x : F.Generic} {d : B.D} {s : ℝ}


variable [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]

section

variable [F.Sound] [SecondCountableTopology G]

omit [F.Sound] [SecondCountableTopology G] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] in
theorem strain_cont (k : Current R p L) {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
    (e : RankHom E F.Generic) (m : Mesh) (M : F.Model) {n} (C : FlagChain F.Generic n) (z) :
    Continuous (fun goal : m.Index → Score2 E =>
      Radar.strain C (R.wind M p z (e.mapScore2 ∘ goal))) := by
  have cw (x) : Continuous (fun goal : m.Index → Score2 E =>
      R.wind M p z (e.mapScore2 ∘ goal) x) := by
    unfold Radar.wind
    apply mcont.comp
    apply continuous_pi; intro s
    refine Continuous.sub (((k.day s.pos).shade_cont z x).comp ?_) continuous_const
    exact (((k.day s.pos).valid z).sf.lip_sun.continuous).comp
      (e.continuous_mapScore2.comp (continuous_apply s))
  unfold Radar.strain
  exact continuous_finsetSum _ fun i _ => (((cw _).sub (cw _)).norm.pow _).div_const _

public theorem finish_energy (jet : R.JetLaws)
    (on : ∀ p ∈ B.good, ∃ L, Moored R p L) :
    R.EnergyLaws where
  defect_integrable hm _ C hc _ hp := jet.defect_integrable hp hm.adm hc
  defect_cost hm _ C hc S hS := jet.defect_cost hm.adm hc S hS
  depth_strain hm le m _ C hc _ hp := by
    obtain ⟨_,k⟩ := on _ hp
    exact k.depth_strain ⟨k.toCurrent.free,hm,le⟩ m C hc
  wind_strain he _ hm _ _ d hd hdc _ Y hy a ha hac hna m _ C hc _ hp := by
    obtain ⟨_,q⟩ := on _ hp
    have k := q.toCurrent
    have H := k.pays (d:=d) (y:=Y) (a:=a) (m:=m) he ⟨hm,hd,fun j => ⟨hd.nonneg j (Finset.mem_univ _),hdc j⟩,
      ⟨ha,hac⟩,hna⟩ C hc
    filter_upwards [H] with z h ha goal twice g
    exact sub_le_iff_le_add'.mp ((h ha).allows
      ((strain_cont k _ m _ C z).sub continuous_const) hy g)

end

public theorem finish [Degree.EnergyAPI.{0}] [PointLift.API.{0}] :
    TransverseAPI where
  radar hb hfin hf c := by
    let : Fam.Sound _ := ⟨hf⟩
    obtain ⟨R,e,_,_,_,j,a,b,m⟩ := starter hb hfin c
    exact ⟨R,⟨j,a,b,finish_energy j m⟩, fun σ => by rw [e]; exact id⟩

end OAI.NumberTheory.Langlands.BlochKato.Transverse
