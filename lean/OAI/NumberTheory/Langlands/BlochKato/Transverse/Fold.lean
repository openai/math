module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Seed
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.TransverseFinish
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Visible
import OAI.NumberTheory.Langlands.BlochKato.Transverse.MoorFinish
import OAI.NumberTheory.Langlands.BlochKato.Transverse.VarianceLaw
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Balance
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Mirror
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Distribution
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Loupe
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Rigid
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Shadow.Expense

/-! Finite-mesh variance assembly. -/


namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands
open Section Fam Model _root_.MeasureTheory _root_.Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]

private lemma stillTests {R : Radar F} {M : F.Model} (jet : R.JetLaws) (hm : M.Admissible) :
    StillTests R M := by
  intro S h m b
  constructor
  · refine ⟨h, fun p => ?_⟩
    have hp := h _ p.property
    exact ⟨Eventually.of_forall fun z s => Shadow.still_floats (jet.film_model hp z hm) s.pos,
      fun _ _ => ⟨fun _ => by dsimp [b, stillBasin]; exact jet.meas hp ..,
        fun _ _ _ => by dsimp [b, stillBasin]; exact jet.meas hp ..⟩⟩
  · intro A
    exact ⟨fun _ _ => 0, fun _ => integrable_const _, by simp, fun p =>
      Eventually.of_forall fun z =>
        Shadow.still_paid (jet.film_model (h _ p.property) z hm) ((A p).pos z)⟩

public theorem fold [SecondCountableTopology G] [T2Space G]
    [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
    [Degree.EnergyAPI.{0}] [PointLift.API.{0}]
    (hb : B.score.Valid) (hfin : B.goodᶜ.Finite) (c : Corners F) :
    ∃ R : Radar F, Seed R c := by
  obtain ⟨R, e, d, cal, pr, j, r, a, k⟩ := starter hb hfin c
  refine ⟨R, ⟨j,r,a,finish_energy j k⟩, e, d, cal, pr, fun M hm =>
    ⟨awards j hm, fair j hm, stillTests j hm, moments j hm, mirrorFacts j hm,
      triangleTests j hm, visibleTests j hm, ?_, rigidity j hm⟩⟩
  intro ht le p hp s hs x hx
  obtain ⟨_,q⟩ := k p hp
  filter_upwards [q.depth_trail hs ⟨q.toCurrent.free,ht,le⟩ hx] with z hz
  exact neg_neg _ |>.symm.trans (congrArg Neg.neg (Trail.second_eq hz).symm)
