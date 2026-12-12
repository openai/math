module

import OAI.NumberTheory.Transcendence.Eff.QE
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LoopTemplate
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Semialgebraic
public import OAI.Analysis.Nash.AlgebraicBranch

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Good travel set

As in Caravan. Coordinates, validity, union of path-components.
For clopen reduction reuse IteratedPeriods Nash, as in OAI.NumberTheory.Transcendence.IteratedPeriods.N.Height.SplittingStep.
-/
open _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B}
open HodgeMetric
attribute [local sadef comp] sa_eval
attribute [local sadef] sa_splice

abbrev Yard (ι : Type) := Option ι → ℂ
abbrev Geometry.Arena (G : Geometry B) := Yard ι × G.Params

def stop (B : BoundaryPair E ι) (b : B.U.Mark) := B.open.coord (B.U.loc b)

namespace Cart
variable (C : Cart G)

def address (v : G.Arena) (i : G.Tag) (t : I) :=
  splice v.1 (C.z v.2 i t)

lemma con_address (i) : Continuous (fun v : G.Arena × I => C.address v.1 i v.2) :=
  continuous_splice (by fun_prop)
    ((C.smooth i).continuous.comp (show Continuous (fun v : G.Arena × I =>
      (v.1.2,(v.2:ℝ))) from by fun_prop))

lemma sa_address (i) : SA Set.univ (fun v : G.Arena × I => C.address v.1 i v.2) :=
  sa_splice (by sadef)
    ((C.sa i).comp (show SA Set.univ (fun v : G.Arena × I =>
      (v.1.2,(v.2:ℝ))) from by sadef))

def WeightBasis (v : G.Arena) : Prop :=
  ∀ i t, C.address v i t ∈ G.open.total.good

def Starts (v : G.Arena) : Prop :=
  ∀ b, stop B b = v.1 → Turns (plane G (place B b)) (C.z v.2)

/-- AdmissibleLoops = allowable lot joined through allowable lots to a generator tuple. -/
def AdmissibleLoops (v : G.Arena) : Prop :=
  ∃ u, C.Starts u ∧ JoinedIn {w | C.WeightBasis w} v u

lemma lot_open : IsOpen {v | C.WeightBasis v} := by
  simp only [WeightBasis,Set.ofPred_forall]
  apply isOpen_iInter_of_finite; intro i
  rw [← Set.ofPred_forall]
  exact tubeOpen (G.open.total.isOpen_good.preimage (C.con_address i))

lemma lot_sa : SA Set.univ C.WeightBasis := by
  unfold WeightBasis
  refine SA.forall_finite (fun i => ?_)
  apply SA.all
  exact ((sa_eval G.open.total).comp (C.sa_address i))|>.eq (by sadef) |>.not

variable {C} {v : G.Arena}

lemma AdmissibleLoops.lot (r : C.AdmissibleLoops v) : C.WeightBasis v :=
  let ⟨_,_,j⟩ := r
  j.source_mem

lemma AdmissibleLoops.of_join {w} (r : C.AdmissibleLoops w) (p : JoinedIn {x | C.WeightBasis x} v w) : C.AdmissibleLoops v :=
  let ⟨u,s,j⟩ := r
  ⟨u,s,p.trans j⟩

variable (C)

local instance : LocallyPathConnectedSpace G.Arena :=
  LocallyConvexSpace.toLocallyPathConnectedSpace _

lemma admissibleLoops_open : IsOpen {v | C.AdmissibleLoops v} :=
  isOpen_iff_mem_nhds.mpr fun _ r =>
    mem_of_superset (pathComponentIn_mem_nhds (C.lot_open.mem_nhds (AdmissibleLoops.lot r))) fun _ j =>
      AdmissibleLoops.of_join r (JoinedIn.symm j)

-- package as at ReturnEstimates.Shelter
lemma semialgebraicQE : SA.QE :=
  @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep

lemma admissibleLoops_sa : SA Set.univ C.AdmissibleLoops := by
  have := SASpace.subtype C.lot_sa
  have c : IsClopen {v : Subtype C.WeightBasis | C.AdmissibleLoops v} := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun v r => ?_),
      C.admissibleLoops_open.preimage continuous_subtype_val⟩
    exact mem_of_superset (continuous_subtype_val.continuousAt
      (pathComponentIn_mem_nhds (C.lot_open.mem_nhds v.prop))) fun _ j s =>
        r (AdmissibleLoops.of_join s j)
  have := semialgebraicQE
  obtain ⟨q,s,e⟩ := (OAI.Analysis.Nash.semialgebraic_of_isClopen Set.univ c).extend_pred
  exact (C.lot_sa.and s).congr' fun v =>
    ⟨fun h => (e ⟨v,h.1⟩).mpr h.2, fun h => ⟨h.lot,(e ⟨v,h.lot⟩).mp h⟩⟩

lemma splice_open (b : B.U.Mark) (z : ℂ) :
    splice (stop B b) z ∈ G.open.total.good ↔ z ∈ plane G (place B b) := by
  have p : G.eval (place B b) = G.open.eval (B.U.loc b) :=
    (G.shrink_eval (bedShrinks B) _).symm
  rw [plane,p,G.open.total_good]
  refine ⟨?_,fun m => ⟨_, rfl,m⟩⟩
  rintro ⟨x,e,h⟩
  have : x = B.U.loc b := B.open.injective_coord e
  subst x
  exact h

lemma admissibleLoops_stop (b : B.U.Mark) : ∃ p, C.AdmissibleLoops (stop B b,p) := by
  obtain ⟨p,t⟩ := C.hits b
  refine ⟨p, _, fun a e => ?_, JoinedIn.refl ?_⟩
  · rw [place,B.open.injective_coord e]; exact t
  · obtain ⟨x,l,k,-⟩ := t
    intro i z; rw [address,splice_open]
    change C.z p i _ ∈ _
    rw [k]; exact (l i z).prop

lemma admissibleLoops_hits {x} (m : x ∈ B.open.good) : ∃ p, C.AdmissibleLoops (x,p) := by
  obtain ⟨b,e⟩ := B.U.surjective (B.open.point x m)
  have k : stop B b = x := by rw [stop,e,B.open.coord_point]
  rw [← k]; exact C.admissibleLoops_stop b
