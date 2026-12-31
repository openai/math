module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SimultaneousTracking
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CompactPairLifting
public import Mathlib.Analysis.Convex.Contractible

/-!
# Topology of the common basin

Statements for Paper V Theorem 1.8 and Lemma 17.2; also contractions and examples.

We use the presentation of M as a space of sections on K;
see Schedule.Defs for the identification with the partitioned
definition of M in the manuscript.

* `s.Good`: locally constant assignment of stable classes.
* `s.map`: Σ (physical time, site and fitted pose), totalized.
* `s.over U`: Σ⁻¹(U) within the common basin.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Set ContinuousMap
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

namespace Schedule

/-- Shift the pose clock, leaving time and site unchanged. -/
def tick (t : ℝ) (a : Settings) : Settings :=
  (a.1, a.2.1, F t a.2.2)

/-- Invariance under adding the same clock shift to every pose. -/
def Invariant {s : Schedule} (U : Set s.M) : Prop :=
  ∀ t, ∀ a ∈ U, ∀ b : s.M, (∀ ν, b.val ν = tick t (a.val ν)) → b ∈ U

/-- Part of the common basin lying over U. -/
def over (s : Schedule) (U : Set s.M) : Set H :=
  {f ∈ s.B | ∃ a ∈ U, a.val = s.map f}

end Schedule

/-- Theorem 1.8 and the relative lifting lemma used to prove it.
In each case we specify the *map* giving the homotopy equivalence. -/
class BasinTopology : Prop where
  /-- Σ for the full common basin. -/
  full {s : Schedule} (h : s.Good) :
    ∃ e : s.B ≃ₕ s.M, ∀ x, (e x).val = s.map x

  /-- Thus also the map of fitted poses (for any finite compact partition
  subordinate to the assignment). -/
  poses {s : Schedule} (h : s.Good) {ι : Type} [Fintype ι] (d : s.Partition ι) :
    ∃ e : s.B ≃ₕ (∀ i, C(d.piece i, (d.profile i).poses)),
      ∀ x i ν, (e x i ν).val = (s.map x ν).2.2

  /-- Σ even over an arbitrary clock-invariant open set of settings.
  Also includes Lemma 17.2, strengthened from disks to general compact metric pairs. -/
  restricted {s : Schedule} (h : s.Good) {U : Set s.M}
      (hU : IsOpen U) (hi : Schedule.Invariant U) :
    ∃ e : s.over U ≃ₕ U, (∀ x, (e x).val.val = s.map x) ∧ CompactLifting e.toFun

/-!
## Contracting the event coordinates; examples

The settings space splits into events (time-site curves) × pose curves.
The first factor can be contracted, even with convex restrictions.

Also specialize the topology result:
* `BasinTopology.over_events`: open convex restrictions on events.
* `BasinTopology.single_class`: homotopy type C(K, P).
* `BasinTopology.interval`: type P (includes one viscosity).
* `BasinTopology.pair`: type P × P.
-/

namespace Schedule

variable (s : Schedule)

/-- Continuous prescriptions of time and site. -/
def events : Set C(s.K, ℝ × R3) :=
  {f | ∀ ν, 0 < (f ν).1}

theorem events_nonempty : s.events.Nonempty :=
  ⟨.const _ (1, 0), fun _ ↦ zero_lt_one⟩

theorem convex_events : Convex ℝ s.events :=
  fun _ hf _ hg _ _ ha hb hab ν ↦
    convex_Ioi (0 : ℝ) (mem_Ioi.mpr (hf ν)) (mem_Ioi.mpr (hg ν)) ha hb hab

/-- Projection to the time-site coordinates. -/
def event : C(s.M, C(s.K, ℝ × R3)) :=
  let e : C(s.M × s.K, Settings) := ⟨fun z ↦ z.1.val z.2, by fun_prop⟩
  ((fst.prodMk (fst.comp snd)).comp e).curry

theorem event_mem (a : s.M) : s.event a ∈ s.events :=
  fun ν ↦ (a.2 ν).1

/-- Continuous prescriptions of poses. -/
def poseCurves : Set C(s.K, E) :=
  s.sections ProfileClass.poses

variable {s} {W : Set C(s.K, ℝ × R3)}

theorem invariant_events : Invariant (s.event ⁻¹' W) := by
  intro _ a ha b hb
  have : s.event b = s.event a := ContinuousMap.ext fun ν ↦
    (congrArg (fun z : Settings ↦ (z.1, z.2.1)) (hb ν) : _)
  exact mem_preimage.mpr (this.symm ▸ mem_preimage.mp ha)

/-- Product decomposition over prescribed event constraints. -/
def decompose (hW : W ⊆ s.events) :
    ↥(s.event ⁻¹' W) ≃ₜ W × s.poseCurves := by
  let P : C(s.M × s.K, E) := ⟨fun z ↦ (z.1.val z.2).2.2, by fun_prop⟩
  let p : C(s.M, s.poseCurves) :=
    ⟨_, P.curry.continuous.subtype_mk fun a ν ↦ (a.2 ν).2.2⟩
  let Q : C((W × s.poseCurves) × s.K, Settings) :=
    ⟨fun z ↦ ((z.1.1.val z.2).1, (z.1.1.val z.2).2, z.1.2.val z.2), by fun_prop⟩
  let q : C(W × s.poseCurves, s.M) := ⟨_, Q.curry.continuous.subtype_mk fun a ν ↦
    ⟨hW a.1.2 ν, trivial, a.2.2 ν⟩⟩
  exact {
    toFun a := (⟨s.event a, a.2⟩, p a)
    invFun a := ⟨q a, a.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }

/-- Contract the event factors (even with convex restrictions). -/
def contract (hW : W ⊆ s.events) (hne : W.Nonempty) (hc : Convex ℝ W) :
    ↥(s.event ⁻¹' W) ≃ₕ s.poseCurves :=
  letI := hc.contractibleSpace hne
  let e := (ContractibleSpace.hequiv_unit W).some.prodCongr (.refl s.poseCurves)
  (decompose hW).toHomotopyEquiv.trans
    (e.trans (Homeomorph.uniqueProd _ _).toHomotopyEquiv)

/-- Unrestricted. -/
def toPoses (s : Schedule) : s.M ≃ₕ s.poseCurves :=
  let h : univ = s.event ⁻¹' s.events :=
    (eq_univ_of_forall (fun a ↦ mem_preimage.mpr (s.event_mem a))).symm
  let e := (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr h)
  e.toHomotopyEquiv.trans (contract subset_rfl s.events_nonempty s.convex_events)

theorem toPoses_apply (a : s.M) (ν : s.K) :
    (s.toPoses a).val ν = (a.val ν).2.2 := rfl

/-- If K is an interval, deformation onto the constant functions. -/
theorem deform_interval (hK : Convex ℝ s.K) (ν : s.K)
    (X : Type) [TopologicalSpace X] :
    (ContinuousMap.id C(s.K, X)).HomotopicRel
      (const'.comp ⟨_, continuous_eval_const ν⟩) (range (const _)) := by
  let line (t : unitInterval) (μ : s.K) : s.K :=
    ⟨AffineMap.lineMap μ.val ν.val t.val, hK.lineMap_mem μ.2 ν.2 t.2⟩
  let H : C((unitInterval × C(s.K, X)) × s.K, X) :=
    ⟨fun z ↦ z.1.2 (line z.1.1 z.2), by unfold line; fun_prop⟩
  refine ⟨⟨⟨H.curry, fun f ↦ ContinuousMap.ext fun μ ↦ ?_,
    fun f ↦ ContinuousMap.ext fun μ ↦ ?_⟩, by rintro _ _ ⟨_, rfl⟩; rfl⟩⟩
  · exact congrArg f (Subtype.ext (AffineMap.lineMap_apply_zero ..))
  · exact congrArg f (Subtype.ext (AffineMap.lineMap_apply_one ..))

/-- Over finite K we can simply evaluate at every viscosity. -/
def everyPose (s : Schedule) [Finite s.K] : s.poseCurves ≃ₜ (∀ ν, (s.assign ν).poses) where
  toFun a ν := ⟨a.val ν, a.2 ν⟩
  invFun y := ⟨⟨fun ν ↦ (y ν).val, continuous_of_discreteTopology⟩, fun ν ↦ (y ν).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_invFun := Continuous.subtype_mk (continuous_of_continuous_uncurry _
    (continuous_prod_of_discrete_right.mpr fun ν ↦
      show Continuous (fun y : ∀ ν, (s.assign ν).poses ↦ (y ν).val) from
        (continuous_apply ν).subtype_val)) _

end Schedule

namespace BasinTopology

open Schedule

variable {s : Schedule} [BasinTopology]

/-- Pose-map conclusion with open convex restrictions on the event curves. -/
theorem over_events (h : s.Good) {W : Set C(s.K, ℝ × R3)}
    (hW : W ⊆ s.events) (hne : W.Nonempty) (hc : Convex ℝ W)
    (ho : IsOpen (s.event ⁻¹' W))
    {ι : Type} [Fintype ι] (d : s.Partition ι) :
    ∃ e : s.over (s.event ⁻¹' W) ≃ₕ (∀ i, C(d.piece i, (d.profile i).poses)),
      ∀ x i ν, (e x i ν).val = (s.map x ν).2.2 := by
  obtain ⟨e, he, -⟩ := restricted h ho invariant_events
  exact ⟨(e.trans (contract hW hne hc)).trans
    (d.factor ProfileClass.poses).toHomeomorph.toHomotopyEquiv, fun x i ν ↦ by rw [← he x]; rfl⟩

variable {P : ProfileClass}

/-- For a single class. -/
theorem single_class (h : s.Good) (hc : ∀ ν, s.assign ν = P) :
    ∃ e : s.B ≃ₕ C(s.K, P.poses), ∀ x ν, (e x ν).val = (s.map x ν).2.2 := by
  obtain ⟨e, he⟩ := full h
  exact ⟨(e.trans s.toPoses).trans
    (constantFactor hc ProfileClass.poses).toHomeomorph.toHomotopyEquiv,
    fun x ν ↦ by rw [← he x]; exact toPoses_apply (e x) ν⟩

/-- On an interval (including a single viscosity). -/
theorem interval (h : s.Good) (hK : Convex ℝ s.K) (ν : s.K) :
    ∃ e : s.B ≃ₕ (s.assign ν).poses, ∀ x, (e x).val = (s.map x ν).2.2 := by
  have := isPreconnected_iff_preconnectedSpace.mp hK.isPreconnected
  obtain ⟨e, he⟩ := single_class h (fun μ ↦ h.1.apply_eq_of_preconnectedSpace μ ν)
  exact ⟨e.trans ⟨⟨_, continuous_eval_const ν⟩, const',
    (deform_interval hK ν _).homotopic.symm, .refl _⟩, fun x ↦ he x ν⟩

/-- At two viscosities (in particular P × P when both carry the same class). -/
theorem pair (h : s.Good) (i : Fin 2 ≃ s.K) :
    ∃ e : s.B ≃ₕ (s.assign (i 0)).poses × (s.assign (i 1)).poses,
      ∀ x, ((e x).1.val, (e x).2.val) = ((s.map x (i 0)).2.2, (s.map x (i 1)).2.2) := by
  have := Finite.of_surjective i i.surjective
  obtain ⟨e, he⟩ := full h
  let g := (s.everyPose.trans (Homeomorph.piCongrLeft i).symm).trans (Homeomorph.piFinTwo _)
  exact ⟨(e.trans s.toPoses).trans g.toHomotopyEquiv, fun x ↦ by rw [← he x]; rfl⟩

end BasinTopology

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
