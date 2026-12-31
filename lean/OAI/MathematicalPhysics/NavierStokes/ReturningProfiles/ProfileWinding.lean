module


public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinHomotopyGroups
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileClasses
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SimplyConnectedSpin
public import OAI.AlgebraicTopology.Winding.Family


open OAI.AlgebraicTopology.Homotopy
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open scoped _root_.ContinuousMap Topology
open AlgebraicTopology.Winding

variable [SpaceTheory] [FlowTheory] [PoseGeometry]

namespace ProfileClass

variable {P : ProfileClass} {x y z : P.poses}

/-- Same orbit under proper rotations and shifts. -/
def Related (x y : P.poses) : Prop :=
  ∃ (Q : SO3) (t : ℝ), rotate Q (F t x) = y

omit [PoseGeometry] in
lemma Related.trans (h : Related x y) (h' : Related y z) : Related x z := by
  obtain ⟨Q, t, h⟩ := h
  obtain ⟨R, s, h'⟩ := h'
  have hx := P.returning x.prop
  refine ⟨R * Q, t + s, ?_⟩
  rw [← h', ← h, (hx.shift t).F_rotate, rotate_rotate, hx.F_add]
  rfl

lemma clopen_related (x : P.poses) : IsClopen {y | Related x y} := by
  obtain ⟨r, hr, -, h, -⟩ := PoseGeometry.charts P
  have near (y z : P.poses) (d : dist y z < r) : Related y z :=
    ⟨⟨_, det_expRot _⟩, _, h y y.prop z z.prop d⟩
  exact and_comm.mp ⟨Metric.isOpen_iff.mpr fun y hy ↦ ⟨r, hr, fun z hz ↦
      Related.trans hy (near y z (Metric.mem_ball'.mp hz))⟩,
    isOpen_compl_iff.mp <| Metric.isOpen_iff.mpr fun y hy ↦
      ⟨r, hr, fun z hz h ↦ hy (Related.trans h (near z y hz))⟩⟩

lemma component_iff : y ∈ P.component x ↔ Related x y := by
  constructor
  · exact fun h ↦ (clopen_related x).connectedComponent_subset (x := x) ⟨1, 0, by simp⟩ h
  · rintro ⟨Q, t, h⟩
    let f (p : SO3 × ℝ) : P.poses :=
      ⟨_, P.rotate_mem (P.F_mem x.prop p.2) p.1⟩
    have hc : Continuous f := continuous_induced_rng.mpr
      (continuous_rotate.comp (continuous_fst.subtype_val.prodMk
        ((P.returning x.prop).continuous_F.comp continuous_snd)))
    have hx : f (1, 0) = x := Subtype.ext (by simp [f])
    exact (isPreconnected_range hc).subset_connectedComponent
      ⟨_, hx⟩ ⟨(Q, t), Subtype.ext h⟩

namespace WindingAction

scoped instance : MulAction SO3 (P.component x) where
  smul Q y := ⟨⟨_, P.rotate_mem y.val.prop Q⟩, component_iff.mpr
    ((component_iff.mp y.prop).trans ⟨Q, 0, by simp⟩)⟩
  one_smul _ := Subtype.ext (Subtype.ext (rotate_one _))
  mul_smul _ _ _ := Subtype.ext (Subtype.ext (rotate_rotate ..).symm)

scoped instance : ContinuousSMul SO3 (P.component x) :=
  ⟨continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_rotate.comp
    (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val.subtype_val)))⟩

scoped instance : CompactSpace (P.component x) := by
  have : CompactSpace P.poses := isCompact_iff_compactSpace.mp P.compact
  exact isCompact_iff_compactSpace.mp (isClosed_connectedComponent.isCompact)

end WindingAction

open scoped WindingAction

/-- Shifts on a component. -/
def run (t : ℝ) (y : P.component x) : P.component x :=
  ⟨⟨_, P.F_mem y.val.prop t⟩, component_iff.mpr
    ((component_iff.mp y.prop).trans ⟨1, t, rotate_one _⟩)⟩

namespace Moving

variable (m : P.Moving) (x : P.poses)

include m

/-- Least period modulo proper rotations. -/
def period : ℝ := (PoseGeometry.periods x.prop m).choose

omit [SpaceTheory] [FlowTheory] in
lemma period_pos : 0 < m.period x := (PoseGeometry.periods x.prop m).choose_spec.1

omit [SpaceTheory] [FlowTheory] in
lemma period_iff (s) :
    (∃ Q : SO3, rotate Q x = F s x) ↔ s ∈ AddSubgroup.zmultiples (m.period x) := by
  unfold period
  rw [← (PoseGeometry.periods x.prop m).choose_spec.2]
  exact ⟨fun ⟨Q, h⟩ ↦ ⟨Q, Q.prop, h.symm⟩, fun ⟨Q, hQ, h⟩ ↦ ⟨⟨Q, hQ⟩, h.symm⟩⟩

omit [SpaceTheory] [FlowTheory] in
lemma normal_period (t : ℝ) :
    (∃ Q : SO3, rotate Q x = F (t * m.period x) x) ↔ (t : UnitAddCircle) = 0 := by
  simp [m.period_iff, AddSubgroup.mem_zmultiples_iff,
    (m.period_pos x).ne']

/-- Joint orbit structure based at x. -/
def joint : Joint SO3 (P.component x) where
  x := ⟨x, mem_connectedComponent⟩
  flow t := run (t * m.period x)
  cont := continuous_induced_rng.mpr (continuous_induced_rng.mpr
    (P.continuousOn_F.comp_continuous
      ((continuous_fst.mul continuous_const).prodMk continuous_snd.subtype_val.subtype_val)
      (fun p ↦ ⟨trivial, p.2.val.prop⟩)))
  zero y := by rw [zero_mul]; exact Subtype.ext (Subtype.ext (F_zero _))
  add t s y := by
    rw [add_comm, add_mul]
    exact Subtype.ext (Subtype.ext ((P.returning y.val.prop).F_add ..))
  comm t Q y := Subtype.ext (Subtype.ext ((P.returning y.val.prop).F_rotate ..))
  period t := by
    rw [← m.normal_period x]
    exact exists_congr fun _ ↦ Subtype.ext_iff.trans Subtype.ext_iff
  orbit y := by
    obtain ⟨Q, t, h⟩ := component_iff.mp y.prop
    refine ⟨Q, t / m.period x, ?_⟩
    rw [div_mul_cancel₀ _ (m.period_pos x).ne']
    exact Subtype.ext (Subtype.ext h)
  finite := ((PoseGeometry.finite_stabilizer x.prop).preimage
    Subtype.val_injective.injOn).subset fun _ h ↦ congrArg (fun a : P.component x ↦ a.val.val) h

/-- The phase of the return. -/
def angle : C(P.component x, UnitAddCircle) := (m.joint x).phase

lemma complete {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] (hK : OnLine K) :
    Complete fun k : K ↦ (m.angle x).comp (ContinuousMap.evalPoint k) := by
  have := P.connector.connectedPath x
  exact curves hK (P.connector.component x) (m.angle x) (m.joint x).x
    (m.joint x).onto (m.joint x).finite_kernel (m.joint x).hasSection

end Moving
end ProfileClass

variable [BasinTopology]

namespace Schedule.UniformClass

variable {s : Schedule} {P : ProfileClass} (h : s.UniformClass P) (m : P.Moving)
    (y : P.poses)

/-- Evaluation followed by the phase. -/
def angle (k : s.K) : C(h.B₀ y, UnitAddCircle) :=
  ((m.angle y).comp (ContinuousMap.evalPoint k)).comp (h.fit₀ y).toFun

lemma angle_apply (k : s.K) (x : h.B₀ y) :
    h.angle m y k x = m.angle y (h.fit₀ y x k) := rfl

lemma winding : Complete (h.angle m y) :=
  (m.complete y s.onLine).pull (h.fit₀ y)

end Schedule.UniformClass

namespace Schedule.Partition

variable {s : Schedule} {ι : Type} [Fintype ι] (d : s.Partition ι)
    (h : s.Good) (m : ∀ i, (d.profile i).Moving) (y : ∀ i, (d.profile i).poses)

def angles (k : s.K) :
    C(∀ i, C(d.piece i, (d.profile i).component (y i)), UnitAddCircle) :=
  let i := (d.cover k).choose
  (((m i).angle (y i)).comp (ContinuousMap.evalPoint ⟨k, (d.cover k).choose_spec.1⟩)).comp (.eval i)

omit [Fintype ι] [BasinTopology] in
lemma angles_piece (i : ι) (k : d.piece i) :
    d.angles m y k =
      (((m i).angle (y i)).comp (ContinuousMap.evalPoint k)).comp (.eval i) := by
  rcases k with ⟨k, hk⟩
  obtain rfl := (d.cover k).choose_spec.2 i hk
  rfl

/-- Evaluation followed by the phase. -/
def angle (k : s.K) : C(d.B₀ h y, UnitAddCircle) :=
  (d.angles m y k).comp (d.fit₀ h y).toFun

lemma angle_apply (i : ι) (k : d.piece i) (x : d.B₀ h y) :
    d.angle h m y k x = (m i).angle (y i) (d.fit₀ h y x i k) := by
  rw [angle, angles_piece]
  rfl

lemma winding : Complete (d.angle h m y) :=
  (products (fun i ↦ (m i).complete (y i) (d.onLine i))
    (d.angles_piece m y) d.isOpen (fun k ↦ (d.cover k).exists)).pull
      (d.fit₀ h y)

end Schedule.Partition
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
