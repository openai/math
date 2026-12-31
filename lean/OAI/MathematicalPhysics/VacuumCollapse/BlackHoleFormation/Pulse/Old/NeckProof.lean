module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Neck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GeometryLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GeometryUnbend

/-!
# Threading and unbending

The geometric APIs from Smooth Branching already do almost all the work:
we record the chart as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter SmoothBranching.NP SmoothBranching.Coord
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {s : ADS.AFSeed} {l : Leg}

variable (k : Leg.Collar l) {p : V 4}

lemma pull_Z (hp : p ∈ k.c.B) :
    pullback k.c.Z k.rig.g0 p = k.a p ^ 2 • l.g p := by
  have hu := k.c.to_Z hp
  have he : k.c.Y ∘ k.c.Z =ᶠ[𝓝 p] id := by
    filter_upwards [k.c.isOpen.mem_nhds hp] with q hq using k.c.YZ hq
  rw [pullback, k.g0 hu, Leg.Collar.gZ, pullback, ← pull_mul, k.c.YZ hp,
    ← jacmat_comp (k.c.dY hu) (k.c.dZ hp), he.jacmat_eq, jacmat_id, pull_one]
  rfl

variable [Static.API]

lemma iff_Z (hp : p ∈ k.c.B) :
    (k.c.Z p ∈ k.rig.K ∧ 0 ≤ k.rig.F (k.c.Z p)) ↔ p ∈ l.K := by
  change (_ ∈ k.domain ∧ 0 ≤ k.F (k.c.Y (k.c.Z p))) ↔ _
  rw [k.mem_domain (k.c.to_Z hp), k.c.YZ hp]
  exact ⟨fun h => k.F_same h.1 h.2, fun h => ⟨.inl h, k.F_K h⟩⟩

lemma basin (hp : p ∈ l.K) : p ∈ k.c.B := k.basin (.inl hp)

lemma reverse_Z (hp : p ∈ l.K) :
    (Cone.ofSlice (l.g p)).temporal (fun i => -pd i (fun q => k.c.Z q 0) p) := by
  have he : (fun q => k.c.Z q 0) =ᶠ[𝓝 p] k.t := by
    filter_upwards [k.c.isOpen.mem_nhds (basin k hp)] with q hq using (k.time hq).symm
  simp only [he.pd_eq]
  exact (Cone.reverse_temporal ..).mp (k.oriented p hp)

def bundleNeck (hm : l.m = 1) (e : l.σ = id) : Neck k.rig where
  l := l
  α := k.c.Z
  β := k.c.Y
  scale := k.a
  leg := k.leg
  mass := hm
  left p hp := by
    filter_upwards [k.c.isOpen.mem_nhds (basin k hp)] with q hq using k.c.YZ hq
  vertex := k.c.Z_v
  seam x := by simpa only [e, id_eq] using (k.σ_base x).symm
  local_iff p hp := by
    filter_upwards [k.c.isOpen.mem_nhds (basin k hp)] with q hq using iff_Z k hq
  seam_local p hp := by
    filter_upwards [k.c.isOpen.mem_nhds (basin k hp)] with q hq
    change k.F (k.c.Y (k.c.Z q)) = 0 ↔ _
    rw [k.c.YZ hq]
    exact k.F_zero
  scri_local p hp hn := by
    have h := (k.ok (k.O_K hp)).cd_t.continuousAt.eventually
      (lt_mem_nhds (k.t_pos p hp hn))
    filter_upwards [k.c.isOpen.mem_nhds (basin k hp), h] with q hq ht
    have hq' : 0 ≤ k.c.Z q 0 := k.time hq ▸ ht.le
    have hu := k.c.to_Z hq
    have h1 := (k.signs_Y hu hq').1
    have h2 := k.scri_iff hu hq'
    rw [k.c.YZ hq] at h1 h2
    exact ⟨h1.symm, h2⟩
  reverse _ := reverse_Z k
  chart p hp := by
    filter_upwards [k.c.isOpen.mem_nhds (basin k hp)] with q hq
    refine ⟨k.c.cdZ hq, k.det_Z hq, k.dress.cd.contDiffAt, k.dress.pos q, ?_, pull_Z k hq⟩
    rw [k.omega0_apply, k.c.YZ hq]

public lemma Neck.exists_neck [LegAPI] [Cartan.GeometryAPI] [Cartan.GaugeAPI]
    [CurvatureAPI] [BianchiAPI] [SecondAPI] [SurfaceAPI] [Quiet.EdgeAPI]
    (hs : s.Admissible) : ∃ r : Rig, r.Good ∧ r.data = s.d ∧ Nonempty (Neck r) := by
  obtain ⟨h, b, ⟨past, aligned⟩, le⟩ := hs
  have static : s.d.flipK.StaticEnd 1 b.R := by
    intro x hx
    simp [Data.flipK, Data.h, Data.k, h.tail x (le.trans hx), Data.schwarzschild]
  obtain ⟨l, sew, data, mass, -, -, e⟩ := Leg.sew_flip (by decide) past aligned static
  obtain ⟨k⟩ := sew.good.collar
  exact ⟨_, k.good, k.data.trans data, ⟨bundleNeck k mass e⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
