module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.PerturbAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Welcome
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.VIPhysicalZoom

/-!
# The bridge at the old seam

A bridge, once chosen on the static reference to give the correct
marking on a tail, is retained through the perturbations. The time
interval on which the identification holds may shrink; it still
contains a neighborhood of the AP seam. For solutions matched
there the geometric identification at scri already pins down
(without a gauge extension) how their early-normalized shear
should be read in the AP chart.

All old past metric fields are in old units. All identified
markings in the AP chart, and the final news, are in station units
(length factor `M`; thus the AP length unit is `M / ε`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter SmoothBranching.NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open AP AP.Scri
open Physical

abbrev TuneAt (B : Bridge) (M ε : ℝ) (a : V 4 → V 4) (fill : Filling)
    (Y : V 4 → V 4) (L : V 4 → ℝ) (g : V 4 → Mat 4 4) (p : V 4) :=
  Aligned ε Y L fill g p ∧
  ∀ᶠ q in 𝓝 p, W q = 0 → Y q = a (News.Insignia.old M (B.send (q 0) (N q)))

structure Tuned (B : Bridge) (M ε : ℝ) (a : V 4 → V 4) (fill : Filling)
    (Y : V 4 → V 4) (L : V 4 → ℝ) (g : V 4 → Mat 4 4) (U : Set ℝ) : Prop where
  good : B.Good
  scale : B.R = M / ε
  seam {p : V 4} : p 0 ∈ U → W p = 0 → TuneAt B M ε a fill Y L g p

abbrev Sol.Rigged (B : Bridge) (M ε : ℝ) (a : V 4 → V 4) (fill : Filling)
    (s : Sol) (U : Set ℝ) :=
  Tuned B M ε a fill s.b.past.χ s.R s.cap.g U

/-- Rest of the past-solution conditions, in old units. -/
lemma Filling.Good.pastOK {fill : Filling} {r : Rig} {a : V 4 → V 4}
    (hf : fill.Good r a) (hr : r.Good)
    {b : Slab} {k : ℕ∞ω} (hb : b.Early k r) :
    Hearth.PastOK r b.past.K fill.g fill.Ω := by
  have mem {z} (hz : z ∈ b.past.K) : z ∈ r.K ∧ 0 ≤ r.F z := by
    obtain ⟨h, h', _⟩ := (hb.local_iff hz).self_of_nhds.mp hz
    exact ⟨h, h'⟩
  have valid := hf.valid
  refine ⟨hr, fun z hz => ?_, fun z hz he => hf.temporal z (mem hz).1 he.le,
    valid.flat, valid.critical, valid.hessian⟩
  obtain ⟨h, h'⟩ := mem hz
  have ht := (neg_neg_of_pos hr.wall_pos).trans_le h'
  have hu : z ∈ hf.U := by
    rcases hr.scri_or_inside h with hs | hi
    · exact valid.sub hs
    · exact (hf.in_body (hr.interior_iff.mpr ⟨h, hi, ht⟩)).1
  filter_upwards [valid.isOpen.mem_nhds hu] with y hy
  obtain ⟨m, o⟩ := hf.regular hy
  exact ⟨m.contDiffAt, valid.sliced _ hy, o,
    fun hs => ⟨valid.zero _ hs, (hf.face hs).2.symm ▸ hr.dΩ _ hs⟩,
    fun hi => ⟨valid.positive _ ⟨hy, hi⟩, valid.vacuum _ ⟨hy, hi⟩⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
