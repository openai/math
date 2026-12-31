module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitTrack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Peak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CrystalMove

/-!
# Joint high optical normalization and release patch

Statement of the optical processing lemma for use in a wave campaign.
It includes the edge-of-ridge shear comparison and splicing and it
simultaneously finds a suitable patch for emitting the new change of
graph.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

namespace Wave

variable [Zoom] (a : Wave)

/-- The patch lights up here. In particular, on older reducing apertures
we will be near both desired phases if also near the peak. -/
def Glowspot (x : Label K) : Prop :=
  let z := a.base x
  let q := a.p.lens.x z
  |q 2| ≤ a.y.X⁻¹ ^ 2 ∧
  0 < z.2.2 2 ∧
  (20 ≤ a.y.age.val → |a.D x.c| ≤ 3 * a.d 273 →
    2 - K.cos (a.p.slow*z.1 - a.p.patch.1) - K.cos (q 0 - a.p.patch.2) ≤ a.d 353)

/-- Control required of patch values used by the release. -/
def Used (patch : Note) : Prop :=
  ∀ x ∈ slab a.force, patch x ≠ 0 → a.Glowspot x

/-- Fresh tour and width assumptions through grazing.
Although using only legacy turns here, the final release has full loop symmetry. -/
structure Scan (g : Graph) (m : a.Move) : Prop extends a.Fresh g where
  turn : ∀ x ∈ slab a.ridge, ∀ z ∈ disc (a.w 50) (x,(0:NK)), ∀ h,
    a.Turn h → g (z.1+h,z.2) = g z
  arc {x} : m.schedule.Trial x → ∀ z : K → Cylinder K,
    Arc z → (∀ t ∈ delta, z t ∈ disc (a.w 50) (x t,(0:NK))) →
    Arc (fun t => g (z t))

/-- Initial (near-stationary) or renewal off an older book.
Indexed by the gauge used in marking. -/
inductive Startup (g : Graph) : Gauge → Prop
  | initial
      (hfree : ∀ x ∈ slab a.core, a.Free g x)
      (hlit : a.LitAxis g)
      (hfix : ∀ z ∈ a.tube, ∀ h : Label K, h.c = 0 → h.θ = 0 →
        Price (0.25 * a.E) (g (z.1+h,z.2) - g z)) :
      Startup g 0
  | edit {g₀ C₀ r₀}
      (hg₀ : a.Offered g₀)
      (hb : a.Book g₀ C₀ r₀ (a.w 10) a.E a.y.X⁻¹)
      (hr : a.Related g g₀)
      (ha : a.OnAxis g C₀) :
      Startup g C₀

end Wave

class ConsoleTheory : Prop where
  release [Zoom] (a : Wave) (ha : a.Valid)
      (hp : Crystal.Choir a.p a.peak)
      {g C₀} (hg : a.Offered g) (hi : a.Startup g C₀)
      (m : a.Move) (hm : m.Correct) (hs : a.Scan g m) :
    ∃ patch C r h, a.Used patch ∧ a.Release patch g C r h ∧ a.ahead C₀ C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
