module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Cost
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Weight
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.WeightFacts
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Passing energy costs between far and compact estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped SmoothBranching.Ultra.Grow

open SmoothBranching.Ultra Filter
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A far slice weight which has the appropriate temporal size where
far and compact methods overlap. -/
def Fits (l : Level) (w : V 4 → ℝ) : Prop :=
  ∀ {d : Drum} (z : ∀ [UIdx], d.zone.Loc), 1 ≲ x z →
    √(w z) ≐ l.weight (z.val 0)

theorem fits_far (l : Level) : Fits l (farWeight l) := by
  intro d z hx
  ugrow [hx, weight_facts l z]

theorem fits_transport (l : Level) : Fits l (transportWeight l) := by
  intro d z hx
  ugrow [hx, weight_transport l z, fits_far l z hx, weight_x z,
    weight_far_pos l z]

theorem fits_deep (l : Level) : Fits l (deepWeight l) := by
  intro d z hx
  ugrow [hx, weight_deep l z, weight_x z]

theorem Fits.bulk {l : Level} {w : V 4 → ℝ} (hw : Fits l w) (weak : Bool) :
    Fits l (bulkWeight w weak) := by
  intro d z hx
  cases weak <;> simp [bulkWeight] <;> ugrow [hw z hx, weight_x z, hx]

/-- An undistinguished field near the overlap. -/
structure Edge (f : Jet d.zone E)
    (l : Level) (n : ℕ) (ε : Hy ℝ) (θ : Bool) (t : d.Time) : Prop where
  slice (r : d.Time) (hr : r ≤ t) :
    ∀ᶠ p in r.slice.probes, Ev (x p.x ≤ 1/8) → 1 ≲ x p.x →
      Jet.ZCap p.x n θ f (ε * p.A / l.weight (p.x.val 0))
  bulk :
    ∀ᶠ p in t.bulk.probes, Ev (x p.x ≤ 1/8) → 1 ≲ x p.x →
      Jet.ZCap p.x n θ f (ε * p.A / l.weight (p.x.val 0))

variable {f : Jet d.zone E} {l : Level} {w : V 4 → ℝ} {weak : Bool}
  {n : ℕ} {ε : Hy ℝ} {θ : Bool} {t : d.Time}

theorem FarCost.edge (hf : FarCost f w weak n ε θ t) (hw : Fits l w) :
    Edge f l n ε θ t where
  slice r hr := (hf.slice r hr).mono fun p hp hg hx =>
    (hp hg).trans (by ugrow [hw p.x hx])
  bulk := hf.bulk.mono fun p hp hg hx =>
    (hp hg).trans (by ugrow [hw.bulk weak p.x hx])

theorem Edge.energy (hf : Edge f l n ε true t) (hw : Fits l w)
    (hb : FarCost f w weak n ε false t) (hi : FarCost f w weak n ε true 0) :
    EnergyData f w weak n ε t where
  bound := hb
  init := hi
  compactSlice r hr := (hf.slice r hr).mono fun p hp hg hx =>
    (hp hg hx).trans (by ugrow [hw p.x hx])
  compactBulk := hf.bulk.mono fun p hp hg hx =>
    (hp hg hx).trans (by ugrow [hw.bulk weak p.x hx])

theorem Edge.map {g : Jet d.zone F} (hf : Edge f l n ε θ t)
    (h : ∀ (z : ∀ [UIdx], d.zone.Loc) (s : Hy ℝ),
      Jet.ZCap z n θ f s → Jet.ZCap z n θ g s) :
    Edge g l n ε θ t where
  slice r hr := (hf.slice r hr).mono fun _ hp hg hx => h _ _ (hp hg hx)
  bulk := hf.bulk.mono fun _ hp hg hx => h _ _ (hp hg hx)

/-- Transfer costs under a bounded multiplier or similar. -/
theorem FarCost.transfer {g : Jet d.zone F} (hf : FarCost f w weak n ε θ t)
    (h : ∀ (z : ∀ [UIdx], d.zone.Loc) (s : Hy ℝ),
      Jet.ZCap z n θ f s → Jet.ZCap z n θ g s) :
    FarCost g w weak n ε θ t where
  slice r hr := (hf.slice r hr).mono fun _ hp hg => h _ _ (hp hg)
  bulk := hf.bulk.mono fun _ hp hg => h _ _ (hp hg)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
