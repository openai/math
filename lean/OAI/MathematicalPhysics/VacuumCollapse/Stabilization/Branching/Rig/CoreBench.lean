module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreTests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Context for the pulse construction

A `KitFamily` (indexed by a compact parameter subset, with some fixed
data) describes a family to be constructed together. `Bench` contains
auxiliaries such as chamber levels and cone chart choices.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.EAlg SmoothBranching.Ultra Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Flash

def equiv : Flash ≃ (V 3 × Ten ℝ × Ten ℝ) where
  toFun p := (p.ξ, p.re, p.im)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace Flash := TopologicalSpace.induced equiv inferInstance

def homeo : Flash ≃ₜ (V 3 × Ten ℝ × Ten ℝ) :=
  equiv.toHomeomorphOfIsInducing ⟨rfl⟩

@[fun_prop] theorem continuous_freq : Continuous Flash.ξ := homeo.continuous.fst
@[fun_prop] theorem continuous_re : Continuous Flash.re := homeo.continuous.snd.fst
@[fun_prop] theorem continuous_im : Continuous Flash.im := homeo.continuous.snd.snd
@[fun_prop] theorem continuous_mk : Continuous (fun p : V 3 × Ten ℝ × Ten ℝ =>
    Flash.mk p.1 p.2.1 p.2.2) := homeo.symm.continuous

end Flash

structure KitFamily (X : Type) where
  K : Set X
  d : X → Kit
  slots : Finset ℕ
  tiny : Finset ℕ := ∅
  beam : ℕ → Beam := fun _ => .strong
  quiet : ℕ → Half := fun _ => .future
deriving Inhabited

abbrev Lot := KitFamily Param

namespace Tracks

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set X} {f : X → V 4 → E} {n : ℕ}

theorem pull (hf : Tracks n K f) {L : Set Y} {w : Y → X} (hc : ContinuousOn w L)
    (hw : MapsTo w L K) : Tracks n L (fun t => f (w t)) :=
  fun _ ht _ hx => (hf _ (hw ht) _ hx).reindex ((hc _ ht).tendsto_nhdsWithin hw)

theorem of_le (hf : Tracks n K f) {m : ℕ} (h : m ≤ n) : Tracks m K f :=
  fun _ ht _ hx => (hf _ ht _ hx).of_le (by exact_mod_cast h)

theorem congr (hf : Tracks n K f) {g} (h : EqOn f g K) : Tracks n K g := by
  intro t ht x hx
  refine (hf _ ht _ hx).congr ?_ (.of_forall (congrFun (h ht)))
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with z hz using congrFun (h hz) _

end Tracks

namespace KitFamily

variable {X Y : Type}

def pull (a : KitFamily X) (L : Set Y) (w : Y → X) : KitFamily Y :=
  ⟨L, fun t => a.d (w t), a.slots, a.tiny, a.beam, a.quiet⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Basic regularity; the profiles are treated separately. -/
structure Steady (a : KitFamily X) (n : ℕ) : Prop where
  compact : IsCompact a.K
  slots : ∀ t ∈ a.K, (a.d t).slots = a.slots
  tiny : ∀ t ∈ a.K, (a.d t).tiny = a.tiny
  beam : ∀ t ∈ a.K, (a.d t).beam = a.beam
  quiet : ∀ t ∈ a.K, (a.d t).quiet = a.quiet
  g : Tracks n a.K (fun t => (a.d t).g)
  f : Tracks n a.K (fun t => (a.d t).f)
  Y : Tracks n a.K (fun t => (a.d t).Y)
  mask : Tracks n a.K (fun t => (a.d t).mask)
  v : ∀ i ∈ a.slots, ContinuousOn (fun t => (a.d t).v i) a.K
  amp : ∀ i ∈ a.slots, ContinuousOn (fun t => (a.d t).amp i) a.K
  red : ContinuousOn (fun t => (a.d t).red) a.K
  flash1 : ContinuousOn (fun t => (a.d t).flash1) a.K
  flash2 : ContinuousOn (fun t => (a.d t).flash2) a.K
  ramp : ContinuousOn (fun t => (a.d t).ramp) a.K

variable {a : KitFamily X} {n : ℕ}

theorem Steady.of_le (h : a.Steady n) {m} (hm : m ≤ n) : a.Steady m :=
  { h with
      g := h.g.of_le hm
      f := h.f.of_le hm
      Y := h.Y.of_le hm
      mask := h.mask.of_le hm }

theorem Steady.pull (h : a.Steady n) {L : Set Y} {w : Y → X} (hL : IsCompact L)
    (hc : ContinuousOn w L) (hw : MapsTo w L a.K) : (a.pull L w).Steady n where
  compact := hL
  slots _ ht := h.slots _ (hw ht)
  tiny _ ht := h.tiny _ (hw ht)
  beam _ ht := h.beam _ (hw ht)
  quiet _ ht := h.quiet _ (hw ht)
  g := h.g.pull hc hw
  f := h.f.pull hc hw
  Y := h.Y.pull hc hw
  mask := h.mask.pull hc hw
  v i hi := (h.v i hi).comp hc hw
  amp i hi := (h.amp i hi).comp hc hw
  red := h.red.comp hc hw
  flash1 := h.flash1.comp hc hw
  flash2 := h.flash2.comp hc hw
  ramp := h.ramp.comp hc hw

end KitFamily

/-- Data in and around a cone chart. `plane` is a family of charts
for constructing the linear waves microlocally near the vertex.
The matrices move the standard frame to metric-orthonormal frames. -/
structure ConePatch where
  ψ : V 4 → V 4
  M : V 4 → Mat 4 4
  plane : V 3 → V 4 → V 4
  planeM : V 3 → V 4 → Mat 4 4
  birth : ℝ → V 4
  aim : ℝ → V 3 → V 3
deriving Inhabited

class Bench where
  weak : Bool
  period : Hy ℕ
  cap0 : Hy ℝ
  cap : Hy ℝ
  budget : Hy ℝ
  /-- Margin for the charts -/
  δ : Hy ℝ
  /-- Radius of cavity, strong placements -/
  cabin : Hy ℝ
  /-- Potential charge threshold, strong placements -/
  charge : Hy ℝ
  pole : Hy (Kit → V 4 → V 4)
  chart : Hy (Kit → Lift → ConePatch)

namespace Bench

open SmoothBranching.Rig.Zoom

variable [Bench]

/-- Top latitude for residual estimates before termination -/
def protect : Hy ℝ := cap + (cap0 - cap) / 4

def amp [Zoom] [Depth] : Hy (Kit → ℕ → ℝ) :=
  fun d => if weak then d.weakAmp r else d.strongAmp b

class Brief : Prop where
  period_std : Std 2 period
  cap0_std : Std 2 cap0
  cap_std : Std 2 cap
  budget_std : Std 2 budget
  δ_std : Std 2 δ
  cabin_std : Std 2 cabin
  charge_std : Std 2 charge
  period_pos : Ev (0 < period)
  caps : Ev (0 < cap ∧ cap < cap0 ∧ (cap0 < 1 ∨ 1 < cap))
  budget_one : Ev (1 ≤ budget)
  δ_pos : Ev (0 < δ)
  δ_lt : Ev (δ < 0.00001)
  cabin_pos : Ev (0 < cabin)
  charge_pos : Ev (0 < charge)
  cabin_small : cabin ≺[spare] 1
  charge_small : charge ≺[spare] 1

export Brief (period_std cap0_std cap_std budget_std δ_std cabin_std charge_std
              period_pos caps budget_one δ_pos δ_lt cabin_pos charge_pos cabin_small charge_small)

end Bench

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
