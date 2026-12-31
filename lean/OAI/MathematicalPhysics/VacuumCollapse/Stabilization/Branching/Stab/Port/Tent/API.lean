module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PortScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Core
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Safety
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tent

/-!
# Filling across tents (Hj4)

After recovering pure-gauge up to trace outside small separated tents,
extend across the tents by local distributional wave development; the only
trace freedom modulo gauge will be constant scaling. We package the result
for use with forward (interior) fields and supported adjoint fields.
Conventions of `Beat`, in particular "gauge" uses the physical Lie derivative,
reported in chamber normalization.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter
open SmoothBranching.Distr SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Port.Beat
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "M" => V 4
local notation "G" => Ten ℝ

section

variable {e : Cal.Env} {n : ℕ}

structure Roof [Cal.SiteCore] (b : Scope e n) : Prop where
  header : Cal.Header e.farm (Cal.cap false) b.shell
  safety : e.safety.Valid e.farm b.shell
  innerWard (y : V 3) : rad y = 0.099 → ∃ d : ℝ, 0 < d ∧ d ≤ 0.00001 ∧
    Coord.NoHomothety (Coord.pullback Cyl.ofI (Cyl.met b.shell.g)) (Metric.ball (tx 0 y) d)
  period : b.P = b.shell.P
  sm (x : M) : x ∈ b.heart → Sm b.g x
  sliced (x : M) : x ∈ b.closedInside → ∀ᶠ t in 𝓝 x, Sliced (b.g t)

/-- Forward result. -/
structure Front (b : Scope e n) (w : M → G) (X : M → M) (c : ℝ) : Prop where
  sm (x : M) : x ∈ b.inside → Sm X x
  eq (x : M) : x ∈ b.inside → w x = gauge b.g X x + c • ten (b.g x)

/-- Supported adjoint result. -/
structure Rear (b : Scope e n) (w : Sq (M → G)) (X : Sq (M → M)) : Prop where
  weak (x : M) : x ∈ b.punctured → Weak X x
  eq (x : M) : x ∈ b.heart → w =ᵈ[x] gauge b.g X
  zero (x : M) : x ∈ b.punctured → x ∉ b.closedInside → X =ᵈ[x] 0

/-- Partial result off tents. -/
structure Trace (g : Bichar.Met) (w : Sq (M → G)) (X : Sq (M → M)) (f : Sq (M → ℝ))
    (x : M) : Prop where
  weak_X : Weak X x
  weak_f : Weak f x
  eq : w =ᵈ[x] (fun z => gauge g X z + f z • ten (g z))

end

/-! ## Prolongation -/

def lieAt (g : M → G) (X : M → M) (x : M) : G :=
  EAlg.lie (j1 g x) (j1 X x)

abbrev Step := Jet1 M × (Fin 4 → G) →L[ℝ] Jet1 M

structure Prolongs (s : Jet2 G → Fin 4 → Step) : Prop where
  cd {q : Jet2 G} : (mat q.1.1).det ≠ 0 → ContDiffAt ℝ ∞ s q
  eq {g : M → G} {X : M → M} {x : M} (hg : ContDiffAt ℝ 2 g x)
    (hn : (mat (g x)).det ≠ 0) (hX : ContDiffAt ℝ 2 X x) (i : Fin 4) :
    pd i (j1 X) x = s (j2 g x) i (j1 X x, grad (lieAt g X) x)

def prolong : Jet2 G → Fin 4 → Step := Classical.epsilon Prolongs

/-! ## APIs -/

variable [Cal.SiteCore]

class API : Prop where
  prolongs : Prolongs prolong

  fill_front {e n} {b : Scope e n} (r : Roof b) {w : M → G}
      {X₀ : Sq (M → M)} {f : Sq (M → ℝ)}
      {y : Sq (Sky → ℝ)} (hv : ∀ x ∈ b.inside, (Shade.mk b.g w y).Vacuum x)
      (ht : ∀ x ∈ b.inside, x ∉ e.safety.tent → Trace b.g w X₀ f x) :
      ∃ (X : M → M) (c : ℝ), Front b w X c ∧
        ∀ x ∈ b.inside, x ∉ e.safety.tent → X =ᵈ[x] X₀
  -- `hv` implies Sm w x, via Weak.reps

  fill_rear {e n} {b : Scope e n} (r : Roof b) {w : Sq (M → G)}
      {X₀ : Sq (M → M)} {f : Sq (M → ℝ)}
      {y : Sq (Sky → ℝ)} (hv : ∀ x ∈ b.heart, (Shade.mk b.g w y).Vacuum x)
      (ht : ∀ x ∈ b.heart, x ∉ e.safety.tent → Trace b.g w X₀ f x)
      (hwe : ∀ x ∈ b.heart, ∀ᶠ z in 𝓝 x, z ∉ b.closedInside → w =ᵈ[z] 0)
      (hxe : ∀ x ∈ b.heart, x ∉ e.safety.tent →
          ∀ᶠ z in 𝓝 x, z ∉ b.closedInside → X₀ =ᵈ[z] 0) :
      ∃ X : Sq (M → M), Rear b w X

  front_add {e n} {b : Scope e n} (r : Roof b) {w X c v Y d} :
    Front b w X c → Front b v Y d → Front b (w+v) (X+Y) (c+d)
  front_smul {e n} {b : Scope e n} (r : Roof b) {w X c} (d : ℝ) :
    Front b w X c → Front b (d • w) (d • X) (d * c)
  front_shift {e n} {b : Scope e n} (r : Roof b) {w X c} :
    Front b w X c → Front b (fun z => w (z + tx b.P 0)) (fun z => X (z + tx b.P 0)) c
  front_uniq {e n} {b : Scope e n} (r : Roof b) {w X c v Y d} :
    Front b w X c → Front b v Y d → EqOn w v b.inside →
      EqOn X Y b.inside ∧ c = d

  front_extend {e n} {b : Scope e n} (r : Roof b) {k : ℕ} (hk : 1 ≤ k) {w X c} :
    Front b w X c →
    (∀ x ∈ b.closedInside, ContDiffAt ℝ (k+2) b.g x) →
    (∀ x ∈ b.closedInside, ContDiffAt ℝ (k+1) w x) →
      ∃ Y, Front b w Y c ∧ ∀ x ∈ b.closedInside, ContDiffAt ℝ k Y x

  rear_add {e n} {b : Scope e n} (r : Roof b) {w v : Sq (M → G)} {X Y : Sq (M → M)} :
    Rear b w X → Rear b v Y → Rear b (w+v) (X+Y)
  rear_smul {e n} {b : Scope e n} (r : Roof b) {w : Sq (M → G)} {X : Sq (M → M)} (d : ℝ) :
    Rear b w X → Rear b (d • w) (d • X)
  rear_shift {e n} {b : Scope e n} (r : Roof b) {w : Sq (M → G)} {X : Sq (M → M)} :
    Rear b w X → Rear b (fun z => w (z + tx b.P 0)) (fun z => X (z + tx b.P 0))
  rear_uniq {e n} {b : Scope e n} (r : Roof b) {w v : Sq (M → G)} {X Y : Sq (M → M)} :
    Rear b w X → Rear b v Y → (∀ x ∈ b.heart, w =ᵈ[x] v) →
      ∀ x ∈ b.punctured, X =ᵈ[x] Y

  rear_prolong {e n} {b : Scope e n} (r : Roof b) {w : Sq (M → G)} {X : Sq (M → M)}
      (h : Rear b w X) {x : M} (hx : x ∈ b.heart) (i : Fin 4) :
    pd i (j1 X) =ᵈ[x] (fun z =>
      prolong (j2 (phys b.g) z) i (j1 X z, grad (scaled w) z))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tent
