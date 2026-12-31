module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Trajectory estimates: hypotheses

Reference corridor:
* One label of one geometry `L`. Arc in the deep chart (`DeepRef`).
* And optionally arc in master, starting from time mid (`ArcRef`).
* Ordinary bounds in the halos, i.e. at power-close points.

Low comparison:
* `NearDeep`, `NearArc`: power-close geometry, using the same halos.
  In particular no assumptions on trajectories of the second geometry.

High estimates:
* `DeepJets`, `ArcJets`: coefficient estimates for plots through that
  second geometry.
* These are endpoint tests: e.g., to handle time-dependent parameter costs,
  use the cost at the endpoint throughout the test.

Results in `Low` and `High`. ERibbon.1.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch

set_option autoImplicit false
open scoped Accelerate

open Filter Topology Set Function
open Ray (Phase)

section

variable (K : Scale)

/-- In the same halo: power-close. -/
abbrev Halo {Y : Type} [NormedAddCommGroup Y] (x y : ℋ Y) : Prop :=
  ¬ K.g.Dom (1 : ℋ ℝ) ‖x - y‖

variable (L : ℋ Launch) (s : ℋ ℝ) (w : ℋ (Phase 3))

/-- Test in comoving phase space (and on the time interval). -/
def DTest (P : ℋ ℝ → ℋ (Phase 3) → Prop) : Prop :=
  ∀ r : ℋ ℝ, Ev (r ∈ uIcc L.lo s) →
    ∀ z : ℋ (Phase 3), Halo K z (L.Z r w) → P r z

/-- Test across the seam at mid: comoving event. -/
def SeamTest (P : ℋ (X 4) → Prop) : Prop :=
  ∀ z : ℋ (Phase 3), Halo K z (L.Z L.mid w) → P (Ray.event L.mid z)

/-- Test in master: around each event from mid on. -/
def MTest (P : ℋ (X 4) → Prop) : Prop :=
  ∀ r : ℋ ℝ, Ev (r ∈ Icc L.mid s) →
    ∀ x : ℋ (X 4), Halo K x (L.E r w) → P x

abbrev shell (L : Launch) : ℝ × Phase 3 → Phase 3 :=
  uncurry (Ray.rhs L.moving 0)

/-- Reference corridor, deep leg: subpower duration, exponential field decay. -/
structure DeepRef : Prop where
  time : Ev (L.lo ≤ s + 1 ∧ s ≤ 0 ∧ L.lo ≤ 0)
  duration : K.g.Dom (s - L.lo) 1
  deep : Ev (L.Deep s w)
  compact (r : ℋ ℝ) (hr : Ev (r ∈ uIcc L.lo s)) :
    ordinary.Dom (L.Z r w) 1 ∧ ordinary.Dom (1 : ℋ ℝ) ‖(L.Z r w).2‖
  chart : DTest K L s w fun r z => Ev (L.Chart (Ray.event r z))
  field : ∃ a : ℝ, 0 < a ∧ DTest K L s w fun r z =>
    ordinary.Sym 3 L.shell (r, z) (fun _ => 1) (Real.exp (a * r))

/-- Reference corridor through a second (bounded duration) leg in master. -/
structure ArcRef : Prop where
  deep : DeepRef K L L.mid w
  time : Ev (L.lo ≤ L.mid ∧ L.mid ≤ s)
  duration : ordinary.Dom L.mid 1 ∧ ordinary.Dom s 1
  runs : Ev (L.Runs s w)
  compact (r : ℋ ℝ) (hr : Ev (r ∈ Icc L.mid s)) :
    ordinary.Dom (L.state r w) 1 ∧
    ordinary.Dom (1 : ℋ ℝ) (L.rate (L.state r w))
  seam : SeamTest K L w fun x =>
    ordinary.Sym 4 L.C x (fun _ => 1) 1 ∧
    ordinary.Dom (1 : ℋ ℝ) (jac L.C x).det
  field : MTest K L s w fun x =>
    Ev (MetricAt 3 L.G x ∧ Oriented (L.G x) (L.T x)) ∧
    ordinary.Sym 4 L.G x (fun _ => 1) 1 ∧ ordinary.Sym 3 L.T x (fun _ => 1) 1 ∧
    ordinary.Dom (1 : ℋ ℝ) (L.G x).det ∧
    ordinary.Dom (1 : ℋ ℝ) ((L.G x).inv.bil (L.T x) (L.T x))

variable (M : ℋ Launch) (ε : ℋ ℝ)

/-- Second geometry agrees at low order to error ε up to subpowers,
on the reference deep corridor. -/
structure NearDeep : Prop extends DeepRef K L s w where
  tiny : ¬ K.g.Dom (1 : ℋ ℝ) ε
  same : Ev (M.lo = L.lo)
  geomet : DTest K L s w fun r z =>
    Ev (M.Chart (Ray.event r z)) ∧
    K.g.Sym 3 (fun x => M.shell x - L.shell x) (r, z) (fun _ => 1) ε

/-- Closeness test including the master leg. -/
structure NearArc : Prop extends ArcRef K L s w where
  nearDeep : NearDeep K L L.mid w M ε
  same : Ev (M.mid = L.mid)
  nearSeam : SeamTest K L w fun x =>
    K.g.Sym 4 (fun y => M.C y - L.C y) x (fun _ => 1) ε
  geomet : MTest K L s w fun x =>
    Ev (∀ᶠ y in 𝓝 x, (M.G y).Symm) ∧
    K.g.Sym 4 (fun y => M.G y - L.G y) x (fun _ => 1) ε ∧
    K.g.Sym 3 (fun y => M.T y - L.T y) x (fun _ => 1) ε

end

/-- One test scale (for low reserves, k finite and R=ℓ=1). c is
the exponent gain in the shell; y-components gain exponent .8.
The parameter cost pc includes any fixed losses and is used unchanged. -/
structure Meter (n : ℕ) where
  k : ℕ∞
  R : ℋ ℝ
  ℓ : ℋ ℝ
  c : ℋ ℝ
  κ : ℋ ℝ
  pc : ℋ (X n)

variable {n : ℕ}

namespace Meter

variable (D : Meter n)

structure Valid : Prop where
  bounds : Ev (1 ≤ D.R ∧ D.R ≤ D.ℓ⁻¹ ∧ 0 < D.c ∧ D.c ≤ 0.3 ∧ 0 < D.κ)
  rate : ordinary.Dom D.κ 1
  order : 1 ≤ D.k

def d [Cur] (s : ℝ) : ℝ := Real.exp (D.κ * s)

/-- Allowed transverse position cost on shell. -/
def ν [Cur] (s : ℝ) : ℝ :=
  min (D.R / D.d s ^ (0.5 : ℝ)) D.ℓ⁻¹

/-- Costs on comoving time and phase (longitudinal position, transverse position; momentum). -/
def cap [Cur] (a : ℝ) : Unit ⊕ (Fin 3 ⊕ Fin 3) → ℝ :=
  Sum.elim (fun _ => D.R) (Sum.elim (X.cons D.R (fun _ : Fin 2 => a)) (fun _ => D.R))

abbrev finalCap [Cur] := D.cap D.ℓ⁻¹

variable {Y F ι : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (K : Scale) (p : ℋ (X n))

/-- High bound with one factor R gained on positive derivatives.
Mask permits each parameter axis at most once. -/
def Bound (f : ℋ (X n → Y → F)) (y : ℋ Y) (c : ℋ (ι → ℝ)) (σ : ℋ ℝ) : Prop :=
  K.g.Sym D.k (uncurry f) (p, y) (Sum.elim D.pc c) σ Mask.simple.left ∧
  K.g.Drift D.k (uncurry f) (p, y) (Sum.elim D.pc c) (σ / D.R) Mask.simple.left

/-- Phase-output bound, sharper on transverse position. -/
def TailBound (f : ℋ (X n → Y → Phase 3)) (y : ℋ Y) (c : ℋ (ι → ℝ)) (s : ℋ ℝ) : Prop :=
  D.Bound K p f y c (D.d s ^ D.c) ∧
  D.Bound K p (fun q x => X.tail (f q x).1) y c (D.d s ^ (0.8 : ℝ))

/-- Bounded on scale R (e.g., master fields). -/
abbrev UnitBound (f : ℋ (X n → Y → F)) (y : ℋ Y) : Prop :=
  D.Bound K p f y (fun _ => D.R) 1

def OneMore (f : ℋ (X n → Y → F)) (y : ℋ Y) : Prop :=
  D.UnitBound K p f y ∧ ∀ i, D.UnitBound K p (fun q => pd i (f q)) y

end Meter

variable (K : Scale) (L : ℋ Launch) (s : ℋ ℝ) (w : ℋ (Phase 3))
  (M : ℋ (X n → Launch)) (p : ℋ (X n)) (D : Meter n)

/-- High test on parameter-dependent shell. We package joint regularity of
chart and fields as well (final clock condition not needed in `High`). -/
structure DeepJets : Prop where
  valid : D.Valid
  lo : Ev (∀ᶠ q in 𝓝 p, (M q).lo = (M p).lo)
  shell : DTest K L s w fun r z =>
    D.TailBound K p (fun q => (M q).shell) (r, z) (D.cap (D.ν r)) r
  reg : DTest K L s w fun r z =>
    let x : ℋ (X 4) := Ray.event r z
    Ev (∀ᶠ a : X n × X 4 in 𝓝 (p, x), (M a.1).Chart a.2) ∧
    UCAt ⊤ (fun a : X n × X 4 => (M a.1).C a.2) (p, x) ∧
    UCAt ⊤ (fun a : X n × X 4 => (M a.1).G a.2) (p, (M p).C x) ∧
    Ev (∀ᶠ a : X n × X 4 in 𝓝 (p, (M p).C x), (M a.1).T a.2 = dtCov)

/-- High test through seam and master leg. -/
structure ArcJets : Prop where
  deep : DeepJets K L L.mid w M p D
  mid : Ev (∀ᶠ q in 𝓝 p, (M q).mid = (M p).mid)
  seam : SeamTest K L w fun x => D.OneMore K p (fun q => (M q).C) x
  field : MTest K L s w fun x =>
    D.OneMore K p (fun q => (M q).G) x ∧
    D.UnitBound K p (fun q => (M q).T) x ∧
    UCAt ⊤ (fun a : X n × X 4 => (M a.1).G a.2) (p, x) ∧
    UCAt ⊤ (fun a : X n × X 4 => (M a.1).T a.2) (p, x) ∧
    Ev (∀ᶠ a : X n × X 4 in 𝓝 (p, x), ((M a.1).G a.2).Symm)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch
