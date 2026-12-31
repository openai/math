module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenLaunch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope

/-!
# Launch estimates common to all aims

Specification. Waves: real, Eulerian. Symbols: complex left symbols,
in print coordinates. Ordinary frequency (stencil parameter `h=1`).
All before restoring spot prices.

Estimates pointwise at hyperpoints; e.g., Cauchy data identification
at the value level. For estimates on the reconstruction symbols see
`Reprise`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Aim

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Packet
open Ep (K RefTime)
open scoped Matrix.Norms.Elementwise

section

/-- Include the time-zero slice. -/
def slice (z : PS.Z3) : PS.Z4 :=
  (X.cons 0 z.1, z.2)

/-- Take twice the real part. -/
def re2 {ι : Type} (v : ι → ℂ) (j : ι) : ℝ :=
  2 * (v j).re

variable [Epoch] [Cur]

/-- Reconstruct displacement data. -/
def displacement (a : Aim) (c : Tint) (v : Low) (i : ℤ) :
    PS.Z3 → Matrix IdS (Fin 2) ℂ :=
  c.scope.plan.prod 1
    (fun z => c.scope.lift (Ep.printGlass c.sender i v.lf) 1 (slice z))
    (a.branch v i)

/-- Reconstruct velocity data. -/
def velocity (a : Aim) (c : Tint) (v : Low) (i : ℤ) :
    PS.Z3 → Matrix IdS (Fin 2) ℂ :=
  c.scope.plan.prod 1
    (fun z => c.scope.vel (Ep.printGlass c.sender i v.lf) 1 (slice z))
    (a.displacement c v i)

end

variable [Epoch]

/-- Regularity and localization, and identification of Cauchy data
on the print patch. -/
structure Data (a : ℋ Aim) (c : Tint) (s : ℋ Song) (v : ℋ Low) (i : ℋ ℤ) : Prop where
  reg (x : ℋ (X 4)) : K.Sym c.x 10000 (a.disp s v i) x
  support (x : ℋ (X 4)) : ¬K.Negl (a.disp s v i x) →
    K.Bd (-Ep.l) (Ep.toPrint c.sender i x)
  val (x : ℋ (X 3)) (hx : K.Bd (-0.8 * Ep.l) x) :
    K.Negl (pullTen (Ep.fromPrint c.sender i) (a.disp s v i) (X.cons 0 x) -
      re2 (s.play (a.displacement c v i) x))
  vel (x : ℋ (X 3)) (hx : K.Bd (-0.8 * Ep.l) x) :
    K.Negl (pd 0 (pullTen (Ep.fromPrint c.sender i) (a.disp s v i)) (X.cons 0 x) -
      re2 (s.play (a.velocity c v i) x))

/-- Calibration of outgoing columns, including small constraint symbol. -/
structure Nominal (a : ℋ Aim) (c : Tint) (v : ℋ Low) (i : ℋ ℤ) : Prop where
  physical {z : ℋ PS.Z3} (hz : Core a c z) :
    K.Negl (a.phys v i z - if a.trip then 0 else 1)
  constraint {z : ℋ PS.Z3} (hz : Zone a c z) :
    K.Bd (-1.94 * Ep.b) (a.con v i z)

/-- Common outputs for one valid Aim. Wave equation relation to
the summed spray comes separately (`Kit`). -/
structure Report (a : ℋ Aim) (c : Tint) : Prop where
  -- Position of the split box; depends only on loom array.
  offset : K.Bd 0 (offset a.loom)
  radius : K.Mag 0 (radius a.loom)
  -- Admissible spots
  album {s : ℋ Song} (hs : Song.Valid s a c) : Album.Valid (a.album s)
  ready {s : ℋ Song} (hs : Song.Valid s a c)
      (t : ℋ Spot) (ht : Ev (t ∈ a.album s)) : Spot.Ready c t
  data {s : ℋ Song} (hs : Song.Valid s a c)
      {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) : Data a c s v i
  -- Outgoing symbol (before restoring price)
  branch {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) {z : ℋ PS.Z3} (hz : Zone a c z)
      (d : ℝ) (hd : d ≤ 1000)
      (cost : (c = .act ∧ LowDrive.Good (-d) v.drive) ∨ (c ≠ .act ∧ d = 0)) :
    K.ASym c.cap (60 + d) (a.branch v i) z
  radial {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) (z : ℋ PS.Z3)
      (hz : ∀ t : ℋ ℝ, K.PlotDom .laur t → Zone a c (z.1, t • z.2)) :
    K.Plot .laur (fun t => a.branch v i (z.1, t • z.2))
  early (h : c ≠ .act) (i : ℋ ℤ) : Nominal a c 0 i
  -- Plot dependence on the common low input
  disp_plot {s : ℋ Song} (hs : Song.Valid s a c)
      {v : ℋ (ℝ → Low)} (hv : ∀ t : ℋ ℝ, K.Bd 0 t → Low.Good (v t))
      (plot : Low.Plots .arc v) (i : ℋ ℤ) (x : ℋ (X 4)) :
    K.Plot .arc (fun t => a.disp s (v t) i x)
  branch_plot {v : ℋ (ℝ → Low)}
      (hv : ∀ t : ℋ ℝ, K.Bd 0 t → Low.Good (v t))
      (plot : Low.Plots .arc v) (i : ℋ ℤ) {z : ℋ PS.Z3} (hz : Zone a c z) :
    K.Plot .arc (fun t => a.branch (v t) i z)
  -- Covariance. For early layouts, drive inputs are irrelevant.
  disp_sync {s : ℋ Song} (hs : Song.Valid s a c)
      {v v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
      {τ : RefTime} (lf : τ.Agrees Ep.lfView v.lf v'.lf)
      (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
      {i : ℋ ℤ} (hi : τ.has (Ep.mark i)) (x : ℋ (X 4)) :
    K.Negl (a.disp s v i x - a.disp s v' (i + τ.epochs) (x + τ.offset))
  branch_sync {v v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
      {τ : RefTime} (lf : τ.Agrees Ep.lfView v.lf v'.lf)
      (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
      {i : ℋ ℤ} (hi : τ.has (Ep.mark i)) {z : ℋ PS.Z3} (hz : Zone a c z) :
    K.Negl (a.branch v i z - a.branch v' (i + τ.epochs) z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Aim
