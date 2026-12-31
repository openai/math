module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAPI

/-!
# Identifying cells of the layout

Reflecting proof (cf. `ADS`, `isynth`).
Links between palette and prime/primary data, scalar locking,
and our reference layout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open WGeo Mem

variable [Request] [Design] [Book] [Block] [Loom]

def Loft.dye [Palette] [Script] [Lock.Foundry] (i : Site) : Dye :=
  Palette.go (Script.port i) (Script.t i) (Lock.Foundry.mass i) i.spin

variable [Vapor] [Loft]

def Loft.stem (i : Site) : Stem :=
  ⟨Loft.o.bulb i, Loft.tray i⟩

variable [Through] [Prime] [Palette] [Script] [Lock.Foundry]

/-- Identify the reference layout `Loft.o` and other layout data
in terms of cells and script. -/
class LoftLinks : Prop where
  primary : Loft.stem 0 = Prime.stem
  ordinary {i : Site} : i ≠ 0 → Loft.stem i = (Loft.dye i).stem
  σ : Loft.o.σ = Lock.Foundry.mass

  joint : Stem.Joint Loft.stem Set.univ
  back_joint {P R : Type} [Reps P R] {U : Set P} {i : P → Site} {a : P → Aux} {r : ℝ} :
    LiftsOn i U → Aux.Joint a U →
    (∀ y ∈ U, i y ≠ 0) →
    (∀ y ∈ U, Price r (a y)) →
    (∀ y ∈ U, (a y).Fits (Loft.tray (i y)) false auxTop) →
    ∀ lock, Aux.Joint (fun y => (Loft.stem (i y)).back false lock (a y)) U
  perfect {r} : r ∈ acres →
    ∀ i : Site, (Loft.stem i).Perfect (decide (i = 0)) r

  script {i : Site} : i ≠ 0 → (Script.port i).Admits ∧ Script.t i ∈ road ∧ Lock.Foundry.mass i ∈ pond
  run {i : Site} : i ≠ 0 → (Loft.dye i).Run Prime.stem.W (Script.port i) (Lock.Foundry.mass i) i.spin

  wind_zero : Loft.wind 0 = Pose.wind
  tilt_zero : Loft.tilt 0 = 0
  beta_zero : Loft.beta 0 = primaryβ
  wind {i : Site} : i ≠ 0 → Loft.wind i = (Loft.dye i).wind
  tilt {i : Site} : i ≠ 0 → Loft.tilt i = (Loft.dye i).s
  beta {i : Site} : i ≠ 0 → Loft.beta i = (Loft.dye i).beta

  room : Loft.room = Script.room
  slice : Loft.slice = Prime.slice

  timeCol (i : Site) : Loft.timeCol i = (Loft.stem i).geoCol 1 0
  tiltCol (i : Site) : Loft.tiltCol i = (Loft.stem i).geoCol 1 2
  phCol (i : Site) : Loft.phCol i = (Loft.stem i).phCol

  D : Loft.o.D = Lock.Foundry.D
  W : Loft.o.W = Prime.stem.W
  lam : Loft.o.lam = 0
  f : Loft.o.f = 0
  t : Loft.o.t = 0
  k : Loft.o.k = 0
  ph : Loft.o.ph = 0

namespace LoftLinks

variable [LoftLinks]

theorem bulb_zero : Loft.o.bulb 0 = Prime.stem.toBud :=
  congrArg Stem.toBud primary

theorem tray_zero : Loft.tray 0 = Prime.stem.can :=
  congrArg Stem.can primary

theorem X_zero : Loft.o.X 0 = Prime.stem.X :=
  congrArg Bud.X bulb_zero

theorem nu_zero : Loft.o.nu 0 = Prime.stem.nu :=
  congrArg Bud.nu bulb_zero

theorem bulb {i : Site} (hi : i ≠ 0) : Loft.o.bulb i = (Loft.dye i).stem.toBud :=
  congrArg Stem.toBud (ordinary hi)

theorem tray {i : Site} (hi : i ≠ 0) : Loft.tray i = (Loft.dye i).stem.can :=
  congrArg Stem.can (ordinary hi)

theorem X {i : Site} (hi : i ≠ 0) : Loft.o.X i = (Loft.dye i).stem.X :=
  congrArg Bud.X (bulb hi)

theorem ρ {i : Site} (hi : i ≠ 0) : Loft.o.ρ i = (Loft.dye i).stem.ρ :=
  congrArg Bud.ρ (bulb hi)

theorem slice_iff (x : Sh) :
    Sh.Slice x ↔ Prime.slice (x.X 0) (x.nu 0) := by
  rw [Sh.Slice, slice]

theorem calm : Loft.o.calm = Loft.o := by
  rw [Sh.calm, ← f]

end LoftLinks

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
