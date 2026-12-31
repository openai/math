module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Mode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryStress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords

/-!
# Collar settings for wall records

ADn2. Here are the settings for conducting our controlled sweeps.
For either mode, a `Lens` is a reference box together with its marking and a region of
higher regularity (clear). The marking uses an explicit station map from
cylinder to coordinates. See `Focus` for properties, including goodness
as a wall in this marking.

Later one can specify a smaller open region (vent) to prepare for sweeps.
A `Pane` is a perturbed metric and defining function, the output
of a single such sweep: still a good wall in the same marking, this time
in a domain of dependence within that region. `targets` are stations
available throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

structure Lens where
  mode : Mode
  B : Box
  mark : V 4 → cyl
  station : cyl → V 4
  clear : Set (V 4)

structure Pane where
  g : Met
  z : V 4 → ℝ

namespace Lens

variable (L : Lens)

def original : Pane :=
  ⟨L.B.g₀, depth⟩

def wall (Y : Pane) : Wall (flat 4) where
  h := Lor.ofSlice Y.g
  Ω := Y.z
  mark := L.mark

abbrev mother : Wall (flat 4) :=
  L.wall L.original

structure Focus : Prop where
  safe : L.B.Safe
  station_cd : Cd cyl (flat 4) ∞ L.station
  depth_zero : ∀ q, depth (L.station q) = 0
  mark_station : ∀ q, L.mark (L.station q) = q
  station_mark : ∀ p, depth p = 0 → L.station (L.mark p) = p
  mark_cd : CdOn (flat 4) cyl ∞ L.mark (band L.B.R)

  good : L.mother.Good L.mode.order (band L.B.R ∩ half)
  cd : ∀ p ∈ band L.B.R, ContDiffAt ℝ L.mode.order L.B.g₀ p
  face_jets {f : V 4 → V 4} {x : V 4} :
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ f y ∈ band L.B.R ∧ depth (f y) = 0) →
      ∀ l : List (Fin 4), l.length ≤ 2 →
        ContDiffAt ℝ ∞ (pds l L.B.g₀ ∘ f) x

  isOpen : IsOpen L.clear
  subset : L.clear ⊆ band L.B.R
  pre : ∀ p ∈ L.B.K, L.B.gap p < 0 → p ∈ L.clear
  clear_cd : ∀ p ∈ L.clear, ContDiffAt ℝ ∞ L.B.g₀ p

structure Vent (E : Set (V 4)) : Prop where
  isOpen : IsOpen E
  subset : L.mode.smooth → E ⊆ L.clear
  mem : ∀ p ∈ L.B.K, L.B.gap p ≤ 0 → (L.mode.smooth → p ∈ L.clear) → p ∈ E

variable (E : Set (V 4))

/-- Interior of the triangle, wall included. -/
def inside : Set (V 4) :=
  {p ∈ half | 0 < p 0 ∧ L.B.beta p < L.B.T}

/-- Usable portion of a sweep: points with regular pasts. -/
def usable (g : Met) : Set (V 4) :=
  {p ∈ L.inside | L.B.Past g p ⊆ E}

/-- A common subregion. -/
def common : Set (V 4) :=
  {q ∈ L.inside | ∀ p, (p, q) ∈ L.B.links → p ∈ E}

/-- Targets on the cylinder. -/
def targets : Set cyl :=
  L.station ⁻¹' L.common E

/-- Stress as a report from a pane; used on the targets. -/
def report (Y : Pane) : cyl → Mat 3 3 :=
  (L.wall Y).stressIn L.station

/-- Attachment seam. -/
def seam : ℝ := L.B.T / 6

structure Perfect (Y : Pane) : Prop where
  agrees : L.B.Agrees 4 Y.g
  pre : ∀ p ∈ L.B.K, L.B.gap p < 0 → Y.z p = depth p
  good : (L.wall Y).Good L.mode.wall (L.usable E Y.g)
  face : ∀ p ∈ L.usable E Y.g, Y.z p = 0 ↔ depth p = 0
  seam : ∀ p, depth p = 0 → p 0 = L.seam →
    Y.g =ᶠ[𝓝 p] L.B.g₀ ∧ Y.z =ᶠ[𝓝 p] depth

end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
