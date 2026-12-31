module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw

/-!
# Thermal layer API

See Tile.Core. This file gives the contract `Tile.Theory`.
We prepare data (`Input`) including the whole ticketed grammar
at the cut just *after* the tile clock, a width on the area of tile
activity, geometry (with a suitable algebra of coefficients),
a bandwidth schedule and a condition against any earlier edges.

The theorem gives `Output`:

* **Frame** with the Fourier mode criterion.
* **Tilt** interface:
  - with a margin in bandwidth, any thermal input can be viewed on
    the patch in the retarded grammar;
  - conversely, given good footprint on one wing, membership in
    the retarded grammar on the patch suffices for membership in
    the thermal grammar, again costing a bandwidth margin.

  This asymmetry goes well with *strict* ticket product tests such
  as the one in a DSL pivot.
* **Thermal grammar** linked to the given one, a new theory with
  the earlier edges still active.

Parameters here are just widths; the calibration need not be
optimal for some specific purpose. In particular, `entry` is a
width available on input profiles *locally* (where the tile carrier
is used or one of the wings active); globally we just need some
common width (for differentiation of hulls). Spill results give
locality/regularity on output.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc

namespace Scene

variable [Zoom] {t : Tune} {σ β ρ : Type} {N : ℕ}

variable (S : Scene β ρ) (p : t.Seat .pen)

local notation "Sheet'" => Sheet β t.key ρ
local notation "Ticket'" => Ticket t.Color N

/-- Local width condition. -/
def Opened (entry : ℝ) (f : Sheet') : Prop :=
  ∀ b θ v x,
    ((S.mast b v).Afloat x ∨
      ∃ e, Stave.Bright (((S.stave b v).wing e).chart.pad x)) →
      Hol (f b) (disc entry (θ, v, x))

/-- Geometric input. -/
structure Ready (entry : ℝ) (A : Ground β ρ → Prop)
    (g : β → (ρ → K) → K4 → Wing.M4) : Prop where
  basis : BasisSet A
  price : S.gear.b ≤ entry
  gap : 10 ^ 6 * entry < S.gear.pitch
  valid : S.gear.Valid
  stave (b) : Stave.Quality S.gear (g b) (S.stave b)
  mast (b) : Mast.Quality S.gear (S.stave b) (S.mast b)
  stocked : Stave.Stocked A S.gear g S.stave S.mast
  installed (e) : ∃ H W, (S.palette e H).Installed W A

/-- Criterion on an edge required to act through the thermal layer. -/
def Earlier (entry : ℝ) (A : Ground β ρ → Prop)
    (g : β → (ρ → K) → K4 → Wing.M4) (op : Sheet' → Sheet') : Prop :=
  ∃ P : Palette β ρ, op ∈ P.edges ∧ P.band ≤ entry ∧
    (∃ b η c, b ≤ entry ∧ η ≤ entry ∧ c ≤ entry ∧ P.Quality b η c) ∧
    (∃ W, P.band ≤ W ∧ P.Installed W A) ∧
    (∃ H, P.band ≤ H ∧
      Stave.Against A S.gear g S.stave S.mast H P.chart P.velocity)

/-- All hypotheses of thermal insertion.
`E`: just the earlier edges. -/
structure Input (entry : ℝ)
    (D : Set (MI σ))
    (E : t.Color → Set (Sheet' → Sheet'))
    (G : Ticket' → Grammar σ β t.key ρ)
    (L : Ticket' → ℝ)
    (A : Ground β ρ → Prop)
    (g : β → (ρ → K) → K4 → Wing.M4) : Prop where
  ready : S.Ready entry A g
  earlier {c op} : op ∈ E c → S.Earlier entry A g op

  theory : DSL.Theory D p.packet.post E G
  base {c} : A c → (G 0).base c
  opened {q d f} : d ∈ D → G q d f → S.Opened entry f
  uniform : ∃ w, ∀ ⦃q d f⦄, d ∈ D → G q d f → ∀ b, UniformZ w (f b)

  mono : Monotone L
  lower (q) : 0 ≤ L q
  upper (q) : L q ≤ S.gear.cap

/-- Tilt interface at a single grammar component. -/
structure Tilt (entry L : ℝ) (V : Sheet' → Prop) : Prop where
  descend {u r} : L + S.gear.offset ≤ u → entry + 8*S.gear.b ≤ r →
    ∀ {Y}, S.thermal p L V Y →
      ∀ e H n, (S.palette e H).Ret r u V (S.tilt p e n Y)
  ascend {u r} : S.gear.offset ≤ u → u + S.gear.offset ≤ L →
    r ≤ S.gear.pitch / 2 →
      ∀ {e H Y}, Hull.Good Y → S.Wrap p Y → S.Foot e Y →
        (S.palette e H).Ret r u V (S.tilt p e 1 Y) → S.thermal p L V Y

structure Output (entry : ℝ)
    (D : Set (MI σ))
    (E : t.Color → Set (Sheet' → Sheet'))
    (G : Ticket' → Grammar σ β t.key ρ)
    (L : Ticket' → ℝ) : Prop where
  normal (e n) : Hull.IsNormal (S.tilt p e n)
  frame (q) {d} : d ∈ D → S.Frame p entry (L q) (G q d)
  tilt (q) {d} : d ∈ D → S.Tilt p entry (L q) (G q d)
  theory : DSL.Theory D (Set.Iio p.tile) E (fun q => S.heat p (L q) (G q))
  link (q) : Link D (Set.Iio p.tile) p.packet.post (S.heat p (L q) (G q)) (G q)

end Scene

class Theory : Prop where
  fire : ∀ [Zoom] {t : Tune} {σ β ρ : Type} [Finite ρ] {N : ℕ}
    {S : Scene β ρ} {p : t.Seat .pen}
    {entry} {D : Set (MI σ)} {E G} {L : Ticket t.Color N → ℝ} {A g},
    S.Input p entry D E G L A g →
    S.Output p entry D E G L

namespace Scene.Input
export Tile.Theory (fire)
end Scene.Input

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile
