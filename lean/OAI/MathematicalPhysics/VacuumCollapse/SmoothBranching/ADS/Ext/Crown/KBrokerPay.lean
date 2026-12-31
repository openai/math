module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KBrokerMute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Factory

/-!
# Settlement for staged solves

`Pay` gives degree holes at the effective cut, or in some contexts
already after the mask axis of a pen. See `K.Broker.Core`
for `Settled`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Pen Score ZoomCalc

variable [Request] [Design] [Forecast] [Press] [Chief]

section

variable [Zoom] {p : Plan} {σ β ρ : Type}

/-- Independence of the discrete scenario variable. -/
def FlatCase {A : Type} (f : Cases β ρ → A) : Prop :=
  ∀ n m v, f (n, v) = f (m, v)

/-- Freshness up through `d`: bed and tone seed terms don't use
the pen's stamps. -/
structure Plays.Loose (k : Plays p σ β ρ) (a : Agency p σ β ρ) (b : Cases β ρ)
    (i : p.Leaf) (d : MI σ) : Prop where
  bed {e} : e ≤ d → k.bed b e ≠ 0 → e ∘ a.stamps.pen i = 0
  tone (h j) {e} : e ≤ d → k.tone h j b e ≠ 0 → e ∘ a.stamps.pen i = 0

namespace User

variable [Finite σ] {a : Agency p σ β ρ} (u : User a)

/-- Degree-hole conclusion at a cut, for all pens. -/
structure Settles (k : Plays p σ β ρ) (s : Set p.tune.Note) : Prop where
  h {b i d} : d ∈ a.D → k.Loose a b i d → (u.score b).h (u.ink 0 k b) s d ≠ 0 →
    Settled (d ∘ a.stamps.pen i)
  e {b i d} : d ∈ a.D → k.Loose a b i d → (u.score b).e (u.ink 0 k b) s d ≠ 0 →
    Settled (d ∘ a.stamps.pen i)
  ham {b i d} : d ∈ a.D → k.Loose a b i d →
    ¬ EqOn ((u.score b).ham (u.ink 0 k b) s d) 0 (Avg.over (a.Ω b)) →
    Settled (d ∘ a.stamps.pen i)

/-- Common inputs allowing us to vary the veil with the scenario. -/
structure Stereo (k : Plays p σ β ρ) : Prop where
  licensed : a.Licensed
  booking : u.Booking
  playsUse : u.Use k
  ports : FlatCase a.Ω
  stage (i : p.Leaf) : FlatCase (fun b => a.terrain.stage b i)
  single (h) : FlatCase (u.guest h).single
  guest (h) : FlatCase (u.guest h).line.pilot
  tone (h j) : FlatCase ((u.tone h).part j).pilot
  plays : FlatCase k
  ether {f} : a.ether f → ∀ n m, f n = f m

/-- The counted root grammar leaves no dependence on scenario. -/
def Quiet : Prop :=
  ∀ ⦃d f⦄, d ∈ a.D → a.read u.root d f → ∀ n m, f n = f m

/-- A post-grammar with no dependence on scenario is guaranteed
after `i`, regardless of choice of veil. -/
structure After (i : p.Leaf) : Prop where
  mast : FlatCase (a.terrain.soil i).mast
  quiet {plus veil G} : u.Installed plus veil G →
    ∀ ⦃d f⦄, d ∈ a.D → a.board.cuts G (Iic i.seat.packet) d f → ∀ n m, f n = f m

end User

end

class Pay : Prop where
  final [Zoom] {p : Plan} {σ ρ : Type} [Finite σ] [Finite ρ]
    {a : Agency p σ ℕ ρ} {u : User a} {k} :
    u.Stereo k → u.Quiet → u.Settles k univ
  mask [Zoom] {p : Plan} {σ ρ : Type} [Finite σ] [Finite ρ]
    {a : Agency p σ ℕ ρ} {u : User a} {k} {i : p.Leaf} {s} :
    u.Stereo k → u.After i → IsLowerSet s → i.seat.mask ∈ s → u.Settles k s

namespace User.Stereo
export Pay (final mask)
end User.Stereo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
