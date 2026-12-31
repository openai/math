module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.HeadRoll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Ret
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory

/-!
# G transition waves: single-color grammar insertion (engine)

For the waves of F.C / ADS dann. For insertion of a single
color we will want a little bit of effective kernel calculus to
hold, especially chirp pairing. This file specifies **which**
pairing. Thus one can address that issue separately (there will
indeed be two very different contexts in which to do so).

Namely:

* We start with a "cold" grammar `T` (before insertion). Here
  profiles may be referred to the ruling via `Pump.haul`, which
  doesn't involve any phase stripping or clock translation.
* The pairing uses a one-point class `Ret`.
* `Pump.Engine`, `Pump.Return` together mean the pairing works and
  we can go `T` → `Ret` and (in a suitable case) back again.
* `Program` inputs can be used for marked transactions.

This is all at the level of *actual functions* in the zoom field,
but is highly robust due to using classes closed under limits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc DSL ChirpPair Head

variable [SmoothBranching.ADS.Request] [Design] [Forecast] {m : Menu}
variable [Zoom] {σ β α : Type} {ι : α → Type} {ρ : Type}

/-- Fixed data of the ruling and its color (one hue). -/
structure Pump (m : Menu) where
  roll : Roll m K
  h : Hue m
  /-- Normalization for prices. -/
  f : ℝ
  /-- Pair shaping bandwidth (not necessarily palette bandwidth). -/
  band : ℝ

/-- Tent plus real ruling coordinate. -/
abbrev Axle (ι : α → Type) (ρ : Type) := Tent ι ρ × K

/-- Slope chart coordinates of an axle. -/
def axleCoord (p : Axle ι ρ) : Coord K := (p.1.2.2.2, p.2)

/-- Cold grammar `T`, with a one-point class for chirp pairing. -/
structure Fuel (σ β : Type) (ι : α → Type) (ρ : Type) where
  box : Set (MI σ)
  T : Grammar σ β ι ρ
  Ret : MI σ → FieldOn β (Axle ι ρ) → Prop
  Program : MI σ → FieldOn β (Axle ι ρ) → Prop

/-- Increasing the supply of inputs. -/
structure Fuel.Feed (r s : Fuel σ β ι ρ) : Prop where
  same : s.box = r.box
  cold {d y} : d ∈ r.box → r.T d y → s.T d y
  ret {d y} : d ∈ r.box → r.Ret d y → s.Ret d y
  program {d y} : d ∈ r.box → r.Program d y → s.Program d y

namespace Pump

variable (p : Pump m)

abbrev gap : ℝ := p.f * p.h.band.gap

abbrev wing : Wing K := p.roll.wing p.h

abbrev warp : Warp K := p.wing.warp

abbrev chart : Chart K := p.wing.chart

def rule : Ruling := ⟨p.chart, p.warp⟩

/-- As a palette of any stated bandwidth. -/
def palette (H : ℝ) : Palette β ρ := ⟨H, fun _ _ => p.rule⟩

/-- Legendre potential in the pairing. -/
def leg (_ : β) (_ : ρ → K) : Coord K → K := p.wing.leg

/-- Chirp frequency. -/
abbrev chirp : K := p.roll.chirp p.h

/-- Chart position in slope coordinates. -/
def pos (a : Coord K) : K4 := p.chart.pos (p.warp.unbend a)

/-- Light marker in slope coordinates. -/
def light (a : Coord K) : K := p.chart.light (p.warp.unbend a)

def site (z : Axle ι ρ) : Site ι ρ :=
  (z.1.1, z.1.2.1, p.pos (axleCoord z))

/-- Pull back a field, with a light cutoff. -/
def haul (n : ℕ) (y : Sheet β ι ρ) : FieldOn β (Axle ι ρ) :=
  fun b z => flare n (p.light (axleCoord z)) * y b (p.site z)

variable (r : Fuel σ β ι ρ)

/-- The pairing problem that will suffice. In particular:
use the palette's directional fences and the wing's chirp geometry,
and enable payments. -/
def req : ChirpPair.Request σ β (Tent ι ρ) :=
  { (p.palette 0).request 0 0 r.box r.T p.leg p.band p.chirp True r.Program with Ret := r.Ret }

variable [LinearOrder α]

/-- Effective pair calculus at this ticket, and pullback of the cold grammar.
We allow dummy width up to 100 times the color's gap. -/
structure Engine : Prop extends DSL.Alg r.box r.Ret where
  dif {d y} {u : Axle ι ρ} : d ∈ r.box → r.Ret d y → u.1 ∈ Palette.dirs →
    r.Ret d (fun b z => difZ (y b) z u)
  guard {s F} : (p.req r).Guard s F → r.Ret 0 F
  edge {d y s χ e F} : d ∈ r.box → r.Ret d y →
    Ann p.band s χ → 0 < e → (p.req r).Guard s F →
    r.Ret d (Request.oneEdge (p.req r).g χ e (F * y))
  pair : ∃ W, p.band ≤ W ∧ W ≤ 100 * p.gap ∧ (p.req r).Works W
  haul {d y} : d ∈ r.box → r.T d y → ∀ n, r.Ret d (p.haul n y)

/-- Local return criterion. Among sufficiently regular profiles
supported in the open shutter and not using the indicated clocks,
we ask that those whose pullbacks are in the one-point class should
already be in our cold grammar. -/
def Return (aperture : Set K4) (post : Set α) (fee : ℝ) : Prop :=
  ∀ ⦃d y⦄, d ∈ r.box →
    (∀ b, Clocks.Free post (y b)) →
    (∀ b, UniformZ fee (y b)) →
    (∀ b z, y b z ≠ 0 → z.2.2 ∈ aperture) →
    r.Ret d (p.haul 3 y) → r.T d y

/-! ## Unmarked calculus

Unmarked input case. We will obtain an engine from an active ticket
and a geometry budget. Use width equal to the hue gap for the
retarded coefficients (so here the width budget must fit very
comfortably within that gap). -/

/-- A fuel using the DSL retarded class for pairing (no programs). -/
def blank (D : Set (MI σ)) (T : Grammar σ β ι ρ) : Fuel σ β ι ρ where
  box := D
  T := T
  Ret d := (p.palette 0).Ret p.gap p.gap (T d)
  Program _ _ := False

/-- Conditions for the blank fuel to work. Use palette bandwidth
`H` for activation. `w,η,cost` are the quality parameters, `W`
the probe bandwidth for installation, and `v` a cold grammar
regularity width on the chart. -/
structure Armed (D : Set (MI σ)) (T : Grammar σ β ι ρ)
    (A : Ground β ρ → Prop) (s : Set α) (H w η cost W v : ℝ) : Prop where
  gap : 0 < p.gap
  chirp : ExactPrice (-(32 * p.gap)) p.chirp
  width : w ≤ v
  budget : v + η + w ≤ p.gap
  ready : (p.palette H).Ready A p.leg w η cost W p.gap p.gap p.band
  active : (p.palette H).Active A D s T
  reach {d y} : d ∈ D → T d y → ∀ b z, Visible (p.chart.pad z.2.2) →
    Hol (y b) (disc v z)

omit [LinearOrder α] in
theorem blank_mono {D : Set (MI σ)} {T T' : Grammar σ β ι ρ}
    (mono : ∀ ⦃d y⦄, d ∈ D → T d y → T' d y) :
    (p.blank D T).Feed (p.blank D T') where
  same := rfl
  cold hd := mono hd
  ret := by
    rintro d y hd ⟨hg,hu,ha⟩
    exact ⟨hg,hu, fun t => (ha t).mono fun _ => mono hd⟩
  program _ := id

end Pump

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary
