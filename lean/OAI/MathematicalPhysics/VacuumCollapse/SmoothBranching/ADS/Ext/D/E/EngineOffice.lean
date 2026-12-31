module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandCadence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareTreaty

/-!
# Setup for axial acquisition

ADS dann; F D (axial era).

This file fixes the convention for the whole joint G/E computation.
The sky is an extra variable gluing together rotated problems, not an
additional phase in the vacuum and optical inversions. We give a
single physical stencil together with varying waveform eligibility;
to change schedule we do not even re-expand in new phases.

A common stencil for the G-only mode sector can still take account
of Angle frequencies. We use `Brush` eligibility only during idle,
when predicting what will be available in a thinner region is less
important than future broad-width and normalization requirements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open Place
open Engine Engine.Aurora

variable [Request] [Design] [Forecast] [Zoom]

/-- Full scan schedule at an age, using all booking freedoms. -/
def Age.showing (e : Age) {b : Book} (j : Jar b) : Show j where
  program := e.program j.a
  x := b.dayX e.t
  time := b.dayT e.t
  cellar := none

namespace Engine

/-- Which broad-width conditions are in force. -/
inductive Season
  | warm
  | active (r : ℝ)

def Season.Valid : Season → Prop
  | .warm => True
  | .active r => r ∈ Set.Icc 1 1.2

def Season.Widens : Season → Season → Prop
  | .warm, _ => True
  | .active r, .active r' => r ≤ r'
  | _, _ => False

end Engine

variable [Size]

namespace Engine

/-- Joint-era setup. This is data; later we certify its scans and solver. -/
structure Office (b : Book) extends Jar b where
  rig : Rig (Fin (G.dim b.page))
  vignette : Vignette toJar
  seed : Kick a → Air → MP (Fin (G.dim b.page))
  climate : Season → Set G.Wx.Scope
  good : Show toJar → Season → Space (Site (Fin (G.dim b.page)))
  ether : Ether
  baton : Air → MP (Fin (G.dim b.page))
  ehDock : Dock (Fin (G.dim b.page))
  pureDock : Dock (Fin (G.dim b.page))

namespace Office
variable {b : Book} (o : Office b) (s : Show o.toJar) (τ : Season)

def scopes : Set G.Wx.Scope :=
  if s.program.stage = .idle then o.climate τ else {s.day}

def brush : Brush b.page := ⟨o.yaw, s.dyeE, o.good s τ⟩

abbrev plan := o.rig.dock.plan
abbrev oracle := o.rig.oracle

variable [Socket]

def space : Space (Site (Fin (G.dim b.page))) :=
  fun f => s.canvas.Holds f ∧ (s.program.stage = .idle → (o.brush s τ).Holds f)

/-- Computing environment (to use with the rig's fixed furnace). -/
def house : Hearth (Fin (G.dim b.page)) :=
  o.rig.hearth o.ether (o.space s τ)

/-- Typical choice. -/
def hearth (e : Age) : Hearth (Fin (G.dim b.page)) :=
  o.house (e.showing o.toJar) .warm

end Office

def pureMode [Socket] {m : Menu} (k : Spool m) : Prop :=
  eh k = 0 ∧ gh k = 0 ∧ k ≠ 0

def Office.Free [Socket] {b : Book} (o : Office b)
    (f : Air → MP (Fin (G.dim b.page))) : Prop :=
  ∀ a, ∀ ⦃k⦄, o.plan.Has k → pureMode k →
    ∀ ⦃w⦄, w ∈ o.plan.windows k → ∀ ⦃z⦄, z ∈ w.S → w.tested (Clock.mode (f a) k) z = 0

/-! ## Covariance between skies -/

/-- The transformations used by the current grids of exact resonances. -/
inductive Dance (b : Book) (a a' : Air) (φ : Rotate.Iso) : Prop
| beat : Beat .entered b.yr.time b.mz (a - a') → φ = .ident → Dance b a a' φ
| rest : (a - a') 2 = 0 → φ = Sky.turn (a - a') → Dance b a a' φ

end Engine

namespace Place.Book

def Moving (b : Book) (f : Air → MP (Fin (G.dim b.page))) : Prop :=
  ∀ ⦃a a' φ⦄, Dance b a a' φ →
    Rotate.ProfileMatch ⟨φ, false⟩ Set.univ Eq (f a) (f a')

def Flowing (b : Book) (f : Air → MF) : Prop :=
  ∀ ⦃a a' φ⦄, Dance b a a' φ → Rotate.FieldMatch ⟨φ, false⟩ Set.univ (f a) (f a')

/-! ## Boxlets

For localization tests on active slots.
-/

variable (b : Book)

abbrev halo : ℝ := b.f / b.page.v 242.15

def closeBy (p q : KV 4) : Prop :=
  Price (2 * b.d + b.halo) (q 2 - p 2) ∧ Price (b.d + b.halo) (q 3 - p 3)

def Boxlet (X Y : KV 4) : Prop :=
  ∃ p q, b.Shutter p ∧ b.ann.pocketChart p = X ∧ b.ann.pocketChart q = Y ∧ b.closeBy p q

/-- A partition for Slot tests. -/
structure Folder where
  μ : MeasureZ (KV 3)
  finite : μ.Finite
  β : KV 3 → KV 4 → KC
  lift : Lifts (Function.uncurry β)
  total {X} : b.Lit X → (∫ᶻ t, β t X ∂μ) = 1
  diameter {X Y t} : b.Lit X → β t X ≠ 0 → β t Y ≠ 0 → b.Boxlet X Y
  test {X t} : b.Lit X → β t X ≠ 0 → G.Wx.Test b.ann (G.Wx.warm b.yr) (fun _ => β t)

end Place.Book
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
