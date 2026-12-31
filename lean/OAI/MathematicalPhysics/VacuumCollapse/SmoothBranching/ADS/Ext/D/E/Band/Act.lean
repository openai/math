module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Edit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnText

/-!
# Actuation criteria

ADS dann. These are part of the contract of the band lab, for an
already certified issuing office. In particular:

* `Station`: search at a given age; `Lever`: actuator (specific
  retention); `Stroke`: reading after a single edit;
* validation tests singing together: `pre`, `hear`, `late`;
* shadowing commences upon entering late hours (no need to
  keep a persistent shadow during the search or through Step).

We state passive, real and active qualifications separately. This
allows intermediate ages to work with complex fields and commands.
See also `Forge` for estimates on feedback and dues.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place Engine

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} (o : Office b) (z : Slip) (e : Age)

abbrev tariff := 5 * 10^5 * o.oracle.w
abbrev strong := 9.668 * z.year.P 2
abbrev backlog (b : Book) := b.pay (Rung.steps b.page) (Rung.order + 8)
abbrev gift (b : Book) := b.pay (Rung.steps b.page) 40

def Border (b : Book) (r α : ℝ) : Prop :=
  r < dayMax b ∧ α ∈ Set.Icc 540 980

def earlier (b : Book) : Set K4 :=
  {x | Fuzzy (10*b.dial.Odiam) (b.ann.level x)}

/-- Radial balance law, including the homogeneous gauge. -/
structure Balance (d f : Bass) : Prop where
  drift : Pedal.Ripe (o.hearth e) d
  force : Pedal.Ripe (o.hearth e) f
  fixed : pedal o d f = d

/-- Reading after an edit. Here `Z` denotes the result. -/
structure Stroke (t : Ret) (l r : Load) (Y X Z : Page b) : Prop where
  legal : Legal o e Z
  clad : coat o t r Z = coat o t l Y + X.2
  balance : Balance o e (Z.1 - Y.1 - X.1) ((out o r Z).eff - (out o l Y).eff)
  funds : Price (opening b) (Z - Y)
  moves : OnBeat b Y → OnBeat b X → OnBeat b Z
  real : Whole b Y → Whole b X → Whole b Z

structure Lever (t : Ret) : Prop where
  forge : Forge o e t
  stroke (l r) {Y X} : Legal o e Y → Command o e X →
    Stroke o e t l r Y X (edit o t l r Y X)
  arc (l r) {Y X : K → Page b} :
    (∀ u ∈ delta, Legal o e (Y u)) →
    (∀ u ∈ delta, Command o e (X u)) →
    Arc Y → Arc X → Arc (fun u => edit o t l r (Y u) (X u))
  stability (l r) {Y X Y' X' p} :
    Legal o e Y → Command o e X → Legal o e Y' → Command o e X' →
    Price p (Y - Y') → Price p (X - X') →
    Price (p - tariff o) (edit o t l r Y X - edit o t l r Y' X')
  price {Y X p} : Legal o e Y → Command o e X → Price p X →
    Price (p - tariff o) (update o t Y X - Y)
  support {Y X r α} :
    Legal o e Y → Command o e X →
    Border b r α → Within (aperture o.a r α) X →
    Within (aperture o.a r α) (update o t Y X - Y)

/-- Clean except for a held TT part. -/
def Hooded (s : Air → MP (Knobs b)) : Prop :=
  ∃ u, Clean o u ∧ (o.hearth e).Wave u ∧
    ∀ a, o.rig.dock.trim .wall (s a - u a) = 0

structure Station : Prop where
  full : e.stage = .cut → Lever o e .full
  mac : Forge o e (.mac none)
  wall : Lever o e .wall
  zero : Command o e 0
  clean {F} : (e.showing o.toJar).Contract F → Clean o (o.seed F)
  clean_zero : Clean o 0

  balance_sub {d f d' f'} :
    Balance o e d f → Balance o e d' f' → Balance o e (d - d') (f - f')
  balance_add {d f d' f'} :
    Balance o e d f → Balance o e d' f' → Balance o e (d + d') (f + f')
  balance_fix {d f} :
    Balance o e d f → Pinned o d ∧ Tested o f
  balance_gift {d f p} (a a' a'') :
    Balance o e d f → Price p (d a - d a') →
    Raw.PriceOn (Pin.home o.a).zone p (f a - f a' - Raw.L o.oracle.Λ (o.oracle.venue a'') (d a - d a')) →
    Price (p + b.d/2) (d a - d a')

  inverse {Y} : Legal o e Y → restore o (shadow o Y) = Y
  shadow_stroke {Y} : Legal o e Y →
    Stroke o e .wall .second .bare Y 0 (shadow o Y)
  shadow_early {Y} : Legal o e Y → Within (earlier b)ᶜ (shadow o Y - Y)
  shadow_price {Y} : Legal o e Y → Price (gift b) (shadow o Y - Y)
  restore_price {Y} : Legal o e Y → Price (gift b) (restore o Y - Y)
  shadow_coat {Y} : Legal o e Y →
    Price (backlog b) (coat o .wall .bare (shadow o Y) - coat o .wall .full Y)

  pre {Y₀ Y X} : e.stage = .cut → Valid o z Y₀ e Y →
    Checked o (strong z) (out o .full Y).F →
    Command o e X → Within (jamb o.a) X → Clean o X.2 →
    Valid o z Y₀ e (update o .full Y X) ∧
      Checked o (strong z) (out o .full (update o .full Y X)).F
  hear {Y₀ Y X} : Valid o z Y₀ e Y →
    Checked o (strong z) (out o .full Y).F →
    Command o e X → Within (jamb o.a) X → Hooded o e X.2 →
    Heard o (strong z) (out o .full Y).F (out o .full (update o .wall Y X)).F →
    Valid o z Y₀ e (update o .wall Y X)
  late {Y₀ Y X} : e.stage = .late → Valid o z Y₀ e Y →
    Command o e X → Within (aperture o.a 0.5 640) X → Clean o X.2 →
    Valid o z Y₀ e (update o .wall Y X)

structure Gantry (Y₀ : Page b) : Prop where
  moves : OnBeat b Y₀
  real : Whole b Y₀
  checked : Checked o (strong z) (out o .full Y₀).F
  valid {e : Age} : e.Valid b → e.stage = .cut → Valid o z Y₀ e Y₀

  vacuum {e : Age} {Y} : Running b e → Valid o z Y₀ e Y →
    ∀ a z', z'.2 ∈ zone b →
      Price (9.62 * z.year.P 2) ((out o .full Y).F a z')
  bare {e : Age} {Y} : Running b e → e.stage = .late → Valid o z Y₀ e Y →
    ∀ a z', z'.2 ∈ fund o.a →
      Price (backlog b) ((out o .bare (shadow o Y)).F a z')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
