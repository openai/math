module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule

/-!
# Certification vocabulary for the axial climate

Era rig performance under scheduled and temporary programming rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Aurora

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

namespace Engine.Aurora.Show
variable {j : Jar b} (s : Show j)

/-- Appointment induced by an age. May restrict bookings and choose a cellar. -/
structure Timed (e : Age) : Prop where
  age : e.Valid b
  x : s.x = b.dayX e.t
  time : s.time = b.dayT e.t
  program : s.program = { e.program j.a with book := s.program.book }
  book {c job} : s.program.book c job → Age.book j.a c job

/-- Schedules covered by the main apparatus. -/
structure Valid : Prop where
  sound : s.Sound
  timed : ∃ e, s.Timed e

end Engine.Aurora.Show

theorem Age.Valid.timed {e : Age} (he : e.Valid b) (j : Jar b) : (e.showing j).Timed e :=
  ⟨he, rfl, rfl, rfl, id⟩

theorem Age.Valid.showing {e : Age} (he : e.Valid b) (hf : 0 < b.f) (j : Jar b) :
    (e.showing j).Valid where
  timed := ⟨e, he.timed j⟩
  sound := ⟨he.program_sound hf _, he.width_x hf, he.width_time hf,
    by intro t σ h; cases h⟩

namespace Engine

omit [Request] [Design] [Forecast] [Zoom] in
theorem Season.warm_valid : Season.warm.Valid := trivial

variable [Size] [Socket] (o : Office b)

/-- The main grammar certification. -/
structure Office.Hot : Prop where
  sound : o.rig.Sound
  imports {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid →
    s.program.stage = .idle → o.good s τ ≤ o.space s τ
  season_mono {s : Show o.toJar} {τ τ' : Season} :
    s.Valid → τ.Valid → τ'.Valid → τ.Widens τ' → o.space s τ ≤ o.space s τ'
  soft {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid → ∀ {f},
    o.space s τ (fun z => f z.1 z.2.2) ↔
      G.Wx.Test b.ann (o.scopes s τ) f ∧ UniformZ o.wide (Function.uncurry f)
  baseWage {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid → ∀ {y},
    o.space s τ y → ∀ {sc}, sc ∈ o.scopes s τ → ∀ ⦃d⦄, s.ZoomPose sc d →
    Arc (fun t => seat y (d t) 0)
  projection {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid → ∀ {y},
    o.space s τ y → ∃ z, o.good s τ z ∧
      ∀ a k, CartInt k → eh k = 0 → chi k = 0 →
        Clock.mode (fun p => z (a,p)) k = Clock.mode (fun p => y (a,p)) k
  place {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid → ∀ {l t},
    (t = .full → s.program.stage ≠ .late) → o.rig.Place l o.ether (o.space s τ) t
  buzz {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid → ∀ (t) {f},
    (o.space s τ).Matrix f →
    (o.space s τ).Matrix (fun z =>
      (o.rig.dock.buzz t).play (Clock.osc (fun u => f (z.1, u))) z.2)

theorem Office.Hot.room {o : Office b} (h : o.Hot) {s : Show o.toJar} {τ : Season}
    (hs : s.Valid) (hτ : τ.Valid) {l} :
    o.rig.Room l o.ether (o.space s τ) :=
  (h.place hs hτ (t := .wall) (by simp)).toRoom

/-! ## Sector checks

The scan tests themselves are not local-mode tests. But we can
divide up a number of operator compatibility checks among the
sectors.
-/

open scoped Engine.ArrayFast

/-- Sector membership by label. -/
def groupG {m : Menu} (l : Label m) : Prop :=
  l.1 = 0 ∧ l.2 ≠ 0

def groupE {m : Menu} (l : Label m) : Prop :=
  l.1 ≠ 0

def groupAngle {m : Menu} (l : Label m) : Prop :=
  l = 0

/-- Space of films in a sector. -/
def Confined {m : Menu} (reg : Label m → Prop) : Space (Site (Fin (G.dim m))) :=
  fun y => ∀ ⦃d l⦄, CartInt l → seat y d l ≠ 0 → reg l

/-- Pale sky. -/
abbrev Facing := DSL.Palette Unit (Fin 3)

/-- A move on a film. -/
def play {m : Menu} (p : Facing) (f : DSL.Move) (y : Film m) : Film m :=
  fun (a,k,x) => f.op (p.rule () a) (fun x => y (a,k,x)) x

namespace Office

def paint (y : Film b.page) : Film b.page :=
  fun z => Lucid.Scope.paint o.rig.beacon.per (fun s => y (z.1, s)) z.2

/-- The sector checks that are supplied by the agency for the
transition waves. -/
structure Sold (s : Show o.toJar) (τ : Season) (full : Prop)
    (offers : Facing → Prop) : Prop where
  fine {y} : o.space s τ y → Confined groupG y → ∀ a,
    o.plan.Fine (Clock.osc (fun z => y (a, z)))
  paint {y} : o.space s τ y → Confined groupG y → o.space s τ (o.paint y)
  echo {p} {f : DSL.Move} : offers p → f.Legal p.band →
    ∀ {y}, o.space s τ y → Confined groupG y → o.space s τ (play p f y)
  long {p} {f : DSL.Move} : offers p → f.Legal p.band → Low (b.d * c 7) f.scale →
    ∀ {y}, o.space s τ y → Confined groupG y → play p f y = 0
  buzz (t) {y} : (o.space s τ).Matrix y → (Confined groupG).Matrix y →
    (o.space s τ).Matrix
      (fun z => (o.rig.dock.buzz t).play (Clock.osc (fun u => y (z.1, u))) z.2)
  C (t) {y} : (t = .full → full) →
    (o.space s τ).Matrix y → (Confined groupG).Matrix y →
    (o.space s τ).Matrix
      (fun z => (o.rig.dock.ops t).C (Clock.osc (fun u => y (z.1, u))) z.2)
  T (t) {y} : (t = .full → full) →
    (o.space s τ).Matrix y → (Confined groupG).Matrix y →
    (o.space s τ).Matrix
      (fun z => (o.rig.dock.ops t).T (Clock.osc (fun u => y (z.1, u))) z.2)

/-- Simple properties on pure pulses. -/
structure Sleet : Prop where
  virtual {k} : o.plan.Has k → pureMode k → ∀ w ∈ o.plan.windows k,
    w.secular = false ∧ ∀ z, w.taper z = 1
  wall {k} : o.plan.Has k → pureMode k → o.rig.dock.buzz .wall k = 0
  mac {k} : o.plan.Has k → pureMode k → ∀ date, o.rig.dock.buzz (.mac date) k = id
  point {k} : o.plan.Has k → pureMode k → ∀ x (f g : MF), f x = g x →
    o.rig.dock.horn.C k f x = o.rig.dock.horn.C k g x ∧
    o.rig.dock.horn.T k f x = o.rig.dock.horn.T k g x

end Office
end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
