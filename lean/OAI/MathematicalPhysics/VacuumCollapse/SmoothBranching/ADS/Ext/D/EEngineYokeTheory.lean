module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineClimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Mic.IrisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Pier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftDock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Sound

/-!
# Yoking alignment
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Alignment between slot room and G wave wharf

For the same calendar booklet, on the no-hard-E sector. Here
we list the matches of raw parameters required.
-/

section

namespace E.Engine
open ZoomCalc G G.Head Geo Place

variable [Request] [Design] [Forecast] [Size] [Socket] [Camera] [Flute] [Bank] [Zoom]

/-- Same as `Book.openSet i.y i.h`, spelled out with the slip visible. -/
abbrev Yoke.agenda (i : G.Issue) : Book :=
  ⟨i.y, i.ann, Book.fare i.y, i.h.mz, i.h.lam⟩

namespace Office

structure Alignment (i : G.Issue) (o : Office (Yoke.agenda i))
    (s : Aurora.Show o.toJar) (τ : Season) (g : G.Wharf i) : Prop where
  valid : g.Valid
  sound : s.Sound
  field : o.a.FieldOK
  canvas : s.canvas.Valid
  stable : (o.space s τ).Stable
  zero (d) : s.dyeE d 0 = 1
  good : o.good s τ = g.Good
  roll : o.g = i.roll
  width : o.wide = g.w
  idle : g.idle ↔ s.program.stage = .idle
  time : g.T = s.time
  x : g.B = s.x
  mask : g.mask = 400 + 100 * s.program.raw
  limit : g.limit = Aurora.knob o.g.limit s.program.raw
  fixed : g.fixed = s.cellar.map fun (t,σ) => o.g.pool t.pool + σ / o.g.mesh t.hue
  stamp (h) : o.toll h dims.stamp = i.y.f * h.band.pulse
  toll (h) {t} : t ≠ dims.stamp → o.toll h t = i.y.f * h.band.gap * 256.99
  soft (X h) : o.soft X h ↔ X ∈ g.skin.shutter ∧ X ∈ g.skin.footprint h
  hard (X h) : o.hard s.program.stage X h ↔ g.yard.Shiny h X
  lit {X} : (Yoke.agenda i).Lit X →
    disc (2.15 * (Yoke.agenda i).d) X ⊆ {Y | (Yoke.agenda i).Lit Y}
  apron {X} : (Yoke.agenda i).Lit X → X ∈ g.skin.apron
  xi {X} : (Yoke.agenda i).Lit X → ∀ η, g.skin.xi η X = KC.wave (η * o.yaw 0 X)

end Office
end E.Engine
end

/-!
## Keeping track of full vs retained output
-/

section
namespace E.Engine.Yoke
open ZoomCalc Axis

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

/-- Which of the response operators are we applying? -/
structure Switch where
  ret : Ret
  solve : Option Use

namespace Switch
variable [Zoom] {i : Type} [Finite i]

def act (s : Switch) (d : Dock i) : MP i → MP i :=
  match s.solve with
  | none => (d.buzz s.ret).play
  | some .C => (d.ops s.ret).C
  | some .T => (d.ops s.ret).T

def kernel (s : Switch) (d : Dock i) : Kernel i :=
  let b := d.buzz s.ret
  let trim (k : Kernel i) : Kernel i := fun j y => k j y - b j (k j y)
  match s.solve with
  | none => b
  | some .C => trim d.horn.C
  | some .T => trim d.horn.T

variable (s : Switch) {d : Dock i} (h : d.Safe) {y : MP i}
include h

theorem zero {k} (hk : CartInt k) : s.kernel d k 0 = 0 := by
  have hb := ((h.buzz s.ret).linear _ hk).map_zero
  rcases s with ⟨r,_|(_|_)⟩ <;> dsimp only [kernel] at hb ⊢
  · exact hb
  · rw [(h.C.linear _ hk).map_zero, hb, sub_self]
  · rw [(h.T.linear _ hk).map_zero, hb, sub_self]

section
variable [GraftTheory] [Axis.Theory]

theorem basic (hy : d.plan.Basic y) : d.plan.Basic (s.act d y) := by
  rcases s with ⟨r,_|(_|_)⟩
  · exact h.basic_buzz _ hy
  · exact (h.C_response _ hy).1
  · exact (h.T_response _ hy).1

theorem mode (hy : d.plan.Basic y) {k} (hk : CartInt k) :
    Clock.mode (s.act d y) k = s.kernel d k (Clock.mode y k) := by
  rcases s with ⟨r,_|(_|_)⟩
  · exact h.mode_buzz r hy hk
  · simp only [act, kernel, Dock.ops, Dock.trim, Clock.mode_sub, Pi.sub_apply,
      h.mode_buzz _ (h.calibrated.C_response hy).1 hk, h.calibrated.mode_C hy hk]
  · simp only [act, kernel, Dock.ops, Dock.trim, Clock.mode_sub, Pi.sub_apply,
      h.mode_buzz _ (h.calibrated.T_response hy).1 hk, h.calibrated.mode_T hy hk]

omit [GraftTheory] in
theorem enlarge {e} (inc : Dock.Sector d e) (hy : d.plan.Basic y) :
    s.act e y = s.act d y := by
  rcases s with ⟨r,_|(_|_)⟩
  · exact inc.buzz r hy
  · exact inc.ops_C h r hy
  · exact inc.ops_T h r hy

end

/-- Action on bounded-spectrum films with parameters is still
liftable. -/
theorem band [ClockTheory] {U} (hu : Clock.Bounded U)
    {A R : Type} [Reps A R] {f : Clock i × A × K4 → KM} (hf : Clock.Band U f) :
    Clock.Band U (fun (θ,a,x) => s.act d (fun z => f (z.1,a,z.2)) (θ,x)) := by
  rcases s with ⟨r,_|(_|_)⟩
  · exact (h.buzz r).band hf hu
  · have g := h.C.band hf hu
    exact g.sub ((h.buzz r).band g hu)
  · have g := h.T.band hf hu
    exact g.sub ((h.buzz r).band g hu)

end Switch

end E.Engine.Yoke
end

/-!
## The retained solve on G waves is pointwise
-/

section
open E E.Engine E.Engine.Yoke
open ZoomCalc Axis G.Lyre

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Zoom] {m : Menu}

variable {s : Skin m}

private theorem spot_local (h : s.Issued) {k} (hk : s.plan.Has k)
    {x} (hx : x ∈ s.plan.face k) {y z : MF}
    (hy : Lifts y) (hz : Lifts z) (eq : y x = z x) (u : Use) :
    let trim f := f - s.kit.buzz k f
    trim (s.kit.run k u y) x = trim (s.kit.run k u z) x := by
  obtain ⟨w,hw,p,hp,rfl⟩ := h.calibrated.cover k hk x hx
  change w = _ at hw
  subst w
  let a := s.boost (score k) p
  rw [show (s.window k).chart p = s.kit.atCoord k a from rfl] at eq ⊢
  change a ∈ s.patches (score k) (whistle k) at hp
  have e : s.kit.spot k u y a = s.kit.spot k u z a := by
    unfold Kit.spot
    rw [eq]
  dsimp only
  cases he : Kit.pure (score k) (whistle k)
  · rw [s.kit.buzz_zero k he, s.kit.buzz_zero k he, sub_zero, sub_zero,
      h.run_local hk he hp u hy, h.run_local hk he hp u hz, e]
  · rw [h.pure_trim hk he hp u hy, h.pure_trim hk he hp u hz, e]

namespace E.Engine.Yoke.Switch

theorem point [GraftTheory] [Axis.Theory] [ClockTheory]
    (w : Switch) (h : s.Issued) (safe : s.dock.Safe)
    (ret : w.ret = .full → w.solve = none)
    {y z} (hy : s.dock.plan.Basic y) (hz : s.dock.plan.Basic z)
    {k} (hk : CartInt k) {x} (eq : Clock.mode y k x = Clock.mode z k x) :
    Clock.mode (w.act s.dock y) k x = Clock.mode (w.act s.dock z) k x := by
  by_cases rh : k ∈ s.dock.plan.range
  swap
  · rw [(w.basic safe hy).spectrum k hk rh, (w.basic safe hz).spectrum k hk rh]
  have kh : s.dock.plan.Has k := ⟨hk,rh⟩
  by_cases hx : x ∈ s.dock.plan.face k
  swap
  · rw [((w.basic safe hy).face k kh).eq_zero hx, ((w.basic safe hz).face k kh).eq_zero hx]
  rw [w.mode safe hy hk, w.mode safe hz hk]
  have spot := spot_local h kh hx (Clock.lifts_mode hy.lifts k) (Clock.lifts_mode hz.lifts k) eq
  rcases w with ⟨r,_|u⟩
  · exact safe.local_eq r k kh x _ _ eq
  have ne : r ≠ .full := fun he => by cases ret he
  have eb : s.dock.buzz r = s.kit.buzz := ite_eq_right ne
  cases u
  · simp only [kernel, eb]
    exact spot .C
  · simp only [kernel, eb]
    exact spot .T

end E.Engine.Yoke.Switch

namespace G.Lyre.Skin.Issued
variable [GraftTheory] [Axis.Theory] [ClockTheory]

theorem ops_C_local (h : s.Issued) (safe : s.dock.Safe) {r : Ret} (ne : r ≠ .full)
    {y z} (hy : s.plan.Basic y) (hz : s.plan.Basic z)
    {k} (hk : CartInt k) {x} (eq : Clock.mode y k x = Clock.mode z k x) :
    Clock.mode ((s.dock.ops r).C y) k x = Clock.mode ((s.dock.ops r).C z) k x :=
  Switch.point ⟨r,some .C⟩ h safe (fun he => (ne he).elim) hy hz hk eq

theorem ops_T_local (h : s.Issued) (safe : s.dock.Safe) {r : Ret} (ne : r ≠ .full)
    {y z} (hy : s.plan.Basic y) (hz : s.plan.Basic z)
    {k} (hk : CartInt k) {x} (eq : Clock.mode y k x = Clock.mode z k x) :
    Clock.mode ((s.dock.ops r).T y) k x = Clock.mode ((s.dock.ops r).T z) k x :=
  Switch.point ⟨r,some .T⟩ h safe (fun he => (ne he).elim) hy hz hk eq

end G.Lyre.Skin.Issued
end

namespace E.Engine
open ZoomCalc G G.Head Geo Place
open scoped ArrayFast

class YokeTheory [Request] [Design] [Forecast] [Size] [Socket] [Camera] [Flute] [Bank] : Prop where
  projection [Zoom] {i o s τ g} : Office.Alignment i o s τ g →
    ∀ {y}, o.space s τ y → Confined (fun l => l.1 = 0) y →
      ∃ z, g.Good z ∧ ∀ a k, CartInt k → eh k = 0 → chi k = 0 →
        Clock.mode (fun p => z (a,p)) k = Clock.mode (fun p => y (a,p)) k
  admits [Zoom] {i o s τ g} : Office.Alignment i o s τ g →
    s.program.stage = .idle → ∀ {y}, g.Good y → o.space s τ y
  fine [Zoom] {i o s τ g} : Office.Alignment i o s τ g →
    ∀ {y}, o.space s τ y → Confined groupG y →
      ∀ a, g.skin.plan.Fine (fun p => y (a,p))
  sold [Zoom] {i o s τ g} : Office.Alignment i o s τ g →
    Dock.Sector g.skin.dock o.rig.dock →
    Clock.LiftsSeq o.rig.beacon.per →
    (∀k, CartInt k → eh k = 0 → gh k ≠ 0 →
      ∀ X, o.rig.beacon.per k X = ((G.Mic.Glocal g.skin).per k X : K)) →
    ∀ {offers : Facing → Prop}, (∀ p, offers p → g.Mate p) →
      o.Sold s τ (s.program.stage ≠ .late) offers

namespace Office.Alignment
export YokeTheory (projection admits fine sold)
end Office.Alignment
end E.Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
