module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Wheel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Lobby security

F.D11. Restoring with a gate. We apply a lock in both loops of
the edit solver. Only the differences need the C,T rail, so
a localised rail condition is enough. On bass the gate condition
is just exact axiality. This is maintained using support in
conjunction with the quiet zone for the radial primitive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Engine Place

variable [Zoom] [Request] [Design] [Forecast]
variable (b : Book)

/-- Region needed for the localisation of the rail test. -/
abbrev loiter : Set K4 :=
  {x | Fuzzy (b.ann.level x) (10 * b.dial.Odiam)}

/-- Where we check the exact axial cancellations. -/
abbrev lobby : Set K4 :=
  {x | Fuzzy (0.5e-16 * b.dial.Ldiam) (b.ann.level x) ∧
    Fuzzy (b.ann.level x) (10 * b.dial.Odiam) ∧ b.dial.Admit b.ann 608 x}

/-- A page under surveillance. -/
def Watched [E.Size] [Socket] (g : Gate b.page) (Y : Page b) : Prop :=
  Space.Matrix g.Holds (fun z => Y.1 z.1 z.2.2) ∧
  Space.Matrix g.Holds (Function.uncurry Y.2)

variable {b}

theorem wait_or_go (x) : x ∈ loiter b ∨ x ∈ earlier b :=
  (le_total _ _).imp Fuzzy.of_le Fuzzy.of_le

/-- The cone from the lobby stays within the lobby or
eventually enters the earlier zone. -/
theorem Shelter.lobby_upper {a : Atlas b} (h : Shelter a) (w : WideZ (lobby b)) :
    Pin.Upper a (lobby b ∪ earlier b) where
  wide := w.union h.earlier_upper.wide
  reaches hp hq zp zq ang f hx := by
    rcases hx with hx|hx
    · apply (wait_or_go _).imp _ id
      intro low
      rw [← Door.level_chart h.regular hp, ← Door.level_chart h.regular hq] at f
      exact ⟨hx.1.trans f,low,by
        rw [Dial.admit_pocket h.regular hq, ← ang]
        exact (Dial.admit_pocket h.regular hp).mp hx.2.2⟩
    · exact .inr (h.earlier_upper.reaches hp hq zp zq ang f hx)

def PassLobby (b : Book) (v : Bass) : Prop :=
  ∀ a t x, x ∈ lobby b → v (a + Pi.single 1 t) x = v a x

namespace PassLobby
variable {v w : Bass}

theorem zero : PassLobby b 0 := fun _ _ _ _ => rfl

theorem add (h : PassLobby b v) (k : PassLobby b w) : PassLobby b (v + w) :=
  fun _ _ _ hx => congrArg₂ (· + ·) (h _ _ _ hx) (k _ _ _ hx)

theorem lim (s v) (hs : Convs s v) (h : ∀ n, PassLobby b (s n)) :
    PassLobby b v :=
  fun _ _ _ hx => ((hs.limZ.apply _).apply _).uniq
    (((hs.limZ.apply _).apply _).congr (.of_forall fun n => (h n _ _ _ hx).symm))

private theorem hush (h : PassLobby b v) (k : Hush (earlier b) v) (a t) :
    Set.EqOn (v (a + Pi.single 1 t) - v a) 0 (lobby b ∪ earlier b) :=
  fun _ hx => sub_eq_zero.mpr (hx.elim (h _ _ _) (fun e => (k _ e).trans (k _ e).symm))

variable [E.Size] [Socket]

theorem turn [RawTheory] {o : Office b} {e : Age}
    (r : Radial o e) (wide : WideZ (lobby b))
    (i : Pedal.Ripe (o.hearth e) v) (j : Pedal.Ripe (o.hearth e) w)
    (k : Hush (earlier b) v) (l : Hush (earlier b) w)
    (m : PassLobby b v) (n : PassLobby b w) :
    PassLobby b (pedal o v w) := by
  intro a t x hx
  let a' := a + Pi.single 1 t
  have p := r.lesson.zero_on
    (Radial.weather_sub (r.sky i a') (r.sky i a)) (Radial.weather_sub (r.sky j a') (r.sky j a))
    (r.shelter.lobby_upper wide) (m.hush k a t) (n.hush l a t)
  rw [r.lesson.sub (r.sky i a') (r.sky j a') (r.sky i a) (r.sky j a)] at p
  exact sub_eq_zero.mp (p (.inl hx))

theorem iff_gate [FourierTheory] {canvas : Canvas b.page} {g : Gate b.page}
    (hg : g.Valid canvas) (lane : ∀ d, g.axis d ↔ d.2.2 ∈ lobby b) :
    PassLobby b v ↔ Space.Matrix g.Holds (fun z => v z.1 z.2.2) := by
  constructor
  · intro h i j
    exact {
      ok := by
        intro d l hl nv
        simp only [seat, fourierCoeffZ_const _ hl] at nv
        split at nv
        · subst l; exact hg.zero _
        · exact (nv rfl).elim
      axis := by
        intro d l hl ax t
        simp only [seat, fourierCoeffZ_const _ hl]
        split
        · subst l
          rw [hg.weight_zero ax, one_mul]
          exact congrArg (· i j) (h d.1 t _ ((lane d).mp ax))
        · rw [mul_zero]
      quiet := fun _ _ _ => rfl }
  · intro h a t x hx
    exact Matrix.ext fun i j => by
      have ax := (lane (a,0,x)).mpr hx
      have e := (h i j).axis CartInt.zero ax t
      simpa only [seat,fourierCoeffZ_const _ CartInt.zero,↓reduceIte,hg.weight_zero ax,one_mul] using! e

end PassLobby

variable [E.Size] [Socket] (o : Office b) (e : Age) (g : Gate b.page)

/-- Working with the gate in place. -/
abbrev sentryHall : Hearth (Knobs b) :=
  { o.hearth e with space := fun f => (o.hearth e).space f ∧ g.Holds f }

local notation "hh" => o.hearth e
local notation "gg" => sentryHall o e g
local notation "ff" => o.rig.furnace Ret.wall

structure Sentry : Prop where
  valid : g.Valid (e.showing o.toJar).canvas
  lane (d) : g.axis d ↔ d.2.2 ∈ lobby b
  wide : WideZ (lobby b)
  bare : (gg).Warm ff .bare
  second : (gg).Warm ff .second
  localised {y} : (gg).Has y → (∀ a k x, x ∉ loiter b → y a (k,x) = 0) →
    (gg).Has (fun a => ((ff).ops a).C (Clock.osc (y a))) ∧
    (gg).Has (fun a => ((ff).ops a).T (Clock.osc (y a)))

namespace Sentry
variable {o e g} (h : Sentry o e g)
include h

private theorem lim (s y) (hs : Convs s y) (in_hall : ∀ n, (gg).Has (s n)) :
    (gg).Has y :=
  fun i j => h.bare.full.stable.limNet
    (F := fun n _ z => s n z.1 z.2 i j) (f := fun _ z => y z.1 z.2 i j)
    (fun _ p _ => (hs p).mono fun _ hc _ _ => (hc _ _).entry i j)
    (fun n => in_hall n i j)

private theorem sub {y z} (hy : (gg).Has y) (hz : (gg).Has z) : (gg).Has (y - z) :=
  fun i j => h.bare.full.stable.sub
    (f := fun _ (p : Site (Knobs b)) => y p.1 p.2 i j)
    (g := fun _ (p : Site (Knobs b)) => z p.1 p.2 i j) (hy i j) (hz i j)

private theorem add {y z} (hy : (gg).Has y) (hz : (gg).Has z) : (gg).Has (y + z) :=
  fun i j => h.bare.full.stable.add
    (f := fun _ (p : Site (Knobs b)) => y p.1 p.2 i j)
    (g := fun _ (p : Site (Knobs b)) => z p.1 p.2 i j) (hy i j) (hz i j)

variable {l m : Load} {Y Z : Page b}

private theorem coat_sub
    (safe : o.rig.dock.Safe)
    (hy : (gg).Hot ff l Y.1 (out o l Y))
    (hz : (gg).Hot ff m Z.1 (out o m Z))
    (mean : ∀ a, Clock.mean ((Y.2 - Z.2) a) = 0)
    (same : Same (earlier b) Y.2 Z.2)
    (same_F : Same (earlier b) (out o l Y).F (out o m Z).F) :
    (gg).Has (coat o .wall l Y - coat o .wall m Z) := by
  have dy : (gg).Has (Y.2 - Z.2) := h.sub hy.y hz.y
  have c := (h.localised dy
    (fun _ _ _ hx => sub_eq_zero.mpr (same _ _ _ ((wait_or_go _).resolve_left hx)))).1
  have t := (h.localised (h.sub hy.F hz.F)
    (fun _ _ _ hx => sub_eq_zero.mpr (same_F _ _ _ ((wait_or_go _).resolve_left hx)))).2
  refine (congrArg (gg).Has (funext fun a => ?_)).mpr (h.add (h.sub dy c) t)
  rw [Pi.sub_apply, coat, coat, ← Assay.seed_sub safe, Pi.add_apply, Pi.sub_apply]
  rw [Clock.osc_of_mean_zero (mean a)]
  rfl

variable [FourierTheory]

private theorem checkin (dy : (hh).Done ff l Y.1 Y.2)
    (bass : PassLobby b Y.1) (wave : (gg).Has Y.2) :
    (gg).Done ff l Y.1 Y.2 :=
  ⟨⟨fun i j => ⟨dy.metric.1 i j,(PassLobby.iff_gate h.valid h.lane).mp bass i j⟩, dy.metric.2⟩,
    wave,dy.symm,dy.price⟩

variable [Axis.Theory] [AfterTheory] [RawTheory]

/-- Activate both loops with the lobby gate. -/
theorem lock (w : Wheel o e .wall) (hy : Legal o e Y)
    (bass : PassLobby b Y.1) (wave : (gg).Has Y.2) :
    Wheel.Lock o e .wall .bare .second Y 0 (earlier b) (PassLobby b) (gg).Has where
  init := .zero
  seed := wave
  soft := PassLobby.lim
  hard := h.lim
  keep Z v zv dz same_F i k m yz same next := by
    have hot₀ := out_hot (Y := Y) h.bare (h.checkin (w.forge.done hy _) bass wave)
    have hot₁ := out_hot (Y := Z) h.second (h.checkin dz
      (by rw [zv, Prod.fst_zero, add_zero]; exact bass.add m)
      next)
    refine ⟨?_,?_⟩
    · rw [Prod.snd_zero, add_zero]
      exact h.sub next (h.coat_sub w.forge.sound.safe hot₁ hot₀
        (fun a => by rw [Pi.sub_apply, Clock.mean_sub, yz.mean, hy.wave.mean, sub_self]) same same_F)
    · rintro _ rfl j l'
      have u := h.sub hot₁.eff hot₀.eff
      exact PassLobby.turn w.radial h.wide i j k l' m
        ((PassLobby.iff_gate h.valid h.lane).mpr (fun a b => (u a b).2))

/-- Restoring from a watched configuration gives a
watched configuration. -/
theorem security [GraftTheory] [BoilerTheory] [Cal.ZoomTheory]
    {z} (yard : Yard o z) (run : Running b e)
    (hy : Legal o e Y) (watch : Watched b g Y) :
    Watched b g (restore o Y) := by
  have w := yard.wall run
  have bass := (PassLobby.iff_gate h.valid h.lane).mpr watch.1
  obtain ⟨_, secure, watched⟩ := w.locked hy (yard.zero run)
    ⟨earlier_closed,yard.shelter.earlier_upper,yard.absent run hy,.zero⟩
    (h.lock w hy bass (fun i j => ⟨hy.wave.has i j,watch.2 i j⟩))
  rw [Prod.fst_zero, add_zero] at secure
  exact ⟨(PassLobby.iff_gate h.valid h.lane).mp
    (by simpa only [sub_add_cancel] using! secure.add bass), fun i j => (watched i j).2⟩

end Sentry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
