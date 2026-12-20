module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.ExitMusic
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Echo
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Feedback

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater
namespace Run
variable (z : Run)

open Filter
variable [PrismAPI] [Spectrum.WAPI] [z.toPlayhouse.OffBook]
variable {I : NSA.Obj.{0}} [z.G.Small I] [HFinite I] {s : I → Slot}

namespace Bench
variable {z} (b : z.Bench)

lemma washed {u d f} (ls : Legal s)
    (spot : ∀ i, z.Spot (s i))
    (sep : ∀ i j, i ≠ j → (s i).Apart (s j))
    (reach : u ≤ hsum (fun i => (s i).mu))
    (h : b.Tight (z.n * (u-z.fold)) f)
    (w : ∀ i, b.wash d (s i) (b.dye f)) :
    b.listen d f ≤ z.strings * (1/z.n) := by
  have c := z.curtain
  have t := z.score
  have th i := (spot i).1.trans z.master_mem
  have sm : (hcard I : ℝˢ) ≤ z.fader := by
    trop only [show z.G.Mod (hcard I) from Scale.Small.mod,z.v.range,z.weather]
  obtain ⟨s,rfl⟩ := ls.internal
  bstd with sep reach w h c t th sm
  let := t.laws
  let := Fintype.ofFinite I
  exact F.washed_out ⟨sm,th,fun _ _ h => sep _ _ h,by simpa using reach⟩ c h w

/-- If color of the cube listener is eventually (on desks)
 simultaneously silent at slots reaching its width, it reads zero at the pin.
 Uses reflection on desks and `washed`. -/
lemma kill_cube {u g} (hu : z.Size u) (ls : Legal s)
    (spot : ∀ i, z.Spot (s i))
    (sep : ∀ i j, i ≠ j → (s i).Apart (s j))
    (reach : u ≤ hsum (fun i => (s i).mu))
    (pr : z.Projects b.x (z.lot (z.cubeKey u)) g)
    (wash : ∀ᶠ d in b.rows, ∀ i, b.wash d (s i) (b.dye (z.pull.comp g))) :
    z.C.act (z.pull.comp g) b.a = 0 := by
  obtain ⟨d,l,w⟩ := (b.late.and wash).exists
  suffices away : b.listen d (z.pull.comp g) ≤ z.strings * (1/z.n) from
    b.reflect l _ (by trop only [away,z.strings_spec,z.v.range,z.facts])
  refine b.washed ls spot sep reach ?_ w
  have h := z.cube_print hu
  have e := z.cube_width u
  have c := z.curtain
  bstd with pr h e c
  simpa only [e] using! (F.released_blend pr h c (.inl 0)).range

end Bench

/-- Detection at a stamp. -/
lemma detect {t} {a : z.Note} (spot : z.Spot t)
    (ha : a ∈ₕ z.axis t.mu)
    (quiet : ∀ᶠ b : z.Bench in atTop, b.echo t a = 0) : a = 0 := by
  have hx := z.size_mu spot
  obtain ⟨b,⟨g,pr,rfl⟩,q⟩ := ((z.axis_read ha).and quiet).exists
  rw [b.echo_spec _ (b.mild (b.short_cube hx pr)), b.paint_zero, b.soaked_iff] at q
  apply b.kill_cube hx (s := fun _ : fixed Unit => t) (by legal) (fun _ => spot) _ _ pr
  · exact q.mono (fun _ h _ => h)
  · standardize; simp
  · standardize; simp

/-- Equality of pins in the critical axis can be checked by checking their `echo`s
 on sufficiently high benches. -/
lemma detect_eq {t} {a a' : z.Note} (spot : z.Spot t)
    (ha : a ∈ₕ z.axis t.mu) (ha' : a' ∈ₕ z.axis t.mu)
    (quiet : ∀ᶠ b : z.Bench in atTop, b.echo t a = b.echo t a') : a = a' := by
  apply sub_eq_zero.mp
  apply z.detect spot (Zone.sub_mem _ ha ha')
  filter_upwards [quiet,z.axis_diff t (z.size_mu spot) ha ha'] with b e h
  exact h.trans (sub_eq_zero.mpr e)
