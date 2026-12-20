module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Echo
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Groove
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Reel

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
variable [PrismAPI] [z.toPlayhouse.OffBook]

structure CardSound (s : Slot) (x y : ℝˢ) (A : z.Col) : Prop where
  stamp : z.Spot s
  left : z.Size x
  right : z.Size y
  player : z.Handy A

namespace CardSound
variable {z} {s u v A} (k : z.CardSound s u v A)

lemma code (k : z.CardSound s u v A) :
    (z.card s u v A).Print (z.cardKey s u v A) :=
  (z.card_keeps z.v k.stamp k.left k.right k.player).stamp

variable {b : z.Bench} {g : z.Via b.R z.Sock}
    (pr : z.Projects b.x (z.lot (z.cardKey s u v A)) g)
include k pr

lemma short_pull : b.Short (z.pull.comp g) :=
  b.short_spool pr k.code (by simpa using k.left)

lemma short_push : b.Short (z.push.comp g) :=
  b.short_spool pr k.code (by simpa using k.right)

open Bench

lemma wash {d} (l : b.Late d) :
    b.wash d s (b.dye (z.push.comp g) - b.belt A (b.dye (z.pull.comp g))) := by
  have t := k.code
  have c := z.curtain
  have r := b.carries l
  bstd with pr t c r; exact F.groove _ pr t c r

lemma echo :
    b.echo s (z.C.act z.push (z.C.act g b.a)) =
      b.tint s A (b.echo s (z.C.act z.pull (z.C.act g b.a))) := by
  rw [←HX.act_comp, ←HX.act_comp, b.echo_spec _ (b.mild (k.short_push pr)),
    b.echo_spec _ (b.mild (k.short_pull pr)), tint_paint, paint_eq, soaked_iff]
  exact b.late.mono (fun _ => k.wash pr)

omit pr in
/-- The card relation implies the stripe on `echo`s, using a lift via the ticket. -/
lemma playback {p : z.C.Pin ⊤ _} (m : p ∈ₕ z.pairzone s u v A) :
    ∀ᶠ b : z.Bench in atTop, b.echo s p.snd = b.tint s A (b.echo s p.fst) := by
  obtain ⟨a,h,rfl⟩ := Zone.mem_image.mp m
  simp only [both,HX.act_pair,Pin.fst_pair,Pin.snd_pair]
  filter_upwards [Bench.lot h] with b t
  obtain ⟨g,pr,rfl⟩ := t
  exact k.echo pr
