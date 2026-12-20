module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Mortal
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Playback
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Chorale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter
variable [PrismAPI] [z.toPlayhouse.OffBook]
namespace Bench
variable {z} (b : z.Bench)

omit [z.toPlayhouse.OffBook] in
lemma wash_off {d f} (h : b.Off d f) (s) : b.wash d s (b.dye f) := by
  bstd with h; exact F.dye_clean h _

omit [z.toPlayhouse.OffBook] in
lemma wash_sub (d s) {c p} (h : b.wash d s c) (k : b.wash d s p) :
    b.wash d s (c-p) := by
  rw [sub_eq_add_neg]; exact b.wash_add _ _ _ _ h (b.wash_neg _ _ _ k)

lemma wash_test {u v s g d f} (l : b.Late d) (k : z.CardSound s u v 1)
    (pr : z.Projects b.x (z.lot (z.cardKey s u v 1)) g)
    (out : b.Off d (z.push.comp g))
    (diff : b.Off d (z.pull.comp g - f)) (short : b.Short f) :
    b.wash d s (b.dye f) := by
  have stripe := k.wash pr l
  rw [belt_one] at stripe
  have a := b.wash_sub _ _ (b.wash_off out _) stripe
  rw [sub_sub_cancel] at a
  have c := b.wash_off diff s
  rw [(b.tight_diff (by trop only [z.facts]) (k.short_pull pr) short).2] at c
  simpa using b.wash_sub _ _ a c

end Bench

variable [Spectrum.WAPI]

/-- A pin in the x-axis can't be paired with zero at each of the slots
 jointly reaching width x unless it's zero. Crucially, lift legally and use tuple
 vanishing (`off_all`) to obtain *simultaneous* wash, not just zero echo per slot. -/
lemma detect_all {I : NSA.Obj.{0}} [z.G.Small I] [HFinite I] {s : I → Slot}
    (ls : Legal s) (spot : ∀ i, z.Spot (s i))
    (sep : ∀ i j, i ≠ j → (s i).Apart (s j))
    {x u} (hx : z.Size x) (hu : z.Size u) (reach : x ≤ hsum (fun i => (s i).mu))
    {a : z.Note} (ha : a ∈ₕ z.axis x)
    (ker : ∀ i, a.pair 0 ∈ₕ z.pairzone (s i) u (s i).mu 1) : a = 0 := by
  obtain ⟨b,⟨m,c,e⟩,g,lg,p⟩ :=
    ((z.axis_read ha).and (Bench.pairs (k := fun i => z.cardKey (s i) u (s i).mu 1)
      (by legal) a 0 ker)).exists
  rw [←e]
  apply b.kill_cube hx ls spot sep reach c
  have out := b.off_all (fun i => z.push.comp (g i)) (by legal) (fun i => (p i).2.2)
  have diff := b.off_all (fun i => z.pull.comp (g i) - z.pull.comp m) (by legal)
    (fun i => by rw [Bench.ZeroCue,HX.act_sub_map,e,(p i).2.1,sub_self])
  filter_upwards [out,diff,b.late] with d h k l i
  exact b.wash_test l ⟨spot i,hu,z.size_mu (spot i),z.handy_one⟩ (p i).1
    (h i) (k i) (b.short_cube hx c)
