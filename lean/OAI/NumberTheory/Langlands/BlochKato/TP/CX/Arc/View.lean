module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Fork
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PowOp

/-!
# Decoding paid operators between halls via the peeking ghost

The price of the decoded operator really doesn't matter.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime]
  {k l : Set (Paint K)} {r s : Paint K}

section

variable {F G H : Fabric R (Paint K)}

theorem hush_putL (g : Op G H k 0) (f : Op F G k r) :
    (g.putL f).whisper hush = (g.whisper hush).comp (f.whisper hush) :=
  Ghost.whisper_adjust _ (g.comp f) (add_zero _)

theorem hush_putR (g : Op G H k r) (f : Op F G k 0) :
    (g.putR f).whisper hush = (g.whisper hush).comp (f.whisper hush) :=
  Ghost.whisper_adjust _ (g.comp f) (zero_add _)

end

variable {X Y Z : Warp R (Paint K)} {x y z m : ℕ}

def View (b : Hall p X x) (c : Hall p Y y)
    (f : Op (b.Y.F m) (c.Y.F m) k r) (v : Ghost hush (X.F m) (Y.F m) k) : Prop :=
  (c.look m k).comp (f.whisper hush) = v.comp (b.look m k)

namespace View

variable {b : Hall p X x} {c : Hall p Y y} {d : Hall p Z z}
  {f : Op (b.Y.F m) (c.Y.F m) k r} {v : Ghost hush (X.F m) (Y.F m) k}

theorem of_match {g : Op (X.F m) (Y.F m) k s}
    (h : ((c.peek m k).comp f).Matches (g.comp (b.peek m k))) (e : r.2 = s.2) :
    View b c f (g.whisper hush) :=
  h.hush (by simp [Hall.fee_snd,e])

theorem comp {w} {g : Op (c.Y.F m) (d.Y.F m) k s}
    (hg : View c d g w) (hf : View b c f v) :
    View b d (g.comp f) (w.comp v) := by
  unfold View
  rw [Ghost.whisper_comp, ← Ghost.assoc,hg,Ghost.assoc,hf,Ghost.assoc]

theorem cut (h : View b c f v) (i : k ⊆ l) :
    View b c (f.cut i) (v.cut i) := by
  simpa [View] using congrArg (fun t => t.cut i) h


theorem hides (h : View b c f v) (hb : b.Lit) (hc : c.Lit) :
    (f.whisper hush).comp (b.hid m k) = (c.hid m k).comp v := by
  apply hc.through
  rw [← Ghost.assoc,h,Ghost.assoc,hb.look_hid,Ghost.comp_id,
    ← Ghost.assoc,hc.look_hid,Ghost.id_comp]

theorem trail {c : Hall p X y} {f : Op (b.Y.F m) (c.Y.F m) k r} {v}
    (h : View b c f v) {a a'} (i : a+r ≤ a') :
    Trail b c (f.map i) v :=
  ⟨_,Chirp.map _ _,h⟩

end View

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
