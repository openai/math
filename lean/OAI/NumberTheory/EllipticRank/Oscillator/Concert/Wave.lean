module
public import OAI.NumberTheory.EllipticRank.Oscillator.Concert.Word
public import OAI.NumberTheory.EllipticRank.Oscillator.Concert.Octave
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Plot

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

variable {d : ℕˢ} {k l : Keys E} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}

open Stove

@[internal] def slot (f : Pen) (K : PipeKey E) : Session E :=
  track (samples (pen f K))

/-- Session for a word: expand each channel using a short
sampler, pad with inessential high bits. -/
@[internal] def wave (d : ℕˢ) (f : Pen) (k : Keys E) : Session E :=
  opack fun j => slot f (k (lo d (lo (d+snip) j))) (hi d (lo (d+snip) j))

theorem wave_eq (d) (f) (k : Keys E) (j) :
    wave d f k j = slot f (k (lo d (lo (d+snip) j))) (hi d (lo (d+snip) j)) := by
  standardize; rfl

theorem slot_swift {K : PipeKey E} (t : Tuneful K) {f} (b : Briefly f) :
    Swift snip (slot f K) := by
  intro j h
  rw [slot,track_eq]
  exact lens_quick (by brief [t.name, leaf_terse (snip_spool.trans spool_full) h])
    ((songH t.gentle _).trans (by trop))

theorem Works.wave (w : Works d k) {f} (b : Briefly f) :
    Swift short (wave d f k) := by
  intro j _
  rw [wave_eq]
  exact slot_swift (w.ok _ (lo_lt ..)) b _ (hi_lt (lo_lt ..))

namespace Console

variable [Oven V] (c : Console E V)
variable {K L : PipeKey E}

theorem slot_pair (a : Tuneful K) (b : Tuneful L) :
    (c.play snip (tandem (slot leftPen K) (slot rightPen L))).Near snipS
      (c.leaf (HChannel.prod K L)) := by
  have p : tandem (samples (pen leftPen K)) (samples (pen rightPen L)) =
      samples (octave K L) := by standardize; rfl
  rw [slot,slot,c.track_tandem,p]
  exact c.octave_play a b

theorem wave_pair (w : Works d k) (v : Works d l) :
    (c.play short (tandem (wave d leftPen k) (wave d rightPen l))).Near snipS
      (c.word d (jointKeys k l)) := by
  let F i j := c.center + c.note
    (tandem (slot leftPen (k i)) (slot rightPen (l i)) j)
  have lf : Legal F := by unfold F; legal
  have e : c.play short (tandem (wave d leftPen k) (wave d rightPen l)) =
      bake d (fun i => bake snip (F i)) := by
    rw [← bake_zip (w.fit.trans short_full) F lf,← bake_pad short_full w.fit (by legal)]
    unfold play; congr 1
    funext j; unfold F
    rw [tandem_eq,tandem_eq,wave_eq,wave_eq]
  rw [e,word]
  refine near_bake w.full (by legal) (by legal) (fun j hj => ?_)
  rw [jointKeys_val]; exact c.slot_pair (w.ok j hj) (v.ok j hj)
