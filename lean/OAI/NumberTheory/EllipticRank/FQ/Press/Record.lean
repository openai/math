module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Fare
public import OAI.NumberTheory.EllipticRank.FQ.Qualified
public import OAI.NumberTheory.EllipticRank.Inv.API.Clamp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input} {c d : Stage z} {v : Mode z} (ω : Oracle.Eye)

theorem Stage.Sound.pure_all (h : c.Sound) :
    ★[F := z.f](c.toSlotList.All (Catalog.Slot.All F.toPalette.Good)) := by
  std_named [p := h.pure]
  intro i; obtain ⟨t,g,e⟩ := p i; rw [e]; exact g

namespace Reel
variable {x : Reel c v} {y : Reel d v}

@[internal] def prod (x : Reel c v) (y : Reel d v) : Reel (c.prod d) v := ★(x.prod y)

theorem Clamp.mono {a b} (h : x.Clamp a) (l : a ≤ b) : x.Clamp b := by
  standardize with h l
  exact ⟨fun i => (h.1 i).trans l,h.bounded.mono l⟩

theorem Good.clamp_M (h : x.Good) : x.Clamp z.M :=
  let ⟨_,_,e⟩ := h.clamp
  e.mono (by trop)

theorem Good.prod (h : x.Good) (k : y.Good) : (x.prod y).Good := by
  refine ⟨h.sound.prod k.sound, ?_, ?_⟩
  · std_named [a := h.clean, b := k.clean]; exact a.pull.add b.pull
  · obtain ⟨a,u,l⟩ := h.clamp; obtain ⟨b,t,m⟩ := k.clamp
    refine ⟨max a b, u.max t, ?_⟩
    std_named [l' := l.mono (le_max_left a b), m' := m.mono (le_max_right a b)]
    exact l'.prod m'

/-- Ticket for additivity (thus `Record.prod`). -/
theorem Good.prod_on (h : x.Good) (k : y.Good) :
    On z fun w => |(x.prod y).reader w - (x.reader w + y.reader w)| ≤ z.M⁻¹ := by
  have a : 2 ≤ z.M := by trop
  unfold On
  std_named [F := z.f, u := h.clean, v' := k.clean,
    b := h.clamp_M, e := k.clamp_M, s := (h.sound.prod k.sound).size,
    p := h.sound.pure_all, q := k.sound.pure_all] with a
  let f := fun t : Bool => if t then x.block else y.block
  have j : Block.Same (.pi f) (x.prod y).block := by
    rw [← Block.pile_eq, Tape.prod_block]; simp [f]
  let t : F.toPalette.Joint :=
    { v := v
      list := .ofFamily f
      size := by rw [SlotList.size_ofFamily, Fintype.card_bool]; exact_mod_cast a
      total := j.size.trans_le s.2
      clamp := fun | true => b | false => e
      good := fun | true => p | false => q }
  refine ⟨.add t, ?_, fun w hw => ?_⟩
  · exact fun | true => u | false => v'
  · let g := (F.reader.table w).cost v
    change |g (.pi f) - ∑ i, g (f i)| ≤ _ at hw
    have e : g (.pi f) = g (x.prod y).block := j.cost (F.reader.blanket w).toInvariant
    rw [e,Fintype.sum_bool] at hw
    exact hw

end Reel

/-- Reel is good, with the given fare. -/
structure Record (x : Reel c v) (a : z.G.R) : Prop where
  good : x.Good
  reads : Reads z ω x.reader a

theorem Reel.Good.record {x : Reel c v} (h : x.Good) : Record ω x (x.fare ω) :=
  ⟨h, h.reads ω⟩

theorem Stage.Sound.step (h : c.Sound) (v) {a} (ha : z.G.Mod a) :
    Record ω (.step c v a) (z.G.res a * c.rate ω) :=
  ⟨Reel.good_step h _ ha,Reel.reads_step _ h v ha⟩

theorem Stage.Sound.zero (h : c.Sound) (v) :
    Record ω (.step c v 0) 0 := by simpa using h.step ω v z.G.mod_zero

variable {ω}
namespace Record
variable {x : Reel c v} {y : Reel d v} {a b : z.G.R}

theorem fare (h : Record ω x a) : x.fare ω = a := h.reads.score_eq

theorem prod (h : Record ω x a) (k : Record ω y b) :
    Record ω (x.prod y) (a+b) := by
  refine ⟨h.good.prod k.good, (h.reads.add k.reads).pull (Reel.bounded _)
    (h.good.prod_on k.good) ?_⟩
  intro w e
  rw [Arr.add_apply]; trop

theorem same (h : Record ω x a) (k : Record ω y b) (s : ★(x.block.Same y.block)) :
    a = b := by
  refine h.reads.eq k.reads on_true ?_
  fqstd with s; exact fun w _ => s.cost (F.reader.blanket w).toInvariant

theorem cmp (h : Record ω x a) (k : Record ω y b)
    (s : ∀ w, x.reader w ≤ y.reader w) :
    a ≤ b :=
  h.reads.le k.reads on_true fun w _ => s w

theorem same_read (h : Record ω x a) (k : Record ω y b)
    (s : ∀ w, x.reader w = y.reader w) :
    a = b :=
  h.reads.eq k.reads on_true fun w _ => s w

/-- Compare by a stitch, using local law in the window on the target reel. -/
theorem stitch (h : Record ω x a) (k : Record ω y b) {e v'} {p : Reel e v'} {u}
    (l : Record ω p u) (s : ∀ w, window c w → x.reader w ≤ y.reader w + p.reader w) :
    a ≤ b + u :=
  h.reads.le (k.reads.add l.reads) h.good.sound.on fun w g => by
    rw [Arr.add_apply]; exact s w g

theorem mono (h : Record ω x a) {y : Reel c v} (k : Record ω y b)
    (s : ★(x.scene ≤ y.scene)) : a ≤ b := by
  rw [← h.fare, ← k.fare]
  exact h.good.mono _ k.good s
