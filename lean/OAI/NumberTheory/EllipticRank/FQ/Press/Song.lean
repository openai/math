module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Sink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input} (ω : Oracle.Eye)

@[internal] def songs (x : Bed z) (v : Mode z) : Obj.{1} :=
  ★[F := z.f](Test (F.K.ports v) x.A)

/-- Test on encoding group. -/
abbrev Song (x : Bed z) (v : Mode z) : Type 1 := songs x v

namespace Song
variable {x y : Bed z} {v : Mode z}

instance : Zero (Song x v) := ⟨★(0)⟩
instance : Add (Song x v) := ⟨fun t u => ★(t+u)⟩
instance : LE (Song x v) := ⟨fun t u => ★(t ≤ u)⟩

@[internal] def pull (t : Song y v) (f : Link x y) : Song x v := ★(t.pull f)

@[internal] def play (t : Song x v) : Reel x.stage v := ★(x.play t)

@[internal] def reader (t : Song x v) :=
  t.play.reader - (0 : Song x v).play.reader

def gross (t : Song x v) := t.play.fare ω

/-- Price on top of starts (net of empty-test gross). -/
def price (t : Song x v) := t.gross ω - (0 : Song x v).gross ω

@[internal] def Clear (t : Song x v) :=
  ★[F := z.f](t.Additive ∧ Qualified (admits F.book v) t)
@[internal] def Bound (t : Song x v) (H : ℝˢ) := ★(t.Bounded H)

/-- Working-size, additive, qualified. -/
structure Good (t : Song x v) : Prop where
  ready : x.Ready
  clear : t.Clear
  bounded : ∃ H, z.G.Mod H ∧ t.Bound H

variable {t u : Song x v}

theorem Good.play (h : t.Good) : t.play.Good := by
  refine ⟨h.ready.sound, ?_, ?_⟩
  · std_named [c := h.clear]; exact c.2.pull
  · obtain ⟨a,ma,hx⟩ := h.ready.bounds
    obtain ⟨b,mb,bt⟩ := h.bounded
    refine ⟨max a b,ma.max mb,?_⟩
    standardize with hx bt
    exact ⟨hx.mono (le_max_left ..),
      Test.bounded_pull.mpr (bt.mono (le_max_right ..))⟩

theorem good_zero (hx : x.Ready) (v) : Good (0 : Song x v) :=
  ⟨hx, by standardize; simp,
   0, z.G.mod_zero, by standardize; simp⟩

theorem Good.add (h : t.Good) (k : u.Good) : (t+u).Good := by
  obtain ⟨a,p,r⟩ := h.bounded
  obtain ⟨b,q,s⟩ := k.bounded
  refine ⟨h.ready, ?_, max a b,p.max q,?_⟩
  · std_named [i := h.clear, j := k.clear]; exact ⟨i.1.add j.1,i.2.add j.2⟩
  · standardize with r s
    exact Test.bounded_add.mpr ⟨r.mono (le_max_left ..),s.mono (le_max_right ..)⟩

theorem Good.pull (h : t.Good) (f : Link y x) (hy : y.Ready) : (t.pull f).Good := by
  obtain ⟨a,p,r⟩ := h.bounded
  refine ⟨hy, ?_, a,p,?_⟩
  · std_named [i := h.clear]; exact ⟨i.1.pull f,i.2.pull⟩
  · standardize with r; exact Test.bounded_pull.mpr r

theorem Good.record (h : t.Good) : Record ω t.play (t.gross ω) :=
  h.play.record _

theorem Good.reads (h : t.Good) : Reads z ω t.reader (t.price ω) :=
  (h.record ω).reads.sub ((good_zero h.ready v).record ω).reads

@[simp] theorem price_zero : (0 : Song x v).price ω = 0 := sub_self _

theorem Good.mono (h : t.Good) (k : u.Good) (l : t ≤ u) :
    t.price ω ≤ u.price ω := by
  unfold price
  refine sub_le_sub ((h.record ω).mono (k.record ω) ?_) le_rfl
  standardize with l
  rw [Slab.scene_play,Slab.scene_play]
  exact add_le_add le_rfl (Test.pull_mono l _)

theorem Good.nn (h : t.Good) : 0 ≤ t.price ω := by
  rw [← price_zero (x:=x) (v:=v) ω]
  exact (good_zero h.ready _).mono ω h (by standardize; simp)

@[internal] def prod (t : Song x v) (s : Song y v) : Song (x.prod y) v :=
  t.pull (.fst x y) + s.pull (.snd x y)

theorem Good.prod (h : t.Good) {s : Song y v} (k : s.Good) : (t.prod s).Good :=
  let r := h.ready.prod k.ready
  (h.pull _ r).add (k.pull _ r)

theorem gross_prod (h : t.Good) {s : Song y v} (k : s.Good) :
    (t.prod s).gross ω = t.gross ω + s.gross ω := by
  refine ((h.prod k).record ω).same_read ((h.record ω).prod (k.record ω)) ?_
  standardize
  intro; dsimp only; erw [Slab.play_prod x y t s]

theorem gross_zero_prod (hx : x.Ready) (hy : y.Ready) (v) :
    (0 : Song (x.prod y) v).gross ω = (0 : Song x v).gross ω + (0 : Song y v).gross ω := by
  rw [← gross_prod ω (good_zero hx v) (good_zero hy v)]
  congr 1; standardize; simp

theorem price_prod (h : t.Good) {s : Song y v} (k : s.Good) :
    (t.prod s).price ω = t.price ω + s.price ω := by
  rw [price,gross_prod ω h k,gross_zero_prod ω h.ready k.ready,price,price]
  ring
