module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Light
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.MeshBill

/-!
# Through-stop program
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q U : Part E}

structure Stage (B : Surface G) (p : Nat.Primes) (m : Mesh) (P : Part E) where
  d : Mappe P (Nib B)
  h : Tale.Change G p m d.s
  c : Tale.Change G p m d.s

namespace Stage

variable (a : Stage B p m P)

abbrev S := a.d.s

/-- Depth increment. -/
def diff (z) (i) := a.c z i - a.h z i

/-- Absolute pole shift. -/
def color (z : PhasePair G p) (s : m.Index) : Mappe P ℝ :=
  ⟨_, a.d.ok, fun i => (a.d.val i).foot z s.val - a.diff z i s⟩

structure Valid (H : Set (PhasePair G p)) : Prop where
  const {i j} (l : i ≤ j) : a.d.val i = a.d.val j
  mono (z) (hz : z ∈ H) : Monotone (a.diff z)
  light (i s) : Light (fun z => a.h z i s)
  cash (i s) : Light (fun z => a.c z i s)

lemma Valid.anti {a : Stage B p m P} {H} (v : a.Valid H) (z) (hz : z ∈ H) (s) :
    Antitone (a.color z s).val := by
  intro i j l
  exact sub_le_sub (by rw [v.const l]) (v.mono z hz l s)

/-- A transition from stage a to stage b, by way of a coarser wall stage. -/
structure Door (b : Stage B p m P) where
  wall : Stage B p m P
  left : a.S.Collapse wall.S
  right : b.S.Collapse wall.S

def Door.id : a.Door a :=
  ⟨a, .refl _, .refl _⟩

variable {a} {b : Stage B p m P}

structure Door.Valid (d : a.Door b) (H : Set (PhasePair G p)) (r : m.Index) : Prop where
  wall : d.wall.Valid H
  enlarge (i) : a.d.val i ≤ d.wall.d.val (d.left.cell i)
  new (j) : d.wall.d.val (d.right.cell j) = b.d.val j
  old (z) (hz : z ∈ H) (i) : a.h z i = d.wall.h z (d.left.cell i)
  reach (z) (hz : z ∈ H) (i s) :
    (a.color z s).val i ≤ (d.wall.color z s).val (d.left.cell i)
  exact (z) (hz : z ∈ H) (j) : d.wall.c z (d.right.cell j) = b.c z j
  shrink (z) (hz : z ∈ H) (j) : b.h z j ≤ d.wall.h z (d.right.cell j)
  stop (z) (hz : z ∈ H) (j s) (l : r ≤ s) :
    b.h z j s = d.wall.h z (d.right.cell j) s
  linear (z) (hz : z ∈ H) (j) : Through r (b.c z j)

lemma Door.Valid.id {H r} (v : a.Valid H)
    (linear : ∀ z, z ∈ H → ∀ j, Through r (a.c z j)) :
    (Door.id a).Valid H r :=
  ⟨v, fun _ => le_rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => le_rfl,
    fun _ _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ _ _ => rfl, linear⟩

end Stage

/-- up(A) = stage after processing A. Only upper sets matter. -/
structure Script (B : Surface G) (p : Nat.Primes) (m : Mesh) (P : Part E) where
  up : Set m.Index → Stage B p m P

namespace Script

variable (A : Script B p m P)
abbrev pre (r) := A.up (Set.Ioi r)
abbrev post (r) := A.up (Set.Ici r)
abbrev first := A.up ∅
abbrev last := A.up Set.univ

structure Prints (H : Set (PhasePair G p)) (T : Tale B p m P) : Prop where
  valid (s) : (A.up s).Valid H
  door (r) : ∃ d : (A.pre r).Door (A.post r), d.Valid H r
  start : A.first.d = T.start
  color (z) (hz : z ∈ H) (s) : (A.post s).color z s = T.color z s
  twice (z) (hz : z ∈ H) : Tale.price A.last.h z = T.twice z
  split : A.first.S.Split
  init (z) (hz : z ∈ H) (i) : A.first.c z i = 0
  center (z) (hz : z ∈ H) (s) : A.last.S.avg (fun i => A.last.h z i s) = 0
  mean (z) (hz : z ∈ H) (s) :
    (T.color z s).mean = (T.start.original z s).mean

end Script

lemma mark {S : Stencil E} {c : P.Carries S} {X : Type} {v w : S.I → X}
    (h : ∀ i, v i = w i) :
    Mappe.mk S c v = Mappe.mk S c w := by rw [funext h]

def Tale.Runs (H : Set (PhasePair G p)) (T : Tale B p m P) :=
  ∃ A : Script B p m P, A.Prints H T

namespace Stage
variable (d : Mappe P (Nib B)) (h : Tale.Change G p m d.s)
  {H : Set (PhasePair G p)}

def simple : Stage B p m P := ⟨d,h,fun _ _ => 0⟩

lemma simple_valid (sp : d.s.Split) (lh : ∀ i s, Light (fun z => h z i s)) :
    (simple d h).Valid H where
  const l := by rw [sp l]
  mono _ _ _ _ l := by rw [sp l]
  light := lh
  cash _ _ := Light.const _

lemma simple_color (z s) :
    (simple d h).color z s = (Tale.diagonal d h).color z s :=
  mark (fun i => by simp [simple,diff])

end Stage

lemma Tale.Runs.diag {H} (d : Mappe P (Nib B)) (sp : d.s.Split)
    {h : Tale.Change G p m d.s} (v : Even H h) :
    (diagonal d h).Runs H := by
  have va := Stage.simple_valid (H := H) d h sp v.light
  exact ⟨⟨fun _ => Stage.simple d h⟩, {
    valid _ := va
    door _ := ⟨_,Stage.Door.Valid.id va (fun _ _ _ => Through.zero)⟩
    start := rfl
    color z _ s := Stage.simple_color d h z s
    twice _ _ := rfl
    split := sp
    init _ _ _ := rfl
    center := v.center
    mean z hz s := by
      change d.s.avg (fun i => (d.val i).foot z s.val + h z i s) = _
      rw [Stencil.avg_add, v.center z hz, add_zero]
      rfl
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.Sheets
