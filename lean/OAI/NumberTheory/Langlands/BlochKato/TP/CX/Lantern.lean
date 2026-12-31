module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Bead
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Jump
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Duet

/-!
# Lantern: the two sides to be compared

Given the three fabrics with projections to both sides, and their two
triples of movements. We use paired paths of output rank (D × ι) × D
for moving, restricting, paying the regenerative fee, and swinging to
critical width.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {E : Point} {I : Batch}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {U P X : Hull E I G} {D ι : Type}
variable {x x' y z : ℕ} {K L : Set (HD I G)} {d d' e fee : HD I G}
variable {S : Finset (Place ℚ)}

/-- Amplified coefficient label. -/
abbrev Band (D ι : Type) := (D × ι) × D

structure Lantern (U P X : Hull E I G) (D ι : Type) where
  dock : Dock U P X
  gP : Gambit P.F (D × ι)
  gX : Gambit X.F (D × ι)
  jump : Jump (HD I G)

namespace Lantern

variable (l : Lantern U P X D ι)

abbrev stage₂ (_l : Lantern U P X D ι) (K) (i) :=
  ((stage P.F K i).pow (Band D ι)).duet ((stage X.F K i).pow (Band D ι))

abbrev V (K) (d) (i) := ((l.stage₂ K i).obj d).carrier

abbrev clip (K) (i) : Path (l.stage₂ K i) (l.stage₂ K i) :=
  zip ((P.clip K i).pow _) ((X.clip K i).pow _) rfl

@[simp] theorem clip_fee (K) (i) : (l.clip K i).fee = 0 := rfl

abbrev snip (h : K ⊆ L) (i) : Path (l.stage₂ K i) (l.stage₂ L i) :=
  zip ((cut P.F h i).pow _) ((cut X.F h i).pow _) rfl

abbrev swing (K) : Path (l.stage₂ K d1) (l.stage₂ K d2) :=
  zip ((l.jump.lift P.F K d1).pow _) ((l.jump.lift X.F K d1).pow _) rfl

abbrev roll [Fintype D] [Fintype ι] [DecidableEq D]
    (a : Trip I G x y) (K) (i) : Path (l.stage₂ K i) (l.stage₂ K i) :=
  zip (a.ride (l.gP.v.right D) K i) (a.ride (l.gX.v.right D) K i) rfl

abbrev test (a : Trip I G x y) (K) (i) : Path (l.stage₂ K i) (l.stage₂ (a.add K) i) :=
  zip
    ((cut P.F (a.sub K) i ≫ₛ a.atom l.gP.t _ i).pow _)
    ((cut X.F (a.sub K) i ≫ₛ a.atom l.gX.t _ i).pow _) rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Synchronized payment operators, also on the common source. -/
structure Bill (_l : Lantern U P X D ι) (fee : HD I G) where
  u : U.F.Op U.F ∅ fee
  p : P.F.Op P.F ∅ fee
  x : X.F.Op X.F ∅ fee

abbrev bill (m : l.Bill fee) (K) (i) : Path (l.stage₂ K i) (l.stage₂ K i) :=
  zip ((wire m.p K i).pow _) ((wire m.x K i).pow _) rfl

@[simp] theorem snip_fee (h : K ⊆ L) (i) : (l.snip h i).fee = 0 := rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem swing_fee (K) : (l.swing K).fee = l.jump.price := by simp [swing]

@[simp] theorem roll_fee [Fintype D] [Fintype ι] [DecidableEq D]
    (a : Trip I G x y) (K) (i) : (l.roll a K i).fee = a.fee := rfl

@[simp] theorem test_fee (a : Trip I G x y) (K) (i) : (l.test a K i).fee = a.fee := by
  simp [test]

@[simp] theorem bill_fee (m : l.Bill fee) (K) (i) : (l.bill m K i).fee = fee := rfl

structure Here (K) : Prop where
  p : l.jump.Here P.F K
  x : l.jump.Here X.F K

variable {l} {a : Trip I G x y}

private theorem zip_square {R D : Type} [Ring R] [AddCommGroup D]
    [PartialOrder D] [IsOrderedAddMonoid D]
    {A A' B B' C C' Z Z' : Node R D}
    {p : Path A B} {p' : Path A' B'} {q : Path B Z} {q' : Path B' Z'}
    {r : Path A C} {r' : Path A' C'} {s : Path C Z} {s' : Path C' Z'}
    {e f g h}
    (hp : p ≫ₛ q = r ≫ₛ s) (hx : p' ≫ₛ q' = r' ≫ₛ s') :
    zip p p' e ≫ₛ zip q q' f = zip r r' g ≫ₛ zip s s' h := by
  rw [zip_seq, zip_seq]
  exact zip_congr hp hx

theorem snip_clip (l : Lantern U P X D ι) (h : K ⊆ L) (i) :
    l.snip h i ≫ₛ l.clip L i = l.clip K i ≫ₛ l.snip h i := by
  symm
  exact zip_square (pow_pair (wire_cut ..) _) (pow_pair (wire_cut ..) _)

theorem Here.swing_clip (h : l.Here K) :
    l.swing K ≫ₛ l.clip K d2 = l.clip K d1 ≫ₛ l.swing K := by
  exact zip_square (pow_pair (h.p.lift_op h.p _ _) _) (pow_pair (h.x.lift_op h.x _ _) _)

theorem Here.swing_snip (b : l.Here K) (c : l.Here L) (h : K ⊆ L) :
    l.swing K ≫ₛ l.snip h d2 = l.snip h d1 ≫ₛ l.swing L :=
  zip_square (pow_pair (b.p.lift_cut c.p h d1) _) (pow_pair (b.x.lift_cut c.x h d1) _)

theorem Here.swing_bill (b : l.Here K) (m : l.Bill fee) :
    l.swing K ≫ₛ l.bill m K d2 = l.bill m K d1 ≫ₛ l.swing K :=
  zip_square (pow_pair (b.p.lift_op b.p _ _) _) (pow_pair (b.x.lift_op b.x _ _) _)

theorem Here.swing_roll [Fintype D] [Fintype ι] [DecidableEq D]
    (b : l.Here K) (a : Trip I G x y) :
    l.swing K ≫ₛ l.roll a K d2 = l.roll a K d1 ≫ₛ l.swing K :=
  zip_square (b.p.lift_mat b.p _ d1) (b.x.lift_mat b.x _ d1)

theorem Here.swing_test (b : l.Here K) (c : l.Here (a.add K)) :
    l.swing K ≫ₛ l.test a K d2 = l.test a K d1 ≫ₛ l.swing (a.add K) := by
  apply zip_square
  · apply pow_pair
    exact (square_join (c.p.lift_op c.p _ d1).symm (b.p.lift_cut c.p _ d1).symm).symm
  · apply pow_pair
    exact (square_join (c.x.lift_op c.x _ d1).symm (b.x.lift_cut c.x _ d1).symm).symm
structure Bill.OK (m : l.Bill fee) (S : Finset (Place ℚ)) : Prop where
  alongP : m.p.comp l.dock.p = (l.dock.p.comp m.u).pay (add_comm ..).le
  alongX : m.x.comp l.dock.x = (l.dock.x.comp m.u).pay (add_comm ..).le
  calmP : l.gP.Calm S m.p
  calmX : l.gX.Calm S m.x

structure Bill.Still (m : l.Bill fee) : Prop where
  p : m.p.Stirs P.spin P.spin I.e
  x : m.x.Stirs X.spin X.spin I.e

variable {m : l.Bill fee}

theorem Bill.Still.bill_clip (h : m.Still) (K) (i) :
    l.bill m K i ≫ₛ l.clip K i = l.clip K i ≫ₛ l.bill m K i :=
  zip_square (pow_pair (Hull.wire_clip h.p K i) _) (pow_pair (Hull.wire_clip h.x K i) _)

theorem Bill.OK.test_bill (h : m.OK S) (ok : a.Ok (Envoy S)) (K) (i) :
    l.test a K i ≫ₛ l.bill m (a.add K) i = l.bill m K i ≫ₛ l.test a K i := by
  apply zip_square
  · apply pow_pair
    exact square_join ((h.calmP.calm_t.silent ok).atom (a.added _ K) i) (wire_cut ..).symm
  · apply pow_pair
    exact square_join ((h.calmX.calm_t.silent ok).atom (a.added _ K) i) (wire_cut ..).symm
theorem Bill.OK.roll_bill [Fintype D] [Fintype ι] [DecidableEq D]
    (h : m.OK S) (ok : a.Ok (Envoy S)) (mem : a.flag ∈ K) (i) :
    l.roll a K i ≫ₛ l.bill m K i = l.bill m K i ≫ₛ l.roll a K i :=
  zip_square (((h.calmP.calm_v.silent ok).right D).ride (Trip.board_of_mem mem) i)
    (((h.calmX.calm_v.silent ok).right D).ride (Trip.board_of_mem mem) i)

def clipBill (l : Lantern U P X D ι) : l.Bill 0 :=
  ⟨U.bead, P.bead, X.bead⟩

variable [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι]

structure Ready (l : Lantern U P X D ι) (S : Finset (Place ℚ))
    (w : Wind ι) (t : Wind Unit) : Prop where
  p : l.gP.Right S P.spin w t
  x : l.gX.Right S X.spin w t
  dockP : l.dock.p.Stirs U.spin P.spin I.e
  dockX : l.dock.x.Stirs U.spin X.spin I.e

namespace Ready

variable {w : Wind ι} {t : Wind Unit}

theorem clipBill_OK (h : l.Ready S w t) :
    l.clipBill.OK S :=
  ⟨Hull.bead_wire h.dockP, Hull.bead_wire h.dockX, h.p.calm_bead, h.x.calm_bead⟩

theorem test_clip (h : l.Ready S w t) (ok : a.Ok (Envoy S)) (K) (i) :
    l.test a K i ≫ₛ l.clip (a.add K) i = l.clip K i ≫ₛ l.test a K i :=
  h.clipBill_OK.test_bill ok K i

theorem roll_clip (h : l.Ready S w t) (ok : a.Ok (Envoy S)) (mem : a.flag ∈ K) (i) :
    l.roll a K i ≫ₛ l.clip K i = l.clip K i ≫ₛ l.roll a K i :=
  h.clipBill_OK.roll_bill ok mem i

end Ready
end Lantern
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
