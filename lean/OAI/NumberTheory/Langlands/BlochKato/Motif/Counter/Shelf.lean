module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAxisRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylinder

/-!
# Rows and shelves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open Analysis.Langlands

open ArithmeticIntersections.Packet

variable {S : Space}

def row (p : Pack) (x : Cut S) : Cut S := Cut.axis p.keys ⊗ᵤ x

lemma row_mono (p : Pack) {x y : Cut S} (h : x ≤ y) : row p x ≤ row p y :=
  Cut.tensor_mono le_rfl h

private lemma bare (p : Pack) : (Cut.axis p.keys : Cut S).Bare :=
  (Cut.in_axis _).mono (fun _ => p.snd_of_mem_keys)

lemma row_rank {p : Pack} {x : Cut S} (d : Apart x p.wire) :
    (row p x).rk = p.size * x.rk := by
  rw [row, Cut.tensor_comm, Cut.rk_tensor (bare p) (p.apart_axis d).symm,
    Cut.rk_axis, p.card_keys, mul_comm]
  rfl

lemma row_sup {p : Pack} {x y : Cut S} (dx : Apart x p.wire) (dy : Apart y p.wire) :
    row p (x ⊔ y) = row p x ⊔ row p y := by
  simpa only [row, Cut.tensor_comm (Cut.axis _)] using
    Cut.sup_tensor (bare p) (p.apart_axis dx).symm (p.apart_axis dy).symm

lemma wire_gap {x : Cut S} {q : Wire} (h : Supports {q} x)
    {p : Pack} (d : p.wire ≠ q) : Apart x p.wire :=
  apart_wire.mpr ⟨_, Local.singleton _, h, d⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type}

section
variable (A : Slots G J S) (Q : Chart G J) (p : Pack)

abbrev box : Ivl S := A.box p.chart Q

abbrev edge (f : Age G) : Cut S := A.tri p.chart Q f.toProfile

def shelf (D : A.Divisor) (f : Age G) : Cut S :=
  edge A Q p f ⊔ row p (D Q)

end

variable {A : Slots G J S} {Q : Chart G J} {p : Pack}

lemma row_lo (h : A.MDS) (Q : Chart G J) (p : Pack) :
    row p (A.obj Q).lo = (box A Q p).lo := by
  rw [box, Slots.box_def, h.obj_chart, Ivl.tensor_lo]
  change _ = (⊥ : Cut S) ⊗ᵤ _ ⊔ _
  rw [Cut.bot_tensor, bot_sup_eq]
  rfl

lemma row_size (h : A.Generated) (d : p.wire ≠ Q.wire)
    {x : Cut S} (dx : Apart x p.wire) :
    (box A Q p).size (row p x) = p.size * (A.obj Q).size x := by
  have dy := wire_gap (h.mobile.supports_obj Q).loK d
  rw [Ivl.size_def, Ivl.size_def, ← row_lo h.mds, row_rank dx, row_rank dy, mul_sub]

lemma shelf_blank (h : A.MDS) (p : Pack) {D : A.Divisor}
    (b : D Q = (A.obj Q).lo) (f : Age G) :
    shelf A Q p D f = edge A Q p f := by
  rw [shelf, b, row_lo h]
  exact sup_eq_left.mpr (A.has_tri _ _ _).1

lemma row_cyl (h : A.MDS) (p : Pack) {x} (hx : (A.obj Q).Has x) :
    row p x = (A.obj Q).cyl (A.obj p.chart) x := by
  rw [h.obj_chart, Ivl.cyl_eq' hx]
  change _ = (⊥ : Cut S) ⊗ᵤ _ ⊔ _
  rw [Cut.bot_tensor, bot_sup_eq]
  rfl

def Within (p : Pack) (Q : Chart G J) (x : Cut S) : Prop :=
  Supports {p.wire, Q.wire} x

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma within_row (p : Pack) {x : Cut S} (hx : Supports {Q.wire} x) :
    Within p Q (row p x) :=
  (p.supports_axis.mono (by simp)).tensorK (hx.mono (by simp))

lemma within_lo (h : A.Generated) (Q : Chart G J) (p : Pack) :
    Within p Q (box A Q p).lo := by
  rw [← row_lo h.mds]
  exact within_row p (h.mobile.supports_obj Q).loK

lemma within_edge (h : A.Mobile) (Q : Chart G J) (p : Pack) (f : Age G) :
    Within p Q (edge A Q p f) := by
  intro g hg
  have a : g • p.chart = (p.chart : Chart G J) :=
    Chart.supports _ g fun _ hv => hg _ (by left; exact hv)
  have b : g • Q = Q := Q.supports g fun _ hv => hg _ (by right; exact hv)
  rw [edge, h.smul_tri, a, b]

lemma within_shelf (h : A.Mobile) (Q : Chart G J) (p : Pack) (D : A.Divisor) (f : Age G) :
    Within p Q (shelf A Q p D f) :=
  Supports.supK (within_edge h Q p f) (within_row p (D.supports Q))

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
