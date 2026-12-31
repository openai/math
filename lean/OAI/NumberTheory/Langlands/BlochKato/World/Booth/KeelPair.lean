module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailWide
public import OAI.NumberTheory.Langlands.BlochKato.Descent.PairProbe.LedgerFlow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutDirect

/-!
# Billing on a pair of parents
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

open PairProbe _root_.Filter _root_.Topology

variable {b : W.Booth T} {i : Bool} (H : b.Keel i)

local notation "X" => Cut W.mega.space

abbrev Receipt (b : W.Booth T) (i : Bool) (q : PairProbe) (M : b.F.Model) (x : X) :=
  b.Bill i q.2.chart q.1.chart M x

omit [HaveMarker] in
theorem parent (P : Pack) :
    (A).obj ((P.chart : J).dawn) = (Cut.axis P.keys).ivl := by
  rw [Chart.dawn, Chart.reindex_chart]
  exact (show (A).MDS from W.stage.mds).obj_chart _

theorem stamp {q : PairProbe} {M x} (h : b.Receipt i q M x) : see i M q = x.rk := by
  have e := h.cost
  rw [Chart.width_chart, Chart.width_chart, Slots.box, parent, parent, Ivl.size] at e
  simpa [see, both, Ivl.tensor_lo] using e

omit [HaveMarker] in
theorem parent_direct {P Q : Pack} (d : P.wire ≠ Q.wire) : DirectKeys P.keys Q.keys := by
  rintro ⟨x,y⟩ ⟨u,v⟩ ⟨s,t⟩ ⟨r,k⟩ h
  obtain ⟨i,_,e⟩ := P.mem_keys.mp u
  obtain ⟨j,_,f⟩ := Q.mem_keys.mp v
  obtain ⟨i',_,g⟩ := P.mem_keys.mp r
  obtain ⟨j',_,l⟩ := Q.mem_keys.mp k
  dsimp at e f g l h
  subst x y s t
  have E : i = i' := by
    simpa [d,d.symm] using congrArg (fun k : Key => k.1 P.wire) h
  subst i
  exact Prod.ext rfl (add_left_cancel h)
namespace Keel

abbrev spread (q : PairProbe) : X := H.high q.2.chart ⊗ᵤ Cut.axis q.1.keys

theorem spread_test [b.F.Sound] [AxisAPI] :
    ∀ᶠ q in net, b.Receipt i q H.model (H.spread q) ∧
      (H.spread q).rk = q.1.size * H.weight := by
  refine test.mpr ?_
  filter_upwards [outward_sky (C := C) (k := k) H.path.near 0] with Q q
  filter_upwards [outward_sky (C := C) (k := k) H.path.near H.d,
    Pack.fresh_outward (Local.singleton Q.wire)] with P p d
  have a := H.bill p q d
  constructor
  · rw [Ivl.cyl_eq (H.has p), parent Q] at a
    simpa using a
  · have x := H.has p
    have j := H.size p
    rw [parent] at x j
    have g := Cut.rk_tensor_axis (Cut.le_axis.mp x.2) (parent_direct d)
    rw [Pack.card_keys, show (H.high P.chart).rk = H.weight by simpa [Ivl.size] using j] at g
    exact g

end Keel

namespace Sail

variable (S : b.Sail i) (H : b.Keel i)

abbrev plate (q : PairProbe) := S.square q.2 q.1.chart ⊔ H.spread q

def overlap (R : b.Keel i) (q : PairProbe) := (R.spread q ⊓ S.plate H q).rk

theorem net_above : ∀ᶠ q in net, S.Above q.2 q.1.chart := by
  apply test.mpr
  filter_upwards [S.outward_ok] with Q q
  exact outward_above q

variable [b.F.Sound] [AxisAPI]

theorem plate_test : ∀ᶠ q in net,
    b.Receipt i q (S.model ⊓ H.model) (S.plate H q) := by
  filter_upwards [S.net_above, H.spread_test] with q a t
  exact a.bill.inf t.1

theorem overlap_eq (R : b.Keel i) :
    ∀ᶠ q in net, S.overlap H R q =
      see i (S.model ⊓ H.model) q + q.1.size * R.weight -
        see i ((S.model ⊓ H.model) ⊓ R.model) q := by
  filter_upwards [S.plate_test H, R.spread_test] with q t r
  rw [stamp t, stamp (t.inf r.1), Cut.rk_sup (S.plate H q) _, r.2, overlap, inf_comm]
  abel

end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
