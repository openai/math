module

public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Optic.Comparison
import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Optic.Probe

/-!
# Sweeping the comparison

Let `x` be the cut evaluation at P of a straight family, with q fresh.
Then the amplified optic can only compare from a cut `t` also away from q,
to a cut `y` coming from the straight lattice, if `[x:y] ≤ [x:t]`.

We sweep out `x` by probes and compare the increment in the seam.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open Section Square ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {S : Space} {B : Surface G} {F : Fam B.D} [Scene F] {A : Slots G ι S}
  {i : Bool} {q : Chart G ι} {r : Room A i q} {V : Viewer A F} {J : Set F}

variable {x y t : Cut S}

namespace Room

variable (r)

/-- Part of `x` under a probe slot on q. -/
private def piece (x : Cut S) (Y : MP G ι) :=
  x ⊓ amp r.I (A.slot q Y)

private theorem seen_piece (H : Straight V i J) (hx : Seen V J r.P x) (Y) :
    Seen V J r.P (r.piece x Y) := by
  refine Seen.inf H hx ?_
  rw [← r.box]
  exact Seen.of_amp H (r.passive_q Y).has (r.seams.mobile.apart_slot r.p_q Y)

private theorem piece_sup (hx : Seen V J r.P x) (dx : Apart x q) (Y Z) :
    r.piece x (Y ⊔ Z) = r.piece x Y ⊔ r.piece x Z := by
  rw [piece, r.seams.mds.slot_sup]
  exact (r.passive_q Y).inter_sup (r.passive_q Z) (r.seen_has hx)
    (r.seams.mobile.apart_slot dx _) (r.seams.mobile.apart_slot dx _)

end Room

namespace Optic

variable (o : Optic r) (k : ZIdx)

/-- Uncovered part of `x` in the seam, modulo the second gauge. -/
private def uncovered (x y : Cut S) : ℝ :=
  (x ⊓ o.D k).gap (y ⊔ o.M k)

private theorem upper (hx : r.I.Has x) (ht : r.I.Has t)
    (dx : Apart x q) (dt : Apart t q) (y) :
    o.uncovered k x y ≤ x.gap t * zMass k + spill (o.D k) (o.L k) (o.M k) t y := by
  have f := o.passive_left k
  have size := (f.trace ht (o.d_left dt k)).sup_gap
    (f.trace (hx.sup ht) (o.d_left (dx.symm.supK dt.symm).symm k))
  rw [o.rk_left, sub_sub_cancel] at size
  rw [← size]
  exact sweep_upper ..

private theorem sub {X Y} (m : o.Match k X Y) (x) :
    r.piece x Y ⊓ r.P.slot A (!i) X ≤ x ⊓ o.D k := by
  rw [r.slot_v, Room.piece, inf_assoc, ← (r.passive_q Y).map_inf (r.passive_p X)]
  exact inf_le_inf le_rfl (amp_mono r.I ((inf_comm ..).le.trans m.slot_le))

variable [Infinite ι] [T2Space G]

private theorem decrement (H : Straight V i J) {X Y} (m : o.Match k X Y)
    (hx : Seen V J r.P x) (hy : Seen V J r.P y) :
    (r.piece x Y).gap y * o.length k ≤
      o.uncovered k x y - o.uncovered k x (y ⊔ r.piece x Y) := by
  rw [← m.width, ← r.strip H (r.seen_piece H hx Y) hy m.le m.sum, ← M_eq]
  exact sweep_step inf_le_left (o.sub k m x)

private theorem lower (H : Straight V i J) (hx : Seen V J r.P x)
    (hy : Seen V J r.P y) (dx : Apart x q) :
    x.gap y * o.length k ≤ o.uncovered k x y := by
  let cost (u : Cut S) := u.rk * o.length k + o.uncovered k x u
  let R (Y) := ∀ u, Seen V J r.P u → cost (u ⊔ r.piece x Y) ≤ cost u
  have iff (u z) :
      cost (u ⊔ z) ≤ cost u ↔ z.gap u * o.length k ≤
        o.uncovered k x u - o.uncovered k x (u ⊔ z) := by
    dsimp only [cost]
    rw [Cut.gap_eq, sup_comm z u, sub_mul, sub_le_iff_le_add, sub_add_eq_add_sub,
      le_sub_iff_add_le, add_comm (o.uncovered k x u)]
  have probe (X Y) (m : o.Match k X Y) : R Y :=
    fun _ hu => (iff ..).mpr (o.decrement k H m hx hu)
  have add (Y Z) (a : R Y) (b : R Z) : R (Y ⊔ Z) := by
    intro u hu
    rw [r.piece_sup hx dx, ← sup_assoc]
    exact (b _ (Seen.sup H hu (r.seen_piece H hx Y))).trans (a u hu)
  obtain ⟨Z, pass, full⟩ := o.span k R add probe
  have c := pass y hy
  rw [Room.piece, full, amp_unit, inf_of_le_left (r.seen_has hx).2] at c
  exact ((iff ..).mp c).trans (sub_le_self _ (Cut.gap_nonneg ..))

variable {o}

/-- Comparing toward a straight slot cannot worsen forward gap from
a straight test away from the second chart. -/
public theorem contraction (H : Straight V i J) (hx : Seen V J r.P x)
    (ht : r.I.Has t) (hy : Seen V J r.P y)
    (dx : Apart x q) (dt : Apart t q) (cmp : o.Compares t y) :
    x.gap y ≤ x.gap t :=
  Negligible.compare cmp o.lim_length (fun k =>
    (o.lower k H hx hy dx).trans (o.upper k (r.seen_has hx) ht dx dt y))

end Optic

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
