module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Layout

/-!
# Grid sizes at planner scale

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open Rows
variable {q : ℕ}


/-- Rows finite if lanes inhabited and positions finite. -/
instance {L X : Type} [Rows L X] [Nonempty L] [Finite X] :
    Finite (Row L X) := by
  refine Finite.of_surjective (row L) (fun r => ?_)
  exact ⟨pair r (Classical.ofNonempty : L), row_pair ..⟩

def rowCount (S : Shape q) := Nat.card (Row (Binary q) S.Arc)

theorem rowCount_mul (S : Shape q) : rowCount S * 2^q = S.a := by
  let := Fintype.ofFinite (Row (Binary q) S.Arc)
  unfold rowCount Shape.a
  rw [Nat.card_eq_fintype_card, ← Binary.card, ← card_split]

theorem rowCount_eq (S : Shape q) :
    rowCount S = S.d * (Fintype.card S.B * 2^S.h) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^q by exact Nat.pow_pos (by decide))
  rw [rowCount_mul, S.a_eq, S.n_eq, Nat.mul_assoc, Nat.mul_assoc]

theorem rowCount_pos (S : Shape q) : 0 < rowCount S := by
  rw [rowCount_eq]
  exact Nat.mul_pos S.dpos (Nat.mul_pos Fintype.card_pos (Nat.pow_pos (by decide)))

theorem cell_rows_le (S : Shape q) : Nat.card (Row (Binary q) S.Cell) ≤ rowCount S := by
  change _ ≤ Nat.card (Fin S.d × Row (Binary q) S.Cell)
  rw [Nat.card_prod, Nat.card_fin]
  exact Nat.le_mul_of_pos_left _ S.dpos

theorem base_card_le (S : Shape q) : Nat.card S.B ≤ rowCount S := by
  rw [rowCount_eq, Nat.card_eq_fintype_card]
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < 2 by decide)))
    (Nat.le_mul_of_pos_left _ S.dpos)


/-- Input grid-size promise at a planner scale, used by layout providers.
Simple card bounds, suited to `board_size`.

* Degree `d` is a constant; providers can additionally require
  `b.H` larger than any fixed cap.
* `S.h` can be assumed large enough depending on fixed needs.
* In use: high lane count ≤ h^.04, low lane count Q / h^.25;
  base vertex count ≤ S/Q times polynomial in h (S network size parameter).
-/
structure Small (b : Board) (S : Shape q) : Prop where
  degree : S.d ≤ b.H
  high : Nat.card (Binary S.h) ≤ b.H
  low : Nat.card (Binary q) ≤ b.K
  base : Nat.card S.B ≤ b.M

namespace Small
variable {b : Board} {S : Shape q} (h : Small b S)
include h

lemma row_arc : rowCount S ≤ b.W 16386 := by
  rcases h with ⟨_,_,_,_⟩
  unfold rowCount
  board_size

lemma row_cell : Nat.card (Row (Binary q) S.Cell) ≤ b.L := by
  rcases h with ⟨_,_,_,_⟩
  board_size

lemma lowNat : q ≤ b.H := by
  have hh : 2^q ≤ b.K := by
    simpa [Nat.card_eq_fintype_card, Binary.card] using h.low
  exact le_of_not_gt fun hq =>
    not_lt.mpr (hh.trans (by board_size : b.K ≤ b.L))
      (b.bits.trans_le (Nat.pow_le_pow_right (by decide) hq.le))

lemma highNat : S.h ≤ b.H := by
  have hh : 2^S.h ≤ b.H := by
    simpa [Nat.card_eq_fintype_card, Binary.card] using h.high
  exact le_trans (Nat.lt_two_pow_self.le) hh

end Small

/-- Geometry bounds on a frame provided at cap C. -/
structure FitsFrame {m : Motif} {S : Shape q} (C d : ℕ) (f : Frame m S) : Prop where
  degree : f.dst.d = d
  high_le : f.dst.h ≤ S.h
  high_ge : S.h ≤ f.dst.h + C
  arcs : f.dst.a ≤ C * S.a
  crowd : f.crowd ≤ C

/-- Probe packet bounds. We can also use no probes. -/
structure FitsProbe {S : Shape q} (C : ℕ) (p : Probe S) : Prop where
  count : p.count ≤ C
  size : Nat.card p.I ≤ C * (q + S.h + 1) * rowCount S

namespace FitsFrame
variable {m : Motif} {S : Shape q} {C d : ℕ} {f : Frame m S}
variable (h : FitsFrame C d f)
include h

theorem rows : rowCount f.dst ≤ C * rowCount S :=
  Nat.le_of_mul_le_mul_right
    (by rw [rowCount_mul, Nat.mul_assoc, rowCount_mul]; exact h.arcs)
    (show 0 < 2^q from Nat.pow_pos (by decide))

theorem high {b : Board} (hs : Small b S) :
    Nat.card (Binary f.dst.h) ≤ b.H :=
  le_trans (show _ ≤ Nat.card (Binary S.h) by
    simpa [Nat.card_eq_fintype_card, Binary.card] using
      (Nat.pow_le_pow_right (show 0 < 2 by decide) h.high_le)) hs.high

theorem base {b : Board} (hs : Small b S) (hc : C ≤ b.H) :
    Nat.card f.dst.B ≤ b.W 16387 := by
  have := hs.row_arc
  exact (base_card_le _).trans (h.rows.trans (by board_size))

end FitsFrame

theorem FitsProbe.light {S : Shape q} {C : ℕ} {p : Probe S} (h : FitsProbe C p)
    {b : Board} (hs : Small b S) (hc : C ≤ b.H) : Nat.card p.I ≤ b.W 16390 := by
  have := hs.row_arc
  have := hs.lowNat
  have := hs.highNat
  exact h.size.trans (by board_size)

theorem FitsProbe.none (C : ℕ) (S : Shape q) : FitsProbe C (Probe.none S) := by
  constructor
  · exact Nat.zero_le _
  · change Nat.card Empty ≤ _
    simp

theorem Layout.card_rows {S : Shape q} {m : Motif} {f : Frame m S}
    {g : Grid S} (L : Layout f g) :
    Nat.card f.O ≤ 2 * rowCount S := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2^q from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc, rowCount_mul]
  simpa [Frame.Occ, Nat.card_eq_fintype_card, Binary.card] using L.card_occ_le

theorem Layout.small_rows {S : Shape q} {m : Motif} {f : Frame m S}
    {g : Grid S} (L : Layout f g) {b : Board} (hs : Small b S) :
    Nat.card f.O ≤ b.W 16387 := by
  have := hs.row_arc
  exact L.card_rows.trans (by board_size)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
