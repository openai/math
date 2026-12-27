module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.GridOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Device

/-!
# More addressing operations

Sparse injection inverse lookup and row lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

namespace Rows
variable {L X Y : Type} [AddGroup L] [Rows L X] [Rows L Y]
variable (L) (f : X → Y)

def backRow := find? (rowMap L f)
def backDispl (s : Row L Y) := -(backRow L f s).elim 0 (displ L f)

variable {L f} (hf : Function.Injective f) (sh : ShiftEq L f)
include hf sh

lemma rowMap_inj : Function.Injective (rowMap L f) := by
  intro r s h
  let y := f (pair s 0)
  exact (row_preimage ..).symm.trans
    ((congrArg (row L) (hf (apply_preimage sh r y h))).trans (row_pair ..))

lemma backRow_iff (s : Row L Y) (r) :
    backRow L f s = some r ↔ rowMap L f r = s :=
  ⟨find?_eq, by rintro rfl; exact find?_some (rowMap_inj hf sh) r⟩

lemma backRow_pair {s : Row L Y} {r} (h : backRow L f s = some r) (l : L) :
    f (pair r (backDispl L f s + l)) = pair s l := by
  rw [apply_pair sh,(backRow_iff hf sh _ _).mp h,backDispl,h]
  simp


lemma backRow_none {s : Row L Y} (h : backRow L f s = none) (l : L) (x) :
    f x ≠ pair s l := by
  intro he
  have : rowMap L f (row L x) = s := by rw [rowMap_row sh,he,row_pair]
  have := (backRow_iff hf sh _ _).mpr this
  rw [h] at this; contradiction

/-! Padded lookup (when X nonempty). -/

omit hf sh
variable (L f)

def present (y : Y) := (backRow L f (row L y)).isSome

lemma present_shift (y : Y) (u : L) :
    present L f (shift y u) = present L f y := by simp [present]

variable [Nonempty X]

def first (_ : Nonempty X) : Row L X := row L Classical.ofNonempty

def pad (y : Y) : X :=
  pair ((backRow L f (row L y)).getD (first L inferInstance))
    (backDispl L f (row L y) + lane L y)

lemma pad_shift : ShiftEq L (pad L f) := by
  intro y u; unfold pad
  rw [shift_pair,row_shift,lane_shift,add_assoc]

variable {L f}
include hf sh

lemma pad_spec (y : Y) (h : present L f y) :
    f (pad L f y) = y := by
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
  rw [pad, hr, Option.getD_some, backRow_pair hf sh hr, pair_eq]

omit [Nonempty X] in
lemma absent_spec (y : Y) (h : ¬ present L f y) (x) : f x ≠ y := by
  have hn : backRow L f (row L y) = none := by simpa [present] using h
  simpa only [pair_eq] using backRow_none hf sh hn (lane L y) x

end Rows


open Rows RowAPI
namespace Source
variable {b : Board} {Ω : Type} {s : Source b Ω} {t u : ℕ}
variable {L X Y : Type} [AddGroup L] [Rows L X] [Rows L Y]
variable [Finite X] [Finite Y]
variable {f : Ω → X → Y} (hf : s.Got t (fun ω => RowAPI.rows L (f ω)))
  (inj : ∀ ω, Function.Injective (f ω)) (sh : ∀ ω, ShiftEq L (f ω))

include hf inj sh

lemma Got.backRow
    (sX : Nat.card (Row L X) ≤ b.W 16510 := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.W 16510 := by board_size) :
    s.Reg (t+12) (fun ω => backRow L (f ω)) := by
  refine ((hf.reps.rows.map some).inverse_partial _ ?_).up
  intro ω i y
  rw [Option.some.injEq]
  exact (backRow_iff (inj ω) (sh ω) y i).symm

lemma Got.backDispl [Finite L]
    (sX : Nat.card (Row L X) ≤ b.W 16510 := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.W 16510 := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Reg (t+16) (fun ω => backDispl L (f ω)) :=
  (((hf.reps.lanes.orElse 0).gather (hf.backRow inj sh)).map (-·)).up


variable {I : Type} [Finite I] {y : Ω → I → Y}

lemma Adr.present (hy : s.Adr L u y)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.W 16510 := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.W 16510 := by board_size) :
    s.Got (max t u + 16) (fun ω i => present L (f ω) (y ω i)) :=
  (((hf.backRow inj sh).gather hy.rows).test Option.isSome).up

lemma Adr.pad [Nonempty X] [Finite L] (hy : s.Adr L u y)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.W 16510 := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.W 16510 := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Adr L (max t u + 24) (fun ω i => pad L (f ω) (y ω i)) := by
  have r := ((hf.backRow inj sh).gather hy.rows).map (fun o => o.getD (Rows.first L inferInstance))
  have d := (hf.backDispl inj sh).gather hy.rows
  exact (r.addrPair ((d.pair hy.lanes).map (fun p => p.1 + p.2))).up

end Source


namespace Rows
variable {L X : Type}

lemma card_nat (L X : Type) [Rows L X] :
    Nat.card X = Nat.card (Row L X) * Nat.card L :=
  (Nat.card_congr (split L)).trans (Nat.card_prod ..)

section
variable (L) [Rows L X] [Fintype L] [Fintype X] [Fintype (Row L X)]

lemma prod_pair {M : Type} [CommMonoid M] (f : X → M) :
    ∏ r : Row L X, ∏ l, f (pair r l) = ∏ x, f x := by
  have := Equiv.prod_comp (split L).symm f
  rw [Fintype.prod_prod_type] at this
  exact this

lemma sum_pair {M : Type} [AddCommMonoid M] (f : X → M) :
    ∑ r : Row L X, ∑ l, f (pair r l) = ∑ x, f x := by
  have := Equiv.sum_comp (split L).symm f
  rw [Fintype.sum_prod_type] at this
  exact this

end
end Rows

/-! ## Embeddings -/

variable {I J : Type}

lemma embed [Finite I] [Finite J] (h : Nat.card I ≤ Nat.card J) :
    Nonempty (I ↪ J) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Nat.card_eq_fintype_card] using h

lemma card_option (I : Type) [Finite I] : Nat.card (Option I) = Nat.card I + 1 := by
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
