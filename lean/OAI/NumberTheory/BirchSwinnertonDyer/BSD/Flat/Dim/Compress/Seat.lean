module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Layout
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-!
# Seats for small fibers

For a map f of finite types with bounded fiber size, assign each input
a seat in a capacity k; injective on fibers. Use a deterministic rule:
sort all inputs by (output, input), use index modulo k.

Lift to maps equivariant under lane translations: apply on row spaces.
Then seat assignment is invariant under translation as required for
public layout readability.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

namespace Seat

variable {X Y : Type} [Finite X] [Finite Y]

def number (x : X) : ℕ := by
  letI := Fintype.ofFinite X
  exact (Fintype.equivFin X x).val

theorem number_inj : Function.Injective (number (X:=X)) := by
  let := Fintype.ofFinite X
  exact fun _ _ h => (Fintype.equivFin X).injective (Fin.ext h)

theorem number_lt (x : X) : number x < Nat.card X := by
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.equivFin X x).isLt

variable (f : X → Y)

def before (x y : X) : Prop :=
  number (f x) < number (f y) ∨ number (f x) = number (f y) ∧ number x < number y

def Increasing (g : Fin (Nat.card X) → X) : Prop :=
  ∀ ⦃i j⦄, i < j → before f (g i) (g j)

@[instance_reducible] private def order : LinearOrder X :=
  LinearOrder.lift' (fun x => toLex (number (f x), number x)) (fun _ _ h =>
    number_inj (congrArg (fun p => (ofLex p).2) h))

private theorem before_iff (x y : X) :
    letI := order f; before f x y ↔ x < y :=
  (Prod.Lex.lt_iff (x := toLex (number (f x), number x))
    (y := toLex (number (f y), number y))).symm

theorem exists_sort : ∃ e : Fin (Nat.card X) ≃ X, Increasing f e := by
  let := Fintype.ofFinite X
  let := order f
  let e := Fintype.orderIsoFinOfCardEq X Nat.card_eq_fintype_card.symm
  exact ⟨e.toEquiv, fun _ _ h => (before_iff ..).mpr (e.strictMono h)⟩

def sort := (exists_sort f).choose

theorem sorted : Increasing f (sort f) := (exists_sort f).choose_spec

theorem unique {g} (hg : Increasing f g) : g = sort f := by
  let := order f
  have hs : StrictMono (sort f) := fun _ _ h => (before_iff ..).mp (sorted _ h)
  have m : StrictMono (fun i => (sort f).symm (g i)) := by
    intro i j hij
    rw [← hs.lt_iff_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (before_iff ..).mp (hg hij)
  funext i
  exact (sort f).symm_apply_eq.mp (le_antisymm (m.le_id i) (m.id_le i))

private theorem chain {α : Type} [LinearOrder α] {n : ℕ} {g : Fin n → α}
    (h : ∀ i j, i.1+1=j.1 → g i < g j) : StrictMono g := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr (fun i => h _ _ rfl)

/-- Local condition for verifying an ordering. -/
theorem next_iff (g : Fin (Nat.card X) → X) :
    (∀ i j, i.1+1=j.1 → before f (g i) (g j)) ↔ g = sort f := by
  let := order f
  simp_rw [before_iff]
  constructor
  · intro h
    exact unique _ (fun _ _ hij => (before_iff ..).mpr (chain h hij))
  · rintro rfl i j h
    exact (before_iff ..).mp (sorted _ (by omega))

theorem number_monotone : Monotone (fun i => number (f (sort f i))) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (sorted f h).elim le_of_lt fun e => e.1.le

variable (k : ℕ)/- capacity k+1 -/

def slot (x : X) : Fin (k+1) :=
  ⟨((sort f).symm x).1 % (k+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem span {i j : Fin (Nat.card X)} (h : f (sort f i) = f (sort f j)) :
    j.1 + 1 - i.1 ≤ Nat.card {x // f x = f (sort f i)} := by
  let p (t : Fin (j.1 + 1 - i.1)) : Fin (Nat.card X) := ⟨i.1+t.1,by omega⟩
  have hp (t) : f (sort f (p t)) = f (sort f i) := by
    apply number_inj
    apply le_antisymm
    · rw [h]
      exact number_monotone f (by simp only [Fin.le_def,p]; omega)
    · exact number_monotone f (Nat.le_add_right ..)
  rw [← Nat.card_fin (j.1+1-i.1)]
  refine Nat.card_le_card_of_injective (fun t => ⟨_,hp t⟩) (fun s t h => ?_)
  have := (sort f).injective (congrArg Subtype.val h)
  simpa [p,Fin.ext_iff] using this

theorem slot_inj (h : ∀ y, Nat.card {x // f x = y} ≤ k+1)
    (x x' : X) (he : f x = f x') (hs : slot f k x = slot f k x') : x = x' := by
  obtain ⟨i,rfl⟩ := (sort f).surjective x
  obtain ⟨j,rfl⟩ := (sort f).surjective x'
  have hm : Nat.ModEq (k+1) i.val j.val := by simpa [Nat.ModEq,slot] using hs
  congr 1
  apply Fin.ext
  apply hm.eq_of_abs_lt
  have := (span f he).trans (h _)
  have := (span f he.symm).trans (h _)
  rw [abs_lt]; omega

end Seat
namespace Seat
open Rows

variable {X Y : Type}
variable (L : Type) [Rows L X] [Rows L Y] [AddGroup L]
variable [Finite (Row L X)] [Finite (Row L Y)]

def pos (k : ℕ) (f : X → Y) (x : X) : Fin (k+1) × Y :=
  (slot (rowMap L f) k (row L x), f x)

variable {L} {f : X → Y}

theorem pos_shift (hf : ShiftEq L f) (k : ℕ) : ShiftEq L (pos L k f) :=
  fun x u => Prod.ext (by simp [pos,shift_prod]) (hf x u)

theorem pos_inj (hf : ShiftEq L f) {k : ℕ}
    (h : ∀ y, Nat.card {x // f x = y} ≤ k+1) : Function.Injective (pos L k f) := by
  intro x y he
  obtain ⟨hs,ho⟩ := Prod.mk.inj he
  have hr := slot_inj (rowMap L f) k ?_ _ _ (by rw [rowMap_row hf, rowMap_row hf, ho]) hs
  · calc
      x = preimage f (row L x) (f x) := (preimage_apply hf _).symm
      _ = y := by rw [hr,ho,preimage_apply hf]
  · intro r
    have := h (pair r 0)
    rw [Nat.card_congr (fiberEquiv hf _), row_pair] at this
    exact this

end Seat

/-! ## Part slots -/

variable {q : ℕ} {S : Shape q} {m : Motif}
namespace Frame
variable (f : Frame m S)

abbrev Part := S.Cell ⊕ f.Role
def peers : ℕ := (Fintype.card m.D + Fintype.card m.P) * f.crowd

/-- Slot type for workshop parts. -/
abbrev Seat := Fin (f.peers+1)
end Frame

namespace Routing
open Rows

local instance {L X : Type} [Rows L X] [Nonempty L] [Finite X] : Finite (Row L X) :=
  Finite.of_surjective (row L) (fun r => ⟨pair r (Classical.ofNonempty : L), row_pair ..⟩)

variable {f : Frame m S} (r : Routing f)

def wherePart : f.Part → f.dst.Cell := Sum.elim r.move r.loc
def pos : f.Part → f.Seat × f.dst.Cell := Seat.pos (Binary q) f.peers r.wherePart

lemma wherePart_shift : ShiftEq (Binary q) r.wherePart := by
  rintro (v|u)
  · exact r.move_shift v
  · exact r.loc_shift u

lemma pos_shift : ShiftEq (Binary q) r.pos := Seat.pos_shift r.wherePart_shift _

variable {g : Grid S} (l : Layout f g)

theorem pos_inj (b : Bool) : Function.Injective (l.rt b).pos := by
  refine Seat.pos_inj (l.rt b).wherePart_shift fun v => ?_
  refine le_trans ?_ (Nat.le_add_right ..)
  rw [Frame.peers, add_mul]
  refine le_trans ?_ (Nat.add_le_add (l.move_fiber_card b v)
    (Layout.loc_family_card (l.rt b) id v))
  rw [← Nat.card_sum]
  refine Nat.card_le_card_of_surjective
    (Sum.elim (fun x => ⟨.inl x.val,x.prop⟩) (fun x => ⟨.inr x.val,x.prop⟩)) ?_
  rintro ⟨x|x,h⟩
  · exact ⟨.inl ⟨x,h⟩,rfl⟩
  · exact ⟨.inr ⟨x,h⟩,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Routing
