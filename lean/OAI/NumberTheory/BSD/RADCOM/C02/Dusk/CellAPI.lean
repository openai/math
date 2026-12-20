module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.DigitAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Rows

/-! # Interface for cell digit demands -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk


open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

open Witt

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Away (U : Set E) : Prop where
  cell : IsCell U
  not_zero : 0 ∉ U

lemma Away.empty : Away (∅ : Set E) := ⟨.empty, by simp⟩

lemma Away.inter {U V : Set E} (h : Away U) (k : IsCell V) : Away (U ∩ V) :=
  ⟨h.cell.inter k, fun h0 => h.not_zero h0.1⟩

lemma Away.half {U : Set E} (h : Away U) (x : E) (b : ℝ) : Away (U ∩ half x b) :=
  ⟨h.cell.inter_half _ _ (by simp [h.not_zero]), fun h0 => h.not_zero h0.1⟩

lemma Away.smul {U : Set E} (h : Away U) {c : ℝ} (hc : 0 < c) : Away (c • U) := by
  refine ⟨h.cell.smul hc, ?_⟩
  simpa only [smul_zero] using (Set.smul_mem_smul_set_iff₀ hc.ne' U 0).not.mpr h.not_zero

end

variable {S : Scene} {p : Nat.Primes} {α D : Type} [AddCommGroup D]

def cellRows (F : Frame S) (x : F.M) (f : α → D) (U : Set F.M) (l : Rows p D) :
    Ledger S p α :=
  stamp S p (F.site x) f +
    (l.map fun r => cell F x (r.1.val ∘ f) r.1.k U r.2).sum


section
variable (F : Frame S) (x : F.M) (f : α → D) (U : Set F.M) (l : Rows p D)

@[simp] lemma cellRows_nil :
    cellRows F x f U ([] : Rows p D) = stamp S p (F.site x) f := by simp [cellRows]

@[simp] lemma cellRows_cons (r) :
    cellRows F x f U (r :: l) = cell F x (r.1.val ∘ f) r.1.k U r.2 + cellRows F x f U l := by
  simp [cellRows, add_left_comm]

variable [Finite α] [Nonempty α]

instance : Token (cellRows F x f U l) := by
  induction l with
  | nil => rw [cellRows_nil]; infer_instance
  | cons r l ih => rw [cellRows_cons]; infer_instance

lemma cellRows_le_iff (z : Ledger S p α) [Token z] :
    cellRows F x f U l ≤ z ↔ stamp S p (F.site x) f ≤ z ∧
      ∀ r ∈ l, cell F x (r.1.val ∘ f) r.1.k U r.2 ≤ z := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [cellRows_cons, List.forall_mem_cons, and_left_comm, ← ih]
    exact ⟨fun h => ⟨(le_add_of_nonneg_right (token_nn _)).trans h,
      (le_add_of_nonneg_left (token_nn _)).trans h⟩,
      fun h => add_le_token h.1 h.2⟩

lemma stamp_le_cellRows :
    stamp S p (F.site x) f ≤ cellRows F x f U l :=
  ((cellRows_le_iff ..).mp le_rfl).1


lemma cell_le_cellRows {l : Rows p D} {r} (hr : r ∈ l) :
    cell F x (r.1.val ∘ f) r.1.k U r.2 ≤ cellRows F x f U l :=
  ((cellRows_le_iff ..).mp le_rfl).2 _ hr


@[simp] lemma cellRows_append (k : Rows p D) :
    cellRows F x f U (l ++ k) = cellRows F x f U l + cellRows F x f U k := by
  simp only [cellRows, List.map_append, List.sum_append]
  rw [add_add_add_comm (stamp ..) _ (stamp ..), token_sq]

end


structure CellLaws (F : Frame S) (p : Nat.Primes)
    (α : Type) [Finite α] [Nonempty α] (U : Set F.M) : Prop where

  pre {β : Type} [Finite β] [Nonempty β] (j : β → α)
      (x : F.M) (f : α → Ainf p) (k a) :
    pre j (cell F x f k U a) = cell F x (f ∘ j) k U a

  const (x : F.M) (c : Ainf p) (k a) :
    cell F x (fun _ : α => c) k U a = 0

  zero (x : F.M) (f : α → Ainf p) (k) :
    cell F x f k U 0 = stamp S p (F.site x) f

  none (x : F.M) (f : α → Ainf p) (a) :
    cell F x f 0 U a = stamp S p (F.site x) f

  empty (x : F.M) (f : α → Ainf p) (k a) (h : U = ∅) :
    cell F x f k U a = stamp S p (F.site x) f

  stamp (x : F.M) (f : α → Ainf p) (k a) :
    stamp S p (F.site x) f ≤ cell F x f k U a


  step (x : F.M) (f : α → Ainf p) {k l : ℕ} (hle : k ≤ l) (a) :
    cell F x f k U a ≤ cell F x f l U a

  mono (x : F.M) (f : α → Ainf p) (k) {a b : ℝ} (hle : a ≤ b⁺) :
    cell F x f k U a ≤ cell F x f k U b

  add (x : F.M) (f g : α → Ainf p) (k a) :
    cell F x (f+g) k U a ≤ cell F x f k U a + cell F x g k U a

  neg (x : F.M) (f : α → Ainf p) (k a) :
    cell F x (-f) k U a = cell F x f k U a

  congr (x : F.M) (f g : α → Ainf p) (k a)
      (he : ∀ i, (p.val : Ainf p) ^ k ∣ g i - f i) :
    cell F x g k U a ≤ cell F x f k U a + Dusk.stamp S p (F.site x) g

  frob (x : F.M) (f : α → Ainf p) (k a) (j : ℤ) :
    cell F x (fun i => W.phi j (f i)) k (scale p j • U) (scale p j * a) =
      cell F x f k U a


  sub (x : F.M) (f : α → Ainf p) (k a) {V} (hV : Away V) (h : U ⊆ V) :
    cell F x f k U a ≤ cell F x f k V a


  cut (x : F.M) (f : α → Ainf p) (k a) {u : F.M} (hu : u ≠ 0) (b : ℝ) :
    cell F x f k U a =
      cell F x f k (U ∩ half u b) a + cell F x f k (U ∩ half (-u) (-b)) a

  move (x y : F.M) (f : α → Ainf p) (k) {a b : ℝ}
      (h : ∀ q ∈ U, b ≤ (a⁺ - ⟪y-x,q⟫)⁺) :
    cell F y f k U b ≤ cell F x f k U a + Dusk.stamp S p (F.site y) f

  pay (x : F.M) (f : α → Ainf p) (k) (a b : ℝ) :
    cell F x f k U a + cell F x f k U b ≤ cell F x f k U a +
      cash (k * (b⁺ - a⁺)⁺ * (Λ _).real U)

  rows (x : F.M) {D : Type} [AddCommGroup D] (f : α → D) (l k : Rows p D) :
    cellRows F x f U l + cellRows F x f U k ≤ cellRows F x f U l +
      cash ((Rows.len (l ++ k) - l.len) * (Λ _).real U)



class CellAPI : Prop where
  laws {S : Scene} {F : Frame S} {p α} [Finite α] [Nonempty α] {U} (h : Away U) :
    CellLaws F p α U

alias Away.laws := CellAPI.laws


class IdentifyAPI : Prop where
  eq {S : Scene} (F : Frame S) {p α} [Finite α] [Nonempty α]
      (x : F.M) (f : α → Ainf p) (k) {U} (h : Away U) (a) :
    digit F x f k (U.indicator (fun _ => a)) = cell F x f k U a

alias digit_cell := IdentifyAPI.eq
