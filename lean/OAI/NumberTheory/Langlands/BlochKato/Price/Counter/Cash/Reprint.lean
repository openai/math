module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Deck
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Stripe

/-!
# Reprinting scalar supplies

Import ordinary arrays into a pre-room; preserves operations up to
reversible simultaneous supply. Thus we can reprint scalar supplies
here.
-/

@[expose] public section

noncomputable section

/-!
## Importing ordinary scalar arrays
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
variable (D : Pre (o k) k s)

open Sheet
namespace Cash

def out (m : Mark s) : Mark I :=
  Finsupp.embDomain (Function.Embedding.subtype (· ∈ s)) m

lemma out_val (m : Mark s) (i : s) : out m i = m i := by
  let e := Function.Embedding.subtype (· ∈ s)
  change Finsupp.embDomain e m (e i) = _
  simp

def print : Sheet k s →ₗ[k] D.V :=
  Finsupp.linearCombination k fun m => D.mark (out m)

variable [Fintype s]

def arm (m : Mark s) (i : s) := (D.frame i).c (m i)

lemma print_cell (m : Mark s) :
    print D (cell m) = D.op Finset.univ (arm D m) D.u := by
  rw [print, on_cell, D.mark_univ]
  have e : D.col (out m) = arm D m := by
    funext i
    exact congrArg _ (out_val m i)
  rw [e]

lemma print_mark (m : Mark I) :
    print D ((model k s).mark m) = D.mark m := by
  rw [model_mark, print_cell, D.mark_univ]
  rfl

lemma print_piece (i : s) (j l : ℕ) (m : Mark s) :
    print D (turn i (Mat.piece j l) (cell m)) =
      D.act i ((D.frame i).c j * (D.frame i).r l) (print D (cell m)) := by
  rw [turn_cell, Mat.piece_cell, print_cell]
  rw [← Finset.insert_erase (Finset.mem_univ i), D.op_insert (Finset.notMem_erase _ _),
    Module.End.mul_apply, D.act_act, mul_assoc]
  unfold arm
  rw [Frame.rc]
  split
  · rw [strip_cell, print_cell, Frame.ce]
    rw [← Finset.insert_erase (Finset.mem_univ i)] -- also RHS erase!
    rw [D.op_insert (Finset.notMem_erase _ _), Module.End.mul_apply,
      Finset.erase_insert (Finset.notMem_erase _ _)]
    have e : D.op (Finset.univ.erase i) (arm D (m.update i j)) =
        D.op (Finset.univ.erase i) (arm D m) :=
      D.op_congr fun r hr => by simp [arm, (Finset.mem_erase.mp hr).1]
    rw [e]
    simp [arm]
    rfl
  · simp

lemma print_turn (i : s) (a) :
    ∃ b, ∀ x, print D (turn i a x) = D.act i b (print D x) := by
  induction a using Mat.induction with
  | zero => exact ⟨0, by simp⟩
  | add a c ha hc =>
    obtain ⟨b, h⟩ := ha
    obtain ⟨d, k⟩ := hc
    exact ⟨b+d, by simp [h, k]⟩
  | smul r a ha =>
    obtain ⟨b, h⟩ := ha
    exact ⟨r • b, by simp [h]⟩
  | unit j l =>
    let b := (D.frame i).c j * (D.frame i).r l
    have e : (print D).comp (turn i (Mat.piece j l)) = (D.act i b).comp (print D) :=
      cells_ext (print_piece D i j l)
    exact ⟨b, fun x => DFunLike.congr_fun e x⟩

local notation "C" => model k s

lemma print_gives {α : Type} {x y : α → Sheet k s}
    (h : (C).Gives s x y) :
    D.Gives s (fun j => print D (x j)) (fun j => print D (y j)) := by
  obtain ⟨p, hp, a, e⟩ := h
  choose b hb using fun i => print_turn D i (a i)
  have nat q u : D.op q b (print D u) = print D ((C).op q a u) := by
    induction q using Finset.induction_on with
    | empty => simp
    | @insert i q hi ih =>
      rw [D.op_insert hi, (C).op_insert hi, Module.End.mul_apply, ih]
      exact (hb i _).symm
  exact ⟨p, hp, b, fun j => by rw [nat, e]⟩

omit [Fintype s] in
lemma print_cross {α : Type} (x y : α → Sheet k s) :
    D.note (fun i => print D (cross (x i) (y i))) =
      D.note (fun i => print D (x i)) * D.note (fun i => print D (y i)) := by
  have cells :
      D.note (fun i : Mark s × Mark s => print D (cross (cell i.1) (cell i.2))) =
      D.note (fun i => D.t (print D (cell i.1)) (print D (cell i.2))) := by
    simp only [cross_cell, print, on_cell, D.note_t]
    rw [← D.note_mark_zip]
    apply D.note_mark_eq
    intro r i j
    simp only [Mark.zip_apply]
    rw [out_val, out_val, out_val, out_val, out_val, out_val, zip_apply, zip_apply]
  rw [← D.note_t]
  apply Pre.note_lin cells
  intro _ _ _ f g e i
  rw [← cells_sum (x i), ← cells_sum (y i)]
  have cells' (m n) : f (print D (cross (cell m) (cell n))) =
      g (D.t (print D (cell m)) (print D (cell n))) := e (m, n)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, cells']

end Cash

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

/-!
## Reprinting deliveries
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}

open Sheet
namespace Cash

local notation "P" => (p : Set I)
local notation "C" => model k P

variable (D : Pre (o k) k (p : Set I))

lemma print_col (Q : Pencil k I) (j) : print D (col (C) Q j) = col D Q j := by
  simp only [col, Finsupp.sum, map_sum, map_smul, print_mark]

lemma print_rows {α : Type} (Q : Pencil k I) (x) (n) (f : α → Jobs n) :
    D.note (fun j => print D (Counter.rows (C) Q x n (f j))) =
      D.note (fun j => Counter.rows D Q (print D x) n (f j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change D.note (fun j => print D
      (cross (col (C) Q (f j 0)) (Counter.rows (C) Q x n (Fin.tail (f j))))) =
      D.note (fun j => D.t _ _)
    rw [print_cross, ih (fun j => Fin.tail (f j)), D.note_t]
    simp only [print_col]
    rfl

lemma print_match {t : Test k I} {n x y}
    (h : Match (C) t n ((C).bill x) ((C).bill y)) :
    Match D t n (D.bill (print D x)) (D.bill (print D y)) := by
  rw [match_bill] at h
  have le := (print_gives D h).note_le
  unfold Match
  rw [print_rows D _ _ n (fun j => j), print_rows D _ _ n (fun j => j)] at le
  rw [deck_rows, deck_rows]
  exact le

lemma print_diag {m} (x : Fin m → k) :
    D.bill (print D (diag p x)) = ∑ i, coin D (x i) := by
  have e : diag p x = ∑ i : Fin m, x i • (C).mark (.tag p i) := by
    simp only [model_mark]
    exact diag_expansion p x
  have eu : D.t (print D (diag p x)) D.u =
      ∑ i : Fin m, D.tag p i (x i • D.u) := by
    rw [e]
    simp only [map_sum, map_smul, print_mark, LinearMap.sum_apply, LinearMap.smul_apply,
      Pre.tag, Pre.label]
  have h := congrArg D.bill eu
  rw [D.bill_t, D.bill_u, mul_one, D.bill_sum_tag rfl _ _ Fin.val_injective.injOn] at h
  exact h

end Cash

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
