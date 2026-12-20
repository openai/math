module

public import OAI.NumberTheory.BSD.C02.Backup.Web

/-!
# Diagram helpers for the row web

`open scoped OAI.NumberTheory.BSD.C02.RowWeb.Coh` for `web_norm` and `web_diagram`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.RowWeb

variable {I : Type*} {Site : Type} {C : Catalog Site} (W : RowWeb I C)
variable {R S T : Rack C} {A B D : Row I}

lemma ten_assoc_move (x : W R A) (y : W S B) (z : W T D) :
    W.ten (W.ten x y) z =
      W.move (.symm (.assoc R S T)) (Row.prodAssoc A B D).symm (W.ten x (W.ten y z)) := by
  rw [← move_assoc, move_symm_move]

lemma move_ten (e : R.Iso T) (a : A.Iso D) (x : W R A) (y : W S B) :
    W.ten (W.move e a x) y =
      W.move (e.prod (.refl _)) (a.prod (.refl _)) (W.ten x y) := by
  rw [move_prod, move_refl]

lemma ten_move (x : W R A) (e : S.Iso T) (a : B.Iso D) (y : W S B) :
    W.ten x (W.move e a y) =
      W.move (.prod (.refl _) e) (.prod (.refl _) a) (W.ten x y) := by
  rw [move_prod, move_refl]

namespace Coh
variable {W}

lemma closeMove {e f : R.Iso S} {a b : A.Iso B} {x : W R A}
    (h : e = f) (k : a = b) : W.move e a x = W.move f b x := by rw [h, k]

lemma closeRefl {e : R.Iso R} {a : A.Iso A} {x : W R A}
    (h : e = .refl R) (k : a = .refl A) : W.move e a x = x := by rw [h, k, move_refl]

lemma posAdd {α β : Type} {P : α ⊕ β → Prop}
    (h : ∀ i, P (.inl i)) (k : ∀ i, P (.inr i)) : ∀ i, P i := by
  rintro (i|i)
  · exact h i
  · exact k i

lemma posEmpty {P : Empty → Prop} : ∀ i, P i := fun i => i.elim

/-- Rearrange a row-web expression as a single outer move (if not already in normal
form), with tensor right-associated. Expands `pad` and `ltensor`, does not erase zero
leaves. This is `simp only` on a short list and may close the goal. -/
scoped macro "web_norm" : tactic =>
  `(tactic| (try simp only [ltensor, pad, reindex, move_ten, ten_move,
    ten_assoc_move, move_move]))

/-- Try closing an ordered-leaf coherence goal with identical payloads. Normalizes
(as in `web_norm`) then tries to identify outer moves. For racks, splits leg-position
sums and tries `rfl`; remaining goals (if any) can often be closed with `simp`.
For use on goals without metavariables. -/
scoped macro "web_diagram" : tactic =>
  `(tactic|
    web_norm <;>
      ((first | apply closeMove | apply closeRefl | symm; apply closeRefl | rfl) <;>
        first
        | apply Rack.Iso.ext
          repeat' first | apply posAdd | apply posEmpty
          all_goals try (intro; rfl)
        | try rfl))

end Coh

open scoped Coh

lemma move_leftUnit (x : W R A) :
    W.move (.leftUnit R) (Row.unitProd A) (W.ten (W.o 1 1) x) = x := by
  conv_rhs => rw [← W.move_rightUnit x, ← W.move_swap (W.o 1 1) x]
  web_diagram

lemma move_ltensor {B' : Row I}
    (e : R.Iso S) (a : A.Iso D) (b : B.Iso B') (x : W 1 A) (y : W R B) :
    W.move e (a.prod b) (W.ltensor x y) =
      W.ltensor (W.reindex a x) (W.move e b y) := by
  web_diagram

lemma ltensor_assoc (x : W 1 A) (y : W 1 B) (z : W R D) :
    W.reindex (Row.prodAssoc A B D) (W.ltensor (W.ltensor x y) z) =
      W.ltensor x (W.ltensor y z) := by
  web_diagram

lemma ltensor_ten_assoc (x : W 1 A) (y : W R B) (z : W S D) :
    W.reindex (Row.prodAssoc A B D) (W.ten (W.ltensor x y) z) =
      W.ltensor x (W.ten y z) := by
  web_diagram

lemma ltensor_comm (x : W 1 A) (y : W 1 B) :
    W.reindex (Row.prodComm A B) (W.ltensor x y) = W.ltensor y x := by
  unfold ltensor
  rw [← move_swap W x y]
  web_diagram

lemma ltensor_unit (x : W 1 A) :
    W.reindex (Row.prodUnit A) (W.ltensor x (W.o 1 1)) = x := by
  conv_rhs => rw [← W.move_rightUnit x]
  web_diagram

lemma unit_ltensor (x : W R A) :
    W.reindex (Row.unitProd A) (W.ltensor (W.o 1 1) x) = x := by
  conv_rhs => rw [← W.move_leftUnit x]
  web_diagram

lemma pad_one (x : W 1 A) : W.pad 1 x = x := by
  conv_rhs => rw [← W.move_rightUnit x]
  web_diagram

lemma pad_ltensor (R : Rack C) (x : W 1 A) (y : W 1 B) :
    W.pad R (W.ltensor x y) = W.ltensor x (W.pad R y) := by
  web_diagram

lemma move_pad (e : R.Iso S) (a : A.Iso B) (x : W 1 A) :
    W.move e a (W.pad R x) = W.pad S (W.reindex a x) := by
  unfold pad o
  conv_rhs => rw [← W.move_zero e (.refl 1)]
  web_diagram

lemma pad_left (R : Rack C) (x : W 1 A) :
    W.pad R x = W.move (.rightUnit R) (Row.unitProd A) (W.ten (W.o R 1) x) := by
  rw [← W.move_swap x (W.o R 1)]
  web_diagram

lemma ten_pad_pad (R S : Rack C) (x : W 1 A) (y : W 1 B) :
    W.ten (W.pad R x) (W.pad S y) = W.pad (R*S) (W.ltensor x y) := by
  -- Expose (R,S) spectators as separate zero factors; row shape 1*1 needs moving to 1.
  rw [pad_ltensor]
  have zz : W.o (R*S) 1 =
      W.reindex (Row.prodUnit 1) (W.ten (W.o R 1) (W.o S 1)) := by
    unfold reindex o; rw [ten_zero, move_zero]
  conv_rhs =>
    unfold pad
    rw [zz, ten_move, ← move_assoc, ← W.move_swap (W.o R 1) y]
  web_diagram

end OAI.NumberTheory.BSD.C02.RowWeb
