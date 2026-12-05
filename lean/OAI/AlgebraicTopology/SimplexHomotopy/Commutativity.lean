module

public import OAI.AlgebraicTopology.SimplexHomotopy.Group

namespace OAI

@[expose] public section
/-!
# Moves keeping face relations, hence commutativity

Using two rows with equal external context induces simultaneous-right and simultaneous-left
multiplication. Groups reverse as the 3-block offsets increment. When row length ≥4, the high horn
of a 5-vertex corner also proves commutative.
-/
namespace AlgebraicTopology.SimplexHomotopy
open Function Set
noncomputable section
variable {Y : Type} {k : ℕ}
namespace ShellRelation
variable (p : ShellRelation Y k)
section
variable (o : ℕ) (h : o+3 ≤ k)
local notation "F" => p.sum o h
-- operation left at first two of block; involution by counterpart
lemma right (v : ℕ → Y) (a b c f : Y) : p.R (insertBlock v o 3 (tripleValues a b c)) ↔ p.R
    (insertBlock v o 3 (tripleValues a (F b f) (F c f))) := by
 let q := p.FourFaceRelation o v 0 a b c (F b f) (F c f) f; have b : q 2:= p.sum_s o h b f; have c : q 3:= p.sum_s o h c f -- shadows!
 change q 0 ↔ q 1; constructor
 · intro r; apply fourFace_missing p o h v 0 (by decide) _ _ _ _ _ _ 1 (by decide); intro j t p; interval_cases j <;> first | assumption | contradiction
 intro l; apply fourFace_missing p o h v 0 (by decide) _ _ _ _ _ _ 0 (by decide); intro j t p; interval_cases j <;> first | assumption | contradiction
lemma left (v : ℕ → Y) (a b c f : Y) : p.R (insertBlock v o 3 (tripleValues a b c)) ↔ p.R
    (insertBlock v o 3 (tripleValues (F f a) (F f b) c)) := by
 let q := p.FourFaceRelation o v 2 f (F f a) a (F f b) b c; have k : q 0 := p.sum_s o h f a; have l : q 1 := p.sum_s o h f b; change q 3 ↔ q 2; constructor
 · intro r; apply fourFace_missing p o h v 2 (by decide) _ _ _ _ _ _ 2 (by decide); intro j t p; interval_cases j <;> first | assumption| contradiction
 intro r; apply fourFace_missing p o h v 2 (by decide) _ _ _ _ _ _ 3 (by decide); intro j t p; interval_cases j <;> first| assumption| contradiction
-- shifted origin in triangle. rewrite using `join moves for two` directly on update pair.
def pairValues (x y : Y) (i : ℕ) : Y := if i = 0 then x else y
lemma into_left' (v : ℕ → Y) (x y : Y) : insertBlock v o 3
    (tripleValues x y (v (o+2))) = insertBlock v o 2 (pairValues x y) := by
 funext i; unfold insertBlock tripleValues pairValues; split_ifs <;> (try rfl) <;> unfold InBlock at * <;> first| omega|congr 1; omega
lemma into_right' (v : ℕ → Y) (x y : Y) : insertBlock v o 3
    (tripleValues (v o) x y) = insertBlock v (o+1) 2 (pairValues x y) := by
 funext i; unfold insertBlock tripleValues pairValues; split_ifs <;> (try rfl) <;> unfold InBlock at * <;> first | omega|congr 1; omega
lemma left_translation_iff (v : ℕ → Y) (x y a : Y) : p.R
    (insertBlock v o 2 (pairValues x y)) ↔ p.R
    (insertBlock v o 2 (pairValues (F a x) (F a y))) := by rw [← into_left',← into_left']; exact p.left o h v _ _ _ a
lemma right_translation_iff (v : ℕ → Y) (x y a : Y) : p.R
    (insertBlock v (o+1) 2 (pairValues x y)) ↔ p.R
    (insertBlock v (o+1) 2 (pairValues (F x a) (F y a))) := by rw [← into_right' o, ← into_right' o]; exact p.right o h v _ _ _ _
lemma sum_eq_next_reversed (k : o+1+3 ≤ k) (x y : Y) : F x y = p.sum (o+1) k y x := by
 -- multiply right-most entries of trip at this o by op_(o+1) left. start Trip_i(x,x,0)
 let v := update p.zero o x; have a : x = x := rfl; let d := p.sum (o+1) k y x; have e (u z) : insertBlock v o 3 (tripleValues (v o) u z) = p.tripleBlock o x u z := by
    rw [show v o = x from Function.update_self ..]; funext i; by_cases t : InBlock o 3 i; rw [tripleBlock, into_e t, into_e t]; rw [tripleBlock, insertBlock_of_notMem t, insertBlock_of_notMem t]; have h : i ≠ o := by rintro rfl; apply t; exact ⟨le_rfl, by omega⟩
    exact Function.update_of_ne h ..
 apply (p.triple_iff_sum_eq o h x d y).1; unfold TripleRelation; rw [← e d y, into_right' o]; let k' := p.left_translation_iff (o+1) k v x p.z y; rw [p.u_right _ k] at k'; apply k'.1; rw [← into_right' o, e]; exact (p.triple_iff_sum_eq o h _ _ _).2 (p.u_right o h x)
end
section
variable (h : 0+3 ≤ k) (v : 4 ≤ k)
-- want quadruple law. shifts noncomm for pair-last using circle once.
local infixl:66 "◇₁" => p.sum 0 h -- h vars
-- quad extended
def fourValues (x y z w : Y) (i : ℕ) :=
    if i = 0 then x else if i = 1 then y else if i = 2 then z else w
def fourBlock (x y z w : Y) := insertBlock p.zero 0 4 (fourValues x y z w)
include h v
lemma translate_last_pair (x y z w u : Y) : p.R (p.fourBlock x y z w) ↔ p.R
    (p.fourBlock x y (u◇₁ z) (u◇₁ w)) := by
 have a (z w : Y) : p.fourBlock x y z w = insertBlock (p.fourBlock x y p.z p.z) (1+1) 2 (pairValues z w) := by funext i; by_cases v : i ≤ 3; interval_cases i <;> rfl; rw [fourBlock, insertBlock_of_notMem (by unfold InBlock; omega), insertBlock_of_notMem (v := p.fourBlock x y _ _) (by unfold InBlock; omega), fourBlock, insertBlock_of_notMem (by unfold InBlock; omega)]
 rw [p.sum_eq_next_reversed 0 h v u z, p.sum_eq_next_reversed 0 h v u w, a z w, a (p.sum 1 v z u) (p.sum 1 v w u)]; exact p.right_translation_iff 1 (by omega) _ _ _ u
lemma fourBlock_iff (x y z w : Y) :
    letI := addGroup p 0 h; p.R (p.fourBlock x y z w) ↔ y = x + -(w) + z := by
 let := addGroup p 0 h; rw [translate_last_pair p h v x y z w (-w)]; change p.R (p.fourBlock x y (-w+z) (-w+w)) ↔ _; rw [neg_add_cancel]
 rw [show fourBlock p x y (-w+z) 0 = p.tripleBlock 0 x y (-w+z) from by funext i; by_cases h : i ≤ 3; interval_cases i <;> rfl; rw [fourBlock, insertBlock_of_notMem (by unfold InBlock; omega), tripleBlock, insertBlock_of_notMem (by unfold InBlock; omega)]]
 change TripleRelation p 0 x y (-w+z) ↔ _; rw [p.triple_iff_sum_eq 0 h, add_assoc]; exact eq_comm

-- horn impose strict commutativity. labels a b c d e f g h i j in row-major. choose
-- nodal prime vertices. Then compute rows.
include h in
def commutationArray (d i : Y) : ℕ → ℕ → Y := by
 letI := addGroup p 0 h; exact fun x y => match x, y with
 | 0, 2| 2, 0 => -d
 | 0, 4|4, 0 => d
 | 1, 4|4, 1 => i+d
 | 2, 4|4, 2 => i
 | 1,2|2,1=> -d-i -- e expected (-d -i)
 | _, _ => 0
-- no conflict base row
lemma commutes (x y : Y) : x ◇₁ y = y ◇₁ x := by
 let := p.addGroup 0 h; let F := commutationArray p h x y; have Q {x y z w} {i : ℕ} (t : deleteDiagonal F i 0 = x) (u : deleteDiagonal F i 1 = y) (v' : deleteDiagonal F i 2 = z) (b : deleteDiagonal F i 3 = w) : p.R (insertBlock p.zero 0 4 (deleteDiagonal F i)) ↔ y = x+-w+z := by
    apply Iff.trans (p.into_o p.zero _ (fourValues x y z w) (fun j k => by interval_cases j <;> (first| exact t|exact u|exact v'|exact b))); exact p.fourBlock_iff h v x y z w
 have t : p.R (insertBlock p.zero 0 4 (deleteDiagonal F 4)) := by
   apply p.relation_zeroBlock F 4 0 _ v (by decide) 4 le_rfl; swap; intro i t j s; interval_cases i <;> interval_cases j <;> rfl
   intro i k h; interval_cases i; exact (Q (i := 0) (x := 0) rfl (y := -x) rfl (z := 0) rfl (w := x) rfl).2 (by simp); exact (Q (i := 1) (x := 0) rfl (y :=-x-y) rfl (z := 0) rfl (w := y+x) rfl).2 (by simp [sub_eq_add_neg]); exact (Q (i := 2) (x :=-x) rfl (y :=-x-y) rfl (z := 0) rfl (w := y) rfl).2 (by simp [sub_eq_add_neg]); exact (Q (i := 3) (x := 0) rfl (y := 0) rfl (z := 0) rfl (w := 0) rfl).2 (by simp); contradiction
 have e := (Q (i := 4) (x := x) rfl (y := y+x) rfl (z := y) rfl (w := 0) rfl).1 t; rw [neg_zero, add_zero] at e; exact e.symm
end
abbrev addCommGroup (v : 4 ≤ k) : AddCommGroup Y where
 __ := addGroup p 0 (by omega)
 add_comm x y := commutes p _ v x y
end ShellRelation
end
end AlgebraicTopology.SimplexHomotopy

end

end OAI
