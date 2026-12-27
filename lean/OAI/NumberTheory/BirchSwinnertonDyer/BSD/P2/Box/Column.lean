module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Path
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Choices of unary columns and rows

For a pole `p` of positive width we split it into
`⌈mass p / mass r⌉₊` pieces of equal width by fresh disjoint
increments, all inside the top `t = p ⊔ r`. Each piece has a
complement inside `t` which contains the other pieces, and even
contains some complement to `r`. Thus to see the projection from
`p` to that piece, we may project via `r`. This gives single-node paths
to and from `r`, one per piece.
-/

namespace BSD.P2.Box

variable {I P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}

/-- Availability of fresh increments. -/
class Fresh (P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ] : Prop where
  get {f : P} (hf : 0 ≤ f) {a : ℝ} (ha : 0 ≤ a) : ∃ h : P, f ⊓ h = 0 ∧ mass h = a

class Positive (r : P) : Prop where
  pos : (0 : ℝ) < mass r

/-- Unary presentation size. -/
def count (r p : P) : ℕ := ⌈(mass p : ℝ) / mass r⌉₊

lemma ref_pos (r : P) [Positive r] : (0 : ℝ) < mass r := Positive.pos

@[simp] lemma count_ref (r : P) [Positive r] : count r r = 1 := by
  simp [count, (ref_pos r).ne']

lemma count_zero [Positive r] (p : P) : count r p = 0 ↔ mass p ≤ (0 : ℝ) := by
  simp [count, div_le_iff₀ (ref_pos r)]

namespace Geometry

lemma split [IsOrderedAddMonoid P] {p q z : P} (h : q ⊔ z = p)
    (hm : (mass q : ℝ) + mass z = mass p) : UnarySplit p q z := by
  refine ⟨h, ?_⟩
  have e := congrArg (fun x => (mass x : ℝ)) (inf_add_sup q z)
  rw [map_add, map_add, h, hm] at e
  exact add_eq_right.mp e

/-- Geometry of the unary presentation. -/
structure Pieces (r p : P) where
  piece : Finset (Fin (count r p)) → P
  le (S) : piece S ≤ p
  empty : mass (piece ∅) ≤ (0 : ℝ)
  full : piece Finset.univ = p
  peel (S) (k) (hk : k ∉ S) : UnarySplit (piece (insert k S)) (piece {k}) (piece S)
  width (k) : mass (piece {k}) ≤ (mass r : ℝ)
  c : Fin (count r p) → P
  d : Fin (count r p) → P
  toRef (k) : UnarySplit (p ⊔ r) r (c k)
  fromRef (k) : UnarySplit (p ⊔ r) (piece {k}) (d k)
  smaller (k) : c k ≤ d k
  cross (j k) : j ≠ k → piece {j} ≤ d k

section
variable {M : Type*} [AddCommGroup M] [Lattice M] [IsOrderedAddMonoid M]
variable {x y z : M}

private def Sep (x y : M) : Prop := x ⊓ y = 0
omit [IsOrderedAddMonoid M] in
private lemma Sep.symm (h : Sep x y) : Sep y x := (inf_comm ..).trans h
omit [IsOrderedAddMonoid M] in
private lemma Sep.nn (h : Sep x y) : 0 ≤ x := (ge_of_eq h).trans inf_le_left
omit [IsOrderedAddMonoid M] in
private lemma Sep.mono (h : Sep x y) (hz : 0 ≤ z) (hzx : z ≤ x) : Sep z y :=
  le_antisymm ((inf_le_inf hzx le_rfl).trans (le_of_eq h)) (le_inf hz h.symm.nn)

private lemma Sep.add (h : Sep x z) (h' : Sep y z) : Sep (x+y) z := by
  apply le_antisymm _ (le_inf (add_nonneg h.nn h'.nn) h.symm.nn)
  have hy : (x+y) ⊓ z ≤ y := calc
    _ ≤ (x+y) ⊓ (z+y) := inf_le_inf le_rfl (le_add_of_nonneg_right h'.nn)
    _ = y := by rw [← inf_add, show x ⊓ z = 0 from h, zero_add]
  exact (le_inf hy inf_le_right).trans (le_of_eq h')

private lemma sep_sum {K : Type*} (S : Finset K) (f : K → M) (hx : 0 ≤ x)
    (h : ∀ k ∈ S, Sep (f k) x) : Sep (∑ k ∈ S, f k) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [Sep] using hx
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

private lemma Sep.sup (h : Sep x y) : x ⊔ y = x + y := by
  simpa only [show x ⊓ y = 0 from h, zero_add] using inf_add_sup x y

private lemma sep_top (h : Sep (z-x) y) : x ⊔ (z-y) = z := by
  have := sub_inf (z-x) y z
  rw [show (z-x) ⊓ y = 0 from h, sub_zero, sub_sub_cancel] at this
  exact this.symm
end

variable [IsOrderedAddMonoid P] [Fresh P]

private lemma freshSeq (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (f : P) (hf : 0 ≤ f) :
    ∃ h : Fin n → P,
      (∀ k, Sep f (h k)) ∧ (∀ k, mass (h k) = a) ∧ (∀ j k, j ≠ k → Sep (h j) (h k)) := by
  induction n generalizing f with
  | zero => exact ⟨Fin.elim0, fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨x, hx, mx⟩ := Fresh.get hf ha
    change Sep f x at hx
    obtain ⟨h, hh, mh, hpair⟩ := ih (f+x) (add_nonneg hf hx.symm.nn)
    have ff (k) := (hh k).mono hf (le_add_of_nonneg_right hx.symm.nn)
    have xx (k) := (hh k).mono hx.symm.nn (le_add_of_nonneg_left hf)
    refine ⟨Fin.cons x h, Fin.cases hx ff, Fin.cases mx mh, ?_⟩
    intro j k
    cases j using Fin.cases <;> cases k using Fin.cases
    · exact fun h => (h rfl).elim
    · exact fun _ => xx _
    · exact fun _ => (xx _).symm
    · exact fun e => hpair _ _ (fun t => e (congrArg _ t))

variable [Positive r]

omit [IsOrderedAddMonoid P] [Fresh P] in
private lemma get_a (p : P) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ mass r ∧
      mass p - count r p * a ≤ 0 ∧ (∀ _k : Fin (count r p), mass p = count r p * a) := by
  by_cases hw : mass p ≤ (0 : ℝ)
  · rw [(count_zero _).2 hw]
    exact ⟨0, le_rfl, (ref_pos r).le, by simpa, Fin.elim0⟩
  have hn : 0 < (count r p : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (mt (count_zero p).mp hw))
  have hm := (div_le_iff₀ (ref_pos r)).mp (Nat.le_ceil ((mass p : ℝ) / mass r))
  refine ⟨mass p / count r p, div_nonneg (le_of_not_ge hw) hn.le,
    (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact hm), ?_, ?_⟩ <;>
    rw [mul_div_cancel₀ _ hn.ne'] <;> simp

open Finset

theorem exists_pieces (p : P) : Nonempty (Pieces r p) := by
  obtain ⟨a, ha, har, hm, hm'⟩ := get_a (r := r) p
  let t := p ⊔ r
  have hpr : p ≤ t := le_sup_left
  have tp : 0 ≤ t-p := sub_nonneg.mpr hpr
  have tr : 0 ≤ t-r := sub_nonneg.mpr le_sup_right
  obtain ⟨h, hh, mh, hpair⟩ := freshSeq (count r p) ha _ (add_nonneg tp tr)
  have htp k := (hh k).mono tp (le_add_of_nonneg_right tr)
  have htr k := (hh k).mono tr (le_add_of_nonneg_left tp)
  have nn k := (hh k).symm.nn

  let b := p - ∑ k, h k
  have mb : (mass b : ℝ) = mass p - count r p * a := by simp [b, mh]
  have mb0 k := mb.trans (sub_eq_zero.mpr (hm' k))
  let q := fun S => b + ∑ k ∈ S, h k
  have qfull : q univ = p := sub_add_cancel ..
  have qone k : q {k} = b + h k := by simp [q]
  have qmass k : mass (q {k}) = a := by rw [qone, map_add, mb0 k, mh, zero_add]
  have le (S) : q S ≤ p :=
    (show q S ≤ q univ from add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => nn k))).trans
      (le_of_eq qfull)

  obtain ⟨x, hx, mx⟩ := Fresh.get tr (sub_nonneg.mpr har)
  change Sep (t-r) x at hx
  refine ⟨⟨q, le, by simpa [q,mb] using hm, qfull, ?_, fun k => le_trans (qmass k).le har,
    (fun k => t-(h k+x)), (fun k => t-h k), ?_, ?_, fun k =>
      sub_le_sub le_rfl (le_add_of_nonneg_right hx.symm.nn), ?_⟩⟩
  · intro S k hk
    have sep := sep_sum S h (nn k) (fun j hj => hpair j k (by rintro rfl; contradiction))
    apply split
    · simp only [q, sum_singleton, sum_insert hk]
      rw [← add_sup, sep.symm.sup]
    · rw [qmass]
      simp only [q, sum_insert hk, map_add, mb0 k, mh, zero_add]
  · intro k
    apply split (sep_top (((htr k).symm.add hx.symm).symm))
    rw [map_sub, map_add, mh, mx]
    abel
  · intro k
    have e : t-q {k} = (t-p) + ∑ j ∈ univ.erase k, h j := by
      rw [qone]; dsimp [b]
      rw [← sum_erase_add univ h (mem_univ k)]; abel
    have sep : Sep (t-q {k}) (h k) := by
      rw [e]
      exact (htp k).add (sep_sum _ _ (nn k) (fun j hj => hpair j k (mem_erase.mp hj).1))
    apply split (sep_top sep)
    rw [qmass, map_sub, mh]
    abel
  · intro j k hjk
    apply le_sub_iff_add_le.mpr
    have e : q {j} + h k = q {j,k} := by simp [q, hjk, add_assoc]
    rw [e]
    exact (le _).trans hpr

end Geometry

variable [IsOrderedAddMonoid P] [Fresh P]

def pieces (r : P) [Positive r] (p : P) : Geometry.Pieces r p := (Geometry.exists_pieces p).some

open Classical

/-- Path from p to reference. -/
def col (r : P) [Positive r] (p : P) (k : Fin (count r p)) : List (Node P) :=
  if p = r then [] else [⟨_, _, _, (pieces r p).toRef k⟩]

/-- Path from reference to p. -/
def row (r : P) [Positive r] (p : P) (k : Fin (count r p)) : List (Node P) :=
  if p = r then [] else [⟨_, _, _, (pieces r p).fromRef k⟩]

variable (r) [Positive r]

@[simp] lemma col_ref (k) : col r r k = [] := by simp [col]
@[simp] lemma row_ref (k) : row r r k = [] := by simp [row]

lemma col_through (p k) : Through (col r p k) p r := by
  by_cases hp : p = r
  · subst p; simp
  simp [col, hp]

lemma row_through (p k) : Through (row r p k) r p := by
  by_cases hp : p = r
  · subst p; simp
  simp [row, hp, (pieces r p).le]

lemma col_length (p k) : (col r p k).length ≤ 1 := by unfold col; split <;> simp
lemma row_length (p k) : (row r p k).length ≤ 1 := by unfold row; split <;> simp

lemma col_node (p k) (s : Node P) (h : s ∈ col r p k) :
    s.top = p ⊔ r ∧ mass s.left ≤ (mass r : ℝ) := by
  unfold col at h; split at h <;> simp at h
  simp [h]

lemma row_node (p k) (s : Node P) (h : s ∈ row r p k) :
    s.top = p ⊔ r ∧ mass s.left ≤ (mass r : ℝ) := by
  unfold row at h; split at h <;> simp at h
  simp [h, (pieces r p).width]

variable {r}

lemma round_trip (D : Box I r) (i : I) (k) :
    Valid (single i (col r (D i) k ++ row r (D i) k)) D D := by
  intro j
  by_cases hj : j = i
  · simpa [hj] using (col_through r (D i) k).append (row_through r (D i) k)
  · simp [hj]

open Preadditive

variable {C : Type*} [Category C] [Preadditive C] (V : Box I r ⥤ C) [Binary V]
variable (D : Box I r) (i : I)

omit [IsOrderedAddMonoid P] [Fresh P] [Positive r] in
private lemma ext_pieces (Pcs : Geometry.Pieces r (D i))
    {X : C} {f g : V.obj D ⟶ X}
    (h : ∀ k, let w := inc V (update_le_self.mpr (Pcs.le {k})); w ≫ f = w ≫ g) :
    f = g := by
  have hh (S) (w : D.update i (Pcs.piece S) ≤ D) : inc V w ≫ f = inc V w ≫ g := by
    induction S using Finset.induction_on with
    | empty =>
      exact (Binary.vanishes _ i (by simpa using Pcs.empty)).eq_of_src ..
    | @insert k S hk ih =>
      refine ((Pcs.peel S k hk).update D i).ext V ?_ ?_ <;> rw [inc_trans_assoc, inc_trans_assoc]
      · exact h k
      · exact ih _
  specialize hh Finset.univ
  rw [Pcs.full, update_eq_self] at hh
  simpa using hh le_rfl

omit [IsOrderedAddMonoid P] [Fresh P] [Positive r] in
private lemma factor_projection {i j : I} {T B E F G : Box I r}
    (h : Split i T B E) (h' : Split j T F G) (hEG : E ≤ G) :
    h.proj V ≫ inc V h.left ≫ h'.proj V = h'.proj V := by
  refine h.ext V ?_ ?_
  · rw [h.left_proj_assoc V]
  · rw [h.right_proj_assoc V, zero_comp,
      ← inc_trans_assoc V hEG h'.right, h'.right_proj V, comp_zero]

private lemma round_eval (hp : D i ≠ r) (k) :
    (round_trip D i k).eval V =
      inc V (le_update_self.mpr le_sup_left) ≫
      (((pieces r (D i)).fromRef k).update D i).proj V ≫
      inc V (update_le_self.mpr ((pieces r (D i)).le {k})) := by
  let s : Node P := ⟨_, _, _, (pieces r (D i)).toRef k⟩
  let t : Node P := ⟨_, _, _, (pieces r (D i)).fromRef k⟩
  change _ = _ ≫ (t.split.update D i).proj V ≫ _
  rw [← factor_projection V (s.split.update D i) _
      (update_le_update_iff.mpr ((pieces r (D i)).smaller k)),
      ← Valid.eval_step V D i s, ← Valid.eval_step V D i t,
      Valid.inc_eval, Valid.eval_eval, Valid.eval_inc, Valid.inc_eval]
  apply Valid.eval_congr
  ext1 j; by_cases hj : j = i
  · simp [hj,col,row,hp,s,t]
  · simp [hj]

theorem unary_recovery : ∑ k, (round_trip D i k).eval V = 𝟙 _ := by
  by_cases hp : D i = r
  · have hh (k) : (round_trip D i k).eval V = 𝟙 _ := by
      rw [← inc_id V D, ← Valid.eval_base V (valid_base.mpr (le_refl D))]
      apply Valid.eval_congr
      unfold col row
      rw [_root_.ite_eq_left hp, _root_.ite_eq_left hp]
      exact single_ref _
    simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hp, count_ref, one_smul]
  let Pcs := pieces r (D i)
  refine ext_pieces V D i Pcs fun j => ?_
  dsimp only
  rw [comp_sum, Category.comp_id, Finset.sum_eq_single j]
  · rw [round_eval V D i hp, inc_trans_assoc, ((Pcs.fromRef j).update D i).left_proj_assoc V]
  · intro k _ hkj
    rw [round_eval V D i hp, inc_trans_assoc,
      ← inc_trans_assoc V (update_le_update_iff.mpr (Pcs.cross j k (Ne.symm hkj)))
        ((Pcs.fromRef k).update D i).right,
      ((Pcs.fromRef k).update D i).right_proj_assoc V, zero_comp, comp_zero]
  · simp

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
