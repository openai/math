module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Row
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarKinematics
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Charge word combinatorics

Tools for `Fifth.Far.Recipe`.

The projection is just linear algebra: in a WF recipe the row reads
unit coefficient at its own pivot (after fixing sign), zero at the others.
This gives canonical representatives, increasing mass by at most a constant
factor, independent of number of rows.

Crucially the Word system preserves harmonic identity:
modulo row relations the nonzero harmonics are still nonzero and
still read off their slot and integer uniquely. More quantitatively,
in any pair of slots the coefficients are controlled (`Recipe.WF.pair_le`).

In more detail:

* Word arithmetic (mass is ℓ¹).
* Row algebra; the “crew” of a row is its inputs and output.
* Projection; locality on one crew from pivots being private.
* Decoding by the column supports. Also gives another closure property
  of the crews: nonzero harmonic classes reachable from a crew come (under
  uniform arity) from that crew. See also `RowCost`.
* Counting words of given mass over finite slots.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far

set_option autoImplicit false

open Finset

variable {w z : Word} {a : Addr} {S : Finset Addr} {ι : Type*}

/-! ## Support, mass, evaluation -/

lemma support_subset_iff : w.support ⊆ S ↔ ∀ a ∉ S, w a = 0 :=
  Finsupp.support_subset_iff (s := S) (f := w)

lemma support_zero (S : Finset Addr) : (0 : Word).support ⊆ S := by simp

lemma support_single {n : ℤ} (ha : a ∈ S) : (single a n).support ⊆ S :=
  Finsupp.support_single_subset.trans (singleton_subset_iff.mpr ha)

lemma support_neg (hw : w.support ⊆ S) : (-w).support ⊆ S := by simpa using hw

lemma support_add (hw : w.support ⊆ S) (hz : z.support ⊆ S) : (w + z).support ⊆ S :=
  Finsupp.support_add.trans (union_subset hw hz)

lemma support_sub (hw : w.support ⊆ S) (hz : z.support ⊆ S) : (w - z).support ⊆ S :=
  Finsupp.support_sub.trans (union_subset hw hz)

lemma support_zsmul {n : ℤ} (hw : w.support ⊆ S) : (n • w).support ⊆ S :=
  Finsupp.support_smul.trans hw

lemma support_sum {s : Finset ι} {f : ι → Word} (h : ∀ i ∈ s, (f i).support ⊆ S) :
    (∑ i ∈ s, f i).support ⊆ S :=
  sum_induction _ (fun w : Word => w.support ⊆ S) (fun _ _ => support_add) (support_zero _) h

lemma mass_eq (hw : w.support ⊆ S) :
    mass w = ∑ a ∈ S, (w a).natAbs :=
  Finsupp.sum_of_support_subset w hw _ (by simp)

@[simp] lemma mass_zero : mass 0 = 0 := by simp [mass]

@[simp] lemma mass_single (a : Addr) (n : ℤ) : mass (single a n) = n.natAbs :=
  Finsupp.sum_single_index (by simp)

lemma sum_natAbs_le (w : Word) (S : Finset Addr) : ∑ a ∈ S, (w a).natAbs ≤ mass w := by
  rw [mass_eq (subset_union_right (s₁ := S))]
  exact sum_le_sum_of_subset subset_union_left

lemma natAbs_le (w : Word) (a : Addr) : (w a).natAbs ≤ mass w := by
  simpa using sum_natAbs_le w {a}

lemma mass_card (w : Word) : w.support.card ≤ mass w := by
  calc
    _ = ∑ _a ∈ w.support, 1 := by simp
    _ ≤ mass w := sum_le_sum fun a ha => Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp ha)

@[simp] lemma mass_neg (w : Word) : mass (-w) = mass w := by
  rw [mass_eq (support_neg Subset.rfl), mass_eq Subset.rfl]; simp

lemma mass_add (w z : Word) : mass (w + z) ≤ mass w + mass z := by
  rw [mass_eq Finsupp.support_add, mass_eq (subset_union_left (s₂ := z.support)),
    mass_eq subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => Int.natAbs_add_le ..

lemma mass_sub (w z : Word) : mass (w - z) ≤ mass w + mass z := by
  simpa only [sub_eq_add_neg, mass_neg] using mass_add w (-z)

@[simp] lemma mass_zsmul (n : ℤ) (w : Word) : mass (n • w) = n.natAbs * mass w := by
  rw [mass_eq (support_zsmul Subset.rfl), mass_eq Subset.rfl, mul_sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul]

lemma mass_sum (s : Finset ι) (f : ι → Word) :
    mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) :=
  sum_hom_rel (r := fun w n => mass w ≤ n) mass_zero.le
    (fun _ _ _ h => (mass_add ..).trans (Nat.add_le_add_left h _))

@[simp] lemma mass_eq_zero : mass w = 0 ↔ w = 0 := by
  constructor
  · intro h
    simpa [h] using mass_card w
  · rintro rfl; exact mass_zero

section Eval

variable {E : Type*} [AddCommGroup E] (f : Addr → E)

lemma eval_eq (hw : w.support ⊆ S) : eval f w = ∑ a ∈ S, w a • f a :=
  Finsupp.sum_of_support_subset w hw _ (by simp)

@[simp] lemma eval_zero : eval f 0 = 0 := by simp [eval]

@[simp] lemma eval_single (a : Addr) (n : ℤ) : eval f (single a n) = n • f a :=
  Finsupp.sum_single_index (zero_smul ..)

lemma eval_add (w z : Word) : eval f (w + z) = eval f w + eval f z :=
  Finsupp.sum_add_index' (fun _ => zero_smul ..) (fun _ _ _ => add_smul ..)

def evalHom : Word →+ E where
  toFun := eval f
  map_add' := eval_add f
  map_zero' := eval_zero f

lemma eval_neg (w : Word) : eval f (-w) = -eval f w := map_neg (evalHom f) w

lemma eval_sub (w z : Word) : eval f (w - z) = eval f w - eval f z :=
  map_sub (evalHom f) w z

lemma eval_sum (s : Finset ι) (w : ι → Word) :
    eval f (∑ i ∈ s, w i) = ∑ i ∈ s, eval f (w i) :=
  map_sum (evalHom f) _ _

lemma eval_congr {g : Addr → E} (h : ∀ a ∈ w.support, f a = g a) :
    eval f w = eval g w :=
  sum_congr rfl fun a ha => congrArg (w a • ·) (h a ha)

end Eval

/-! ## Row algebra -/

section Sign

variable {n : ℕ} (j : Fin n)

lemma sign_cases : sign j = 1 ∨ sign j = -1 := by unfold sign; split <;> simp
@[simp] lemma sign_mul : sign j * sign j = 1 := by unfold sign; split <;> rfl
@[simp] lemma sign_natAbs : (sign j).natAbs = 1 := by unfold sign; split <;> rfl
lemma sign_ne : sign j ≠ 0 := by rcases sign_cases j with h | h <;> omega

end Sign

variable {ins outs : Finset Addr}

namespace Row
variable (r : Row)

lemma coe_inputs : ↑r.inputs = Set.range r.leaf :=
  Set.ext r.mem_inputs

lemma support_leaves_subset : r.leaves.support ⊆ r.inputs :=
  support_sum fun j _ => support_single (r.leaf_mem j)

lemma leaves_of_not_mem (h : a ∉ r.inputs) : r.leaves a = 0 :=
  support_subset_iff.mp r.support_leaves_subset a h

lemma mass_leaves : mass r.leaves ≤ r.n := by
  unfold leaves
  exact (mass_sum ..).trans (by simp)

/-- The row as a set of slots (inputs with output). -/
abbrev crew : Finset Addr := insert r.out r.inputs

lemma inputs_crew : r.inputs ⊆ r.crew := subset_insert _ _

lemma rel_in_crew : r.rel.support ⊆ r.crew :=
  support_sub (r.support_leaves_subset.trans r.inputs_crew) (support_single (mem_insert_self ..))

namespace WF
variable {r} (h : r.WF ins outs)
include h

lemma three_le : 3 ≤ r.n := by rcases h.arity with h | h <;> omega
lemma le_four : r.n ≤ 4 := by rcases h.arity with h | h <;> omega

lemma mass_rel : mass r.rel ≤ 5 :=
  (mass_sub ..).trans (by
    rw [mass_single]
    exact Nat.add_le_add_right (r.mass_leaves.trans h.le_four) 1)

lemma crew_subset : r.crew ⊆ ins ∪ outs :=
  insert_subset (mem_union_right _ h.out_mem) (h.inputs_subset.trans subset_union_left)

lemma leaves_apply (j : Fin r.n) : r.leaves (r.leaf j) = sign j := by
  rw [leaves, Finsupp.finsetSum_apply, sum_eq_single_of_mem j (mem_univ _),
    Finsupp.single_eq_same]
  exact fun _ _ ne => Finsupp.single_eq_of_ne (h.inj.ne ne.symm)

lemma support_leaves : r.leaves.support = r.inputs := by
  apply Subset.antisymm r.support_leaves_subset
  intro a ha
  obtain ⟨j, rfl⟩ := (r.mem_inputs _).mp ha
  rw [Finsupp.mem_support_iff, h.leaves_apply]
  exact sign_ne j

lemma pos : 0 < r.n := lt_of_lt_of_le (by decide) h.three_le
lemma first_eq : r.first = r.leaf ⟨0, h.pos⟩ := by rw [first, dite_eq_left h.pos]
lemma first_mem : r.first ∈ r.inputs := by rw [h.first_eq]; exact r.leaf_mem _

lemma leaves_first : r.leaves r.first = 1 := by
  rw [h.first_eq, h.leaves_apply, sign, ite_eq_right]
  change 0 + 1 ≠ _
  have := h.three_le; omega

end WF
end Row

/-! ## Recipe projection -/

namespace Recipe

variable (c : Recipe)

lemma coeff_pivot (w : Word) (i : Addr) :
    c.coeff w i = if c.isSum then w (c.pivot i) else -w (c.pivot i) := by
  rw [coeff, pivot]; split <;> rfl

@[simp] lemma coeff_zero (i : Addr) : c.coeff 0 i = 0 := by simp [coeff]

lemma coeff_add (w z : Word) (i : Addr) :
    c.coeff (w + z) i = c.coeff w i + c.coeff z i := by
  unfold coeff
  split
  · rfl
  · exact neg_add _ _

lemma coeff_ne_zero {i : Addr} : c.coeff w i ≠ 0 ↔ c.pivot i ∈ w.support := by
  rw [coeff_pivot, Finsupp.mem_support_iff]
  split
  · rfl
  · exact neg_ne_zero

@[simp] lemma proj_zero : c.proj 0 = 0 := by simp [proj]

lemma proj_add (w z : Word) : c.proj (w + z) = c.proj w + c.proj z := by
  simp only [proj, coeff_add, add_smul, sum_add_distrib, add_sub_add_comm]

def projHom : Word →+ Word where
  toFun := c.proj
  map_zero' := c.proj_zero
  map_add' := c.proj_add

lemma proj_neg (w : Word) : c.proj (-w) = -c.proj w := map_neg c.projHom ..

lemma proj_sub (w z : Word) : c.proj (w - z) = c.proj w - c.proj z := map_sub c.projHom ..

lemma proj_zsmul (n : ℤ) (w : Word) : c.proj (n • w) = n • c.proj w :=
  map_zsmul c.projHom ..

lemma proj_sum (s : Finset ι) (w : ι → Word) :
    c.proj (∑ i ∈ s, w i) = ∑ i ∈ s, c.proj (w i) := map_sum c.projHom ..

lemma proj_single (a : Addr) (n : ℤ) :
    c.proj (single a n) = n • c.proj (single a 1) := by
  rw [← c.proj_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma proj_of_pivot_zero (h : ∀ i ∈ c.keys, w (c.pivot i) = 0) : c.proj w = w := by
  rw [proj, sum_eq_zero, sub_zero]
  intro i hi
  rw [coeff_pivot, h i hi, neg_zero, ite_self, zero_smul]

lemma proj_nonpivot (h : ∀ i ∈ c.keys, a ≠ c.pivot i) (n : ℤ) :
    c.proj (single a n) = single a n :=
  c.proj_of_pivot_zero fun i hi => Finsupp.single_eq_of_ne (h i hi).symm

/-- Local formula if at most one pivot is active. -/
lemma proj_local {i : Addr} (hi : i ∈ c.keys)
    (act : ∀ j ∈ c.keys, c.pivot j ∈ w.support → j = i) :
    c.proj w = w - c.coeff w i • (c.row i).rel := by
  rw [proj, sum_eq_single_of_mem i hi]
  intro j hj ne
  have hz : c.coeff w j = 0 :=
    not_ne_iff.mp fun h => ne (act _ hj (c.coeff_ne_zero.mp h))
  rw [hz, zero_smul]

lemma empty_proj (w : Word) : empty.proj w = w := by simp [proj, empty]

lemma empty_wf (d : Disjoint ins outs) : empty.WF ins outs := by
  refine ⟨d, ?_, ?_, ?_, ?_⟩ <;> simp [empty]

lemma mixed_of_proj_eq (hw : c.Mixed w) (h : c.proj z = c.proj w) : c.Mixed z :=
  fun a n e => hw a n (h.symm.trans e)

lemma not_mixed : ¬ c.Mixed w ↔ ∃ a n, c.proj w = c.proj (single a n) := by
  simp [Mixed]

variable {c}

lemma Mixed.neg (h : c.Mixed w) : c.Mixed (-w) := by
  intro a n e
  apply h a (-n)
  rw [Finsupp.single_neg, c.proj_neg, ← e, c.proj_neg, neg_neg]

/-- A hom killing all rows factors through projection. -/
lemma map_proj {E : Type*} [AddCommGroup E] (f : Word →+ E)
    (h : ∀ i ∈ c.keys, f (c.row i).rel = 0) (w : Word) :
    f (c.proj w) = f w := by
  rw [proj, map_sub, map_sum, sum_eq_zero, sub_zero]
  intro i hi
  rw [map_zsmul, h i hi, smul_zero]

lemma Resonant.momentum_proj {L : Addr → Label} (h : c.Resonant L) (w : Word) :
    momentum L (c.proj w) = momentum L w := by
  refine map_proj (evalHom (fun a => (L a).cov)) ?_ w
  intro i hi
  change eval _ _ = 0
  rw [Row.rel, Row.leaves, eval_sub, eval_sum]
  simp only [eval_single, one_smul]
  exact sub_eq_zero.mpr (h i hi)

namespace WF
variable (h : c.WF ins outs) {i j : Addr}
include h

lemma support_proj (hw : w.support ⊆ ins ∪ outs) : (c.proj w).support ⊆ ins ∪ outs :=
  support_sub hw (support_sum fun i hi =>
    support_zsmul ((c.row i).rel_in_crew.trans (h.row i hi).crew_subset))

lemma in_ne_out {a b : Addr} (ha : a ∈ ins) (hb : b ∈ outs) : a ≠ b := by
  rintro rfl; exact disjoint_left.mp h.disjoint ha hb

lemma sum_unique (hs : c.isSum = true) (hi : i ∈ c.keys) (hj : j ∈ c.keys)
    (ha : a ∈ (c.row i).inputs) (hb : a ∈ (c.row j).inputs) : i = j := by
  obtain ⟨p, rfl⟩ := ((c.row i).mem_inputs _).mp ha
  obtain ⟨q, he⟩ := ((c.row j).mem_inputs _).mp hb
  exact h.sumIn hs i hi j hj p q he.symm

lemma input_of_crew (hi : i ∈ c.keys) (ha : a ∈ ins) (hc : a ∈ (c.row i).crew) :
    a ∈ (c.row i).inputs :=
  (mem_insert.mp hc).resolve_left (h.in_ne_out ha (h.row i hi).out_mem)

lemma pivot_mem_crew (hi : i ∈ c.keys) : c.pivot i ∈ (c.row i).crew := by
  rw [pivot]
  split
  · exact (c.row i).inputs_crew (h.row i hi).first_mem
  · exact mem_insert_self ..

lemma pivot_mem (hi : i ∈ c.keys) : c.pivot i ∈ ins ∪ outs :=
  (h.row i hi).crew_subset (h.pivot_mem_crew hi)

/-- Pivots are private to their row. -/
lemma crew_pivot (hi : i ∈ c.keys) (hj : j ∈ c.keys)
    (hc : c.pivot i ∈ (c.row j).crew) : i = j := by
  have hi' := h.row i hi
  rw [pivot] at hc
  split at hc
  next hs =>
    exact h.sum_unique hs hi hj hi'.first_mem
      (h.input_of_crew hj (hi'.inputs_subset hi'.first_mem) hc)
  next hs =>
    rcases mem_insert.mp hc with e | ha
    · exact h.splitOut (Bool.eq_false_iff.mpr hs) i hi j hj e
    · exact (h.in_ne_out ((h.row j hj).inputs_subset ha) hi'.out_mem rfl).elim

lemma pivot_inj : Set.InjOn c.pivot c.keys :=
  fun _ hi _ hj e => h.crew_pivot hi hj (e.symm ▸ h.pivot_mem_crew hj)

lemma rel_in (hi : i ∈ c.keys) (ha : a ∈ ins) :
    (c.row i).rel a = (c.row i).leaves a := by
  rw [Row.rel, Finsupp.sub_apply,
    Finsupp.single_eq_of_ne (h.in_ne_out ha (h.row i hi).out_mem), sub_zero]

lemma rel_leaf (hi : i ∈ c.keys) (p : Fin (c.row i).n) :
    (c.row i).rel ((c.row i).leaf p) = sign p := by
  rw [h.rel_in hi ((h.row i hi).in_mem p), (h.row i hi).leaves_apply]

lemma rel_out (hi : i ∈ c.keys) (ha : a ∈ outs) :
    (c.row i).rel a = -(single (c.row i).out (1 : ℤ)) a := by
  rw [Row.rel, Finsupp.sub_apply, Row.leaves_of_not_mem, zero_sub]
  exact fun he => disjoint_left.mp h.disjoint ((h.row i hi).inputs_subset he) ha

lemma proj_crew_eq (hi : i ∈ c.keys) (hw : w.support ⊆ (c.row i).crew) :
    c.proj w = w - c.coeff w i • (c.row i).rel :=
  c.proj_local hi fun _ hj act => h.crew_pivot hj hi (hw act)

lemma proj_crew (hi : i ∈ c.keys) (hw : w.support ⊆ (c.row i).crew) :
    (c.proj w).support ⊆ (c.row i).crew := by
  rw [h.proj_crew_eq hi hw]
  exact support_sub hw (support_zsmul (c.row i).rel_in_crew)

lemma proj_rel (hi : i ∈ c.keys) : c.proj (c.row i).rel = 0 := by
  have hi' := h.row i hi
  have unit : c.coeff (c.row i).rel i = 1 := by
    rw [coeff]
    split
    · rw [h.rel_in hi (hi'.inputs_subset hi'.first_mem), hi'.leaves_first]
    · rw [h.rel_out hi hi'.out_mem, neg_neg, Finsupp.single_eq_same]
  rw [h.proj_crew_eq hi (c.row i).rel_in_crew, unit, one_smul, sub_self]

lemma proj_leaves (hi : i ∈ c.keys) :
    c.proj (c.row i).leaves = c.proj (single (c.row i).out 1) := by
  have e := h.proj_rel hi
  rwa [Row.rel, proj_sub, sub_eq_zero] at e

lemma proj_proj (w : Word) : c.proj (c.proj w) = c.proj w :=
  map_proj c.projHom (fun _ hi => h.proj_rel hi) w

lemma mixed_proj (hw : c.Mixed w) : c.Mixed (c.proj w) :=
  c.mixed_of_proj_eq hw (h.proj_proj w)

lemma sum_coeff_le (w : Word) : ∑ i ∈ c.keys, (c.coeff w i).natAbs ≤ mass w := by
  calc
    _ = ∑ a ∈ c.keys.image c.pivot, (w a).natAbs := by
      rw [sum_image h.pivot_inj]
      refine sum_congr rfl fun _ _ => ?_
      rw [coeff_pivot]
      split <;> simp
    _ ≤ _ := sum_natAbs_le ..

lemma mass_proj (w : Word) : mass (c.proj w) ≤ 6 * mass w := by
  refine (mass_sub ..).trans ((Nat.add_le_add_left (mass_sum ..) _).trans ?_)
  calc
    _ ≤ mass w + ∑ i ∈ c.keys, (c.coeff w i).natAbs * 5 := by
      apply Nat.add_le_add_left
      refine sum_le_sum fun i hi => ?_
      rw [mass_zsmul]
      exact Nat.mul_le_mul_left _ (h.row i hi).mass_rel
    _ ≤ 6 * mass w := by
      rw [← sum_mul]
      have := h.sum_coeff_le w; omega

/-! ### Decoding pairs and singletons

Look at the *columns* of the projection matrix. Nonempty, distinct
supports:
* non-pivot: singleton;
* pivot: on input slots the column has as fingerprint the non-pivot
  inputs of the row (all inputs in split, all but first in sum).
  At least two slots. Just this fingerprint suffices to identify the row;
  under uniform arity we exploit even the weaker information that
  the fingerprint fits inside a particular crew.

Thus for two distinct columns one has a private nonzero coordinate.
By integrality, in an integer combination this bounds the corresponding
coefficient by the mass. Now subtract to bound the other coefficient.
-/

private lemma two_le_erase (hi : i ∈ c.keys) :
    2 ≤ ((c.row i).inputs.erase (c.pivot i)).card :=
  le_trans (by rw [(h.row i hi).card_inputs]; have := (h.row i hi).three_le; omega)
    pred_card_le_card_erase

/-- The non-pivot inputs identify the row (against candidates with
no more inputs than this one). -/
lemma identify (hi : i ∈ c.keys) (hj : j ∈ c.keys) (arity : (c.row j).n ≤ (c.row i).n)
    (hit : (c.row i).inputs.erase (c.pivot i) ⊆ (c.row j).inputs) : i = j := by
  cases hs : c.isSum
  · apply h.splitDiff hs i hi j hj
    have miss : c.pivot i ∉ (c.row i).inputs := by
      rw [pivot, ite_eq_right (by simp [hs])]
      exact fun ha => h.in_ne_out ((h.row i hi).inputs_subset ha) (h.row i hi).out_mem rfl
    rw [erase_eq_of_notMem miss] at hit
    have e := eq_of_subset_of_card_le hit
      (by rwa [(h.row j hj).card_inputs, (h.row i hi).card_inputs])
    rw [← Row.coe_inputs, ← Row.coe_inputs, e]
  · obtain ⟨a, ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (h.two_le_erase hi))
    exact h.sum_unique hs hi hj (mem_of_mem_erase ha) (hit ha)

lemma row_unique (hu : c.Uniform) (hi : i ∈ c.keys) (hj : j ∈ c.keys)
    (hit : (c.row i).inputs ⊆ (c.row j).inputs) : i = j :=
  h.identify hi hj (hu j hj i hi).le ((erase_subset ..).trans hit)

lemma signature_subset (hi : i ∈ c.keys) :
    (c.row i).inputs.erase (c.pivot i) ⊆ (c.proj (single (c.pivot i) 1)).support := by
  rw [h.proj_crew_eq hi (support_single (h.pivot_mem_crew hi))]
  intro a ha
  obtain ⟨ne, hx⟩ := mem_erase.mp ha
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_of_ne ne, Finsupp.smul_apply,
    zero_sub, neg_ne_zero, smul_eq_mul, h.rel_in hi ((h.row i hi).inputs_subset hx)]
  rw [← (h.row i hi).support_leaves, Finsupp.mem_support_iff] at hx
  exact mul_ne_zero (c.coeff_ne_zero.mpr (by simp)) hx

lemma decode_column (hi : i ∈ c.keys) (hj : j ∈ c.keys)
    (arity : (c.row j).n ≤ (c.row i).n)
    (hit : (c.proj (single (c.pivot i) 1)).support ⊆ (c.row j).crew) : i = j :=
  h.identify hi hj arity fun _ hx =>
    h.input_of_crew hj ((h.row i hi).inputs_subset (mem_of_mem_erase hx))
      (hit (h.signature_subset hi hx))

private lemma column_two (hi : i ∈ c.keys) :
    2 ≤ (c.proj (single (c.pivot i) 1)).support.card :=
  (h.two_le_erase hi).trans (card_le_card (h.signature_subset hi))

omit h in
private lemma column_cases (c : Recipe) (a : Addr) :
    (∃ i ∈ c.keys, a = c.pivot i) ∨ c.proj (single a 1) = single a 1 :=
  or_iff_not_imp_left.mpr fun not_pivot =>
    c.proj_nonpivot (fun i hi e => not_pivot ⟨i, hi, e⟩) _

private lemma pivot_unique (hi : i ∈ c.keys)
    (e : (c.proj (single (c.pivot i) 1)).support = (c.proj (single a 1)).support) :
    c.pivot i = a := by
  rcases column_cases c a with ⟨j, hj, rfl⟩ | ha
  · apply congrArg
    rcases le_total (c.row j).n (c.row i).n with l | l
    · apply h.decode_column hi hj l
      rw [e]
      exact h.proj_crew hj (support_single (h.pivot_mem_crew hj))
    · symm
      apply h.decode_column hj hi l
      rw [← e]
      exact h.proj_crew hi (support_single (h.pivot_mem_crew hi))
  · have hn := h.column_two hi
    rw [e, ha] at hn
    simp at hn

lemma column_unique {b : Addr}
    (e : (c.proj (single a 1)).support = (c.proj (single b 1)).support) : a = b := by
  rcases column_cases c a with ⟨i, hi, rfl⟩ | ha
  · exact h.pivot_unique hi e
  rcases column_cases c b with ⟨i, hi, rfl⟩ | hb
  · exact (h.pivot_unique hi e.symm).symm
  simpa [ha, hb] using e

lemma column_ne (a : Addr) : c.proj (single a 1) ≠ 0 := by
  rcases column_cases c a with ⟨i, hi, rfl⟩ | ha
  · intro e
    have hn := h.column_two hi
    simp [e] at hn
  · simp [ha]

lemma single_crew {n : ℤ} (hu : c.Uniform) (hi : i ∈ c.keys)
    (hw : w.support ⊆ (c.row i).crew) (hn : n ≠ 0)
    (he : c.proj w = c.proj (single a n)) : a ∈ (c.row i).crew := by
  have hit := h.proj_crew hi hw
  rw [he, proj_single, Finsupp.support_smul_eq hn] at hit
  rcases column_cases c a with ⟨j, hj, rfl⟩ | ha
  · rw [h.decode_column hj hi (hu i hi j hj).le hit]
    exact h.pivot_mem_crew hi
  · exact hit (by simp [ha])

variable {b : Addr} {m n : ℤ}

lemma single_le (a : Addr) (n : ℤ) : n.natAbs ≤ mass (c.proj (single a n)) := by
  rw [proj_single, mass_zsmul]
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (mt mass_eq_zero.mp (h.column_ne a)))

lemma pair_le_aux
    (hx : ¬ (c.proj (single a 1)).support ⊆ (c.proj (single b 1)).support)
    (e : c.proj (single a m + single b n) = w) :
    m.natAbs + n.natAbs ≤ 8 * mass w := by
  rw [proj_add] at e
  have hm : m.natAbs ≤ mass w := by
    obtain ⟨x, hx, hy⟩ := not_subset.mp hx
    apply le_trans _ (natAbs_le w x)
    rw [← e, proj_single c a, proj_single c b, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hy, smul_zero, add_zero, smul_eq_mul,
      Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp hx))
  have hn : n.natAbs ≤ mass w + 6 * m.natAbs := by
    apply (h.single_le b n).trans
    have en : c.proj (single b n) = w - c.proj (single a m) := by rw [← e, add_sub_cancel_left]
    rw [en]
    exact (mass_sub ..).trans (Nat.add_le_add_left (by simpa using h.mass_proj (single a m)) _)
  omega

lemma pair_le (hne : a ≠ b) (e : c.proj (single a m + single b n) = w) :
    m.natAbs + n.natAbs ≤ 8 * mass w := by
  by_cases hx : (c.proj (single a 1)).support ⊆ (c.proj (single b 1)).support
  · rw [add_comm]
    rw [add_comm] at e
    exact h.pair_le_aux (fun hy => hne (h.column_unique (Subset.antisymm hx hy))) e
  · exact h.pair_le_aux hx e

lemma single_eq_zero (he : c.proj (single a m) = 0) : m = 0 := by
  have hn := h.single_le a m
  rw [he, mass_zero] at hn
  omega

lemma single_unique (e : c.proj (single a m) = c.proj (single b n)) :
    m = n ∧ (m ≠ 0 → a = b) := by
  by_cases he : a = b
  · subst b
    refine ⟨sub_eq_zero.mp (h.single_eq_zero (a := a) ?_), fun _ => rfl⟩
    rw [Finsupp.single_sub, proj_sub, e, sub_self]
  · have hn := h.pair_le he (m := m) (n := -n) (w := 0)
      (by rw [proj_add, Finsupp.single_neg, proj_neg, e, add_neg_cancel])
    rw [mass_zero] at hn
    omega

lemma single_mem (hw : w.support ⊆ ins ∪ outs) (hm : m ≠ 0)
    (e : c.proj w = c.proj (single a m)) : a ∈ ins ∪ outs := by
  by_contra ha
  have hj : ∀ i ∈ c.keys, a ≠ c.pivot i := by
    rintro i hi rfl; exact ha (h.pivot_mem hi)
  have hs := support_subset_iff.mp (h.support_proj hw) a ha
  rw [e, c.proj_nonpivot hj, Finsupp.single_eq_same] at hs
  exact hm hs

end WF
end Recipe

/-! ## Balls for mass

For words of given mass over finite slots, we need an explicit finset
containing them with cardinality growing at most exponentially. We can
just use sums of atoms (one slot with coefficient ±1), allowing also
zero as padding.
-/

section Balls
open scoped Pointwise

def atoms (S : Finset Addr) : Finset Word := insert 0 (image₂ single S {1, -1})

def words (S : Finset Addr) (n : ℕ) : Finset Word := n • atoms S

lemma card_atoms (S : Finset Addr) : (atoms S).card ≤ S.card * 2 + 1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right
    ((card_image₂_le ..).trans (by simp)) 1)

lemma card_words (S : Finset Addr) (n : ℕ) : (words S n).card ≤ (S.card * 2 + 1) ^ n :=
  card_nsmul_le.trans (Nat.pow_le_pow_left (card_atoms S) n)

lemma mem_words {n : ℕ} (hw : w.support ⊆ S) (hn : mass w ≤ n) : w ∈ words S n := by
  rw [← w.sum_single]
  apply nsmul_subset_nsmul Subset.rfl (mem_insert_self ..) hn
  refine sum_hom_rel (r := fun z (m : ℕ) => z ∈ m • atoms S) (by simp) ?_
  intro a z m hz
  rw [add_smul]
  refine add_mem_add ?_ hz
  have atom : single a (w a).sign ∈ atoms S := by
    by_cases h : w a = 0
    · simp [h, atoms]
    refine mem_insert_of_mem (mem_image₂.mpr
      ⟨a, hw (Finsupp.mem_support_iff.mpr h), _, ?_, rfl⟩)
    rw [mem_insert, mem_singleton]
    simpa [h] using Int.sign_trichotomy (w a)
  simpa only [Finsupp.smul_single, nsmul_eq_mul, mul_comm _ (w a).sign, Int.sign_mul_natAbs]
    using (nsmul_mem_nsmul (n := (w a).natAbs) atom)

end Balls

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far
