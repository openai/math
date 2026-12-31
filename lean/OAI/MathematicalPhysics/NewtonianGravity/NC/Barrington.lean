module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Index
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.Order

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.Barrington

variable {A B I J G : Type*} [Group G]

/-- Reverse product (later factors on the left). -/
def rprod (v : A → G) (w : List A) : G := (w.reverse.map v).prod

@[simp]
theorem rprod_nil (v : A → G) : rprod v [] = 1 := rfl

theorem rprod_append (v : A → G) (w w' : List A) :
    rprod v (w ++ w') = rprod v w' * rprod v w := by
  rw [rprod, List.reverse_append, List.map_append, List.prod_append]
  rfl

@[simp]
theorem rprod_singleton (v : A → G) (a : A) : rprod v [a] = v a := by
  rw [rprod, List.reverse_singleton, List.map_singleton, List.prod_singleton]

theorem rprod_cons (v : A → G) (a : A) (w : List A) :
    rprod v (a :: w) = rprod v w * v a := by
  rw [← List.singleton_append, rprod_append, rprod_singleton]

theorem rprod_flatMap (v : B → G) (w : List A) (f : A → List B) :
    rprod v (w.flatMap f) = rprod (fun a => rprod v (f a)) w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.flatMap_cons, rprod_append, ih, rprod_cons]

theorem rprod_map (v : B → G) (w : List A) (f : A → B) :
    rprod v (w.map f) = rprod (fun a => v (f a)) w := by
  rw [rprod, ← List.map_reverse, List.map_map]
  rfl

theorem rprod_one (w : List A) : rprod (fun _ => (1 : G)) w = 1 :=
  List.prod_map_one

theorem rprod_replicate (v : A → G) (n : ℕ) (a : A) :
    rprod v (List.replicate n a) = v a ^ n := by
  rw [rprod, List.reverse_replicate, List.map_replicate, List.prod_replicate]

/-- Instruction conditioned by a single bit; `none` means unconditional. -/
def select (v : A → G) (x : I → Bool) (s : Option I × A) : G :=
  if s.1.elim true x then v s.2 else 1

theorem select_none (v : A → G) (x : I → Bool) (a : A) :
    select v x (none, a) = v a := rfl

theorem select_some (v : A → G) (x : I → Bool) (i : I) (a : A) :
    select v x (some i, a) = if x i then v a else 1 := rfl

def relabel (f : I → J) (s : Option I × A) : Option J × A :=
  (s.1.map f, s.2)

theorem select_relabel (v : A → G) (x : J → Bool) (f : I → J) (s : Option I × A) :
    select v x (relabel f s) = select v (fun i => x (f i)) s := by
  rcases s with ⟨_ | _, _⟩ <;> rfl

theorem rprod_control (v : A → G) (x : I → Bool) (i : I) (w : List A) :
    rprod (select v x) (w.map fun a => (some i, a)) =
      if x i then rprod v w else 1 := by
  simp only [rprod_map, select_some]
  cases x i
  · exact rprod_one w
  · rfl

/-! ## NAND rule -/

/-- Hypotheses on an alphabet. For (finite) such alphabets,
`Ready.compile` compiles circuits into words. -/
structure Ready (v : A → G) : Prop where
  one : ∃ a, v a = 1
  inv : ∀ a, ∃ b, v b = (v a)⁻¹
  comm : ∀ a, ∃ p ∈ Subgroup.closure (Set.range v), ∃ q ∈ Subgroup.closure (Set.range v),
    v a = p * q * p⁻¹ * q⁻¹

namespace Ready
variable {v : A → G} (h : Ready v)

def pad : A := h.one.choose

theorem pad_spec : v h.pad = 1 := h.one.choose_spec

include h in
theorem represent {g : G} (hg : g ∈ Subgroup.closure (Set.range v)) :
    ∃ w w', rprod v w = g ∧ rprod v w' = g⁻¹ := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨a, rfl⟩ := hg
    obtain ⟨b, hb⟩ := h.inv a
    exact ⟨[a], [b], rprod_singleton .., (rprod_singleton ..).trans hb⟩
  | one => exact ⟨[], [], rfl, inv_one.symm⟩
  | inv g _ ih =>
    obtain ⟨w, w', hw, hw'⟩ := ih
    rw [inv_inv]
    exact ⟨w', w, hw', hw⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x, x', hx, hx'⟩ := ha
    obtain ⟨y, y', hy, hy'⟩ := hb
    exact ⟨y ++ x, x' ++ y', by rw [rprod_append, hx, hy],
      by rw [rprod_append, hx', hy', mul_inv_rev]⟩

include h in
/-- A two-query-input template for NAND (allowing the two inputs to be queried
multiple times). If the letter `a` acts as `[p,q]`, an unconditional `a` after
the conditional inverse commutator cancels exactly on input (true,true). -/
theorem exists_rule (a : A) :
    ∃ w : List (Option Bool × A), ∀ x : Bool → Bool,
      rprod (select v x) w = if !(x false && x true) then v a else 1 := by
  obtain ⟨p, hp, q, hq, hv⟩ := h.comm a
  obtain ⟨u, u', hu, hu'⟩ := h.represent hp
  obtain ⟨w, w', hw, hw'⟩ := h.represent hq
  refine ⟨(u'.map (some false, ·) ++ w'.map (some true, ·) ++
    u.map (some false, ·) ++ w.map (some true, ·)) ++ [(none, a)], fun x => ?_⟩
  simp only [rprod_append, rprod_control, rprod_singleton, select_none, hu, hu', hw, hw']
  cases x false <;> cases x true <;>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, mul_inv_cancel,
      Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true]
  rw [show q * (p * (q⁻¹ * p⁻¹)) = (v a)⁻¹ by simp only [hv, mul_inv_rev, inv_inv], mul_inv_cancel]

def rule (a : A) : List (Option Bool × A) :=
  (h.exists_rule a).choose

theorem rule_spec (a : A) (x : Bool → Bool) :
    rprod (select v x) (h.rule a) = if !(x false && x true) then v a else 1 :=
  (h.exists_rule a).choose_spec x

variable [Finite A]

theorem exists_factor : ∃ n : ℕ, 0 < n ∧ ∀ a, (h.rule a).length ≤ n := by
  obtain ⟨n, hn⟩ := Finite.bddAbove_range (fun a => (h.rule a).length)
  exact ⟨n + 1, Nat.succ_pos n, fun a => (hn ⟨a, rfl⟩).trans (Nat.le_succ _)⟩

/-- Expansion factor (a positive constant, independent of the circuit). -/
def factor : ℕ := h.exists_factor.choose

theorem factor_pos : 0 < h.factor := h.exists_factor.choose_spec.1

theorem length_rule (a : A) : (h.rule a).length ≤ h.factor := h.exists_factor.choose_spec.2 a

/-! ## Local expansion -/

/- Nodes of the recursive expansion are labelled by `(wire, target letter)`.
`gate` expands NAND by the above template, and handles copy or false; `raw`
also handles the special wire `none` for unconditional instructions. All
child lists are padded (in `children`) to regularize indexing. -/

def gate (op left right : ℕ) (a : A) : List (Option ℕ × A) :=
  if op = 0 then []
  else if op = 1 then [(some left, a)]
  else (h.rule a).map (relabel fun b => if b then right else left)

omit [Finite A] in
theorem select_gate (x : ℕ → Bool) (op left right : ℕ) (a : A) :
    rprod (select v x) (h.gate op left right a) =
      if Circuit.gate op (x left) (x right) then v a else 1 := by
  rw [gate, Circuit.gate]
  split
  · rfl
  split
  · rw [rprod_singleton, select_some]
  simp only [rprod_map, select_relabel, h.rule_spec]
  rfl

theorem length_gate (op left right : ℕ) (a : A) : (h.gate op left right a).length ≤ h.factor := by
  rw [gate]
  split
  · exact Nat.zero_le _
  split
  · exact h.factor_pos
  rw [List.length_map]
  exact h.length_rule a

variable (c : Circuit)

def raw (d : ℕ) (s : Option ℕ × A) : List (Option ℕ × A) :=
  s.1.elim [s] fun j =>
    if j < c.width then h.gate (c.op d j) (c.left d j) (c.right d j) s.2 else []

def children (d : ℕ) (s : Option ℕ × A) : List (Option ℕ × A) :=
  fit h.factor (none, h.pad) (h.raw c d s)

theorem length_children (d : ℕ) (s : Option ℕ × A) : (h.children c d s).length = h.factor :=
  length_fit ..

theorem length_raw (d : ℕ) (s : Option ℕ × A) : (h.raw c d s).length ≤ h.factor := by
  rcases s with ⟨_ | j, a⟩
  · exact h.factor_pos
  simp only [raw, Option.elim_some]
  split
  · exact h.length_gate ..
  · exact Nat.zero_le _

theorem select_children (x : ℕ → Bool) (d : ℕ) (s : Option ℕ × A) :
    rprod (select v (c.eval x d)) (h.children c d s) = select v (c.eval x (d + 1)) s := by
  rw [children, fit_of_le (h.length_raw ..), rprod_append, rprod_replicate,
    select_none, h.pad_spec, one_pow, one_mul]
  rcases s with ⟨_ | j, a⟩
  · exact rprod_singleton ..
  simp only [raw, Option.elim_some, select_some, Circuit.eval]
  split
  · exact h.select_gate ..
  · rfl

/-- At circuit input layer; instruction for wire (or a constant). -/
def leaf (s : Option ℕ × A) : Option ℕ × A :=
  s.1.elim s fun j => if j < c.width then s else (none, h.pad)

omit [Finite A] in
theorem select_leaf (x : ℕ → Bool) (s : Option ℕ × A) :
    select v x (h.leaf c s) = select v (c.eval x 0) s := by
  rcases s with ⟨_ | j, a⟩
  · rfl
  simp only [leaf, Option.elim_some, select_some, Circuit.eval]
  split
  · rfl
  · exact h.pad_spec

/-! ## Recursive expansion -/

def word : ℕ → (Option ℕ × A) → List (Option ℕ × A)
  | 0, s => [h.leaf c s]
  | d + 1, s => (h.children c d s).flatMap (word d)

theorem length_word (d : ℕ) (s : Option ℕ × A) : (h.word c d s).length = h.factor ^ d := by
  induction d generalizing s with
  | zero => rw [word, pow_zero]; rfl
  | succ d ih =>
    have bl : UniformBlocks (h.children c d s) (h.word c d) (h.factor ^ d) :=
      fun i _ => ih i
    rw [word, bl.length, h.length_children, pow_succ']

theorem select_word (x : ℕ → Bool) (d : ℕ) (s : Option ℕ × A) :
    rprod (select v x) (h.word c d s) = select v (c.eval x d) s := by
  induction d generalizing s with
  | zero => rw [word, rprod_singleton, select_leaf]
  | succ d ih => rw [word, rprod_flatMap, funext ih, select_children]

theorem address_word (d : ℕ) (s : Option ℕ × A) :
    ∀ b ∈ h.word c d s, ∀ j ∈ b.1, j < c.width := by
  induction d generalizing s with
  | zero =>
    rw [word]
    intro b hb
    rw [List.mem_singleton] at hb
    subst b
    rcases s with ⟨_ | j, a⟩
    · rintro _ ⟨⟩
    simp only [leaf, Option.elim_some]
    split
    · rintro _ ⟨⟩
      assumption
    · rintro _ ⟨⟩
  | succ d ih =>
    rw [word]
    intro b hb
    obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hb
    exact ih t b ht

/-! ## Prefix bound

The product up to cursor `i` consists of complete recursive blocks
(left siblings along a path from root to leaf). Each contributes only
*one* letter to the product by correctness.
-/

omit [Finite A] in
include h in
theorem letter (x : I → Bool) (s : Option I × A) :
    ∃ a, select v x s = v a := by
  rw [select]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, h.pad_spec.symm⟩

omit [Finite A] in
private theorem compress_flatMap (x : I → G) (w : B → List I) (n : ℕ)
    (full : ∀ b, ∃ a, rprod x (w b) = v a)
    (part : ∀ b i, ∃ u, u.length ≤ n ∧ rprod x ((w b).take i) = rprod v u)
    (bs : List B) (i : ℕ) :
    ∃ u, u.length ≤ n + bs.length ∧
      rprod x ((bs.flatMap w).take i) = rprod v u := by
  induction bs generalizing i with
  | nil =>
    rw [List.flatMap_nil, List.take_nil]
    exact ⟨[], Nat.zero_le _, rfl⟩
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_cons]
    rcases le_total i (w b).length with hi | hi
    · rw [List.take_append_of_le_length hi]
      obtain ⟨u, hu, he⟩ := part b i
      exact ⟨u, hu.trans (Nat.le_add_right ..), he⟩
    · obtain ⟨a, ha⟩ := full b
      obtain ⟨u, hu, he⟩ := ih (i - (w b).length)
      refine ⟨a :: u, Nat.succ_le_succ hu, ?_⟩
      rw [List.take_append, List.take_of_length_le hi, rprod_append, ha, he, rprod_cons]

theorem compress_word (x : ℕ → Bool) (d : ℕ) (s : Option ℕ × A) (i : ℕ) :
    ∃ u, u.length ≤ 1 + h.factor * d ∧
      rprod (select v x) ((h.word c d s).take i) = rprod v u := by
  induction d generalizing s i with
  | zero =>
    rw [word, Nat.mul_zero, Nat.add_zero]
    cases i with
    | zero => exact ⟨[], Nat.zero_le _, rfl⟩
    | succ i =>
      obtain ⟨a, ha⟩ := h.letter x (h.leaf c s)
      refine ⟨[a], le_rfl, ?_⟩
      rw [List.take_of_length_le (Nat.succ_pos _), rprod_singleton, rprod_singleton, ha]
  | succ d ih =>
    have full (b) : ∃ a, rprod (select v x) (h.word c d b) = v a := by
      rw [h.select_word]
      exact h.letter ..
    have q := compress_flatMap _ _ _ full ih (h.children c d s) i
    rw [length_children, add_assoc, ← Nat.mul_succ] at q
    rw [word]
    exact q

/-! ## Compiler API -/

/-- Program implementing the target letter controlled by circuit output wire `j`. -/
def compile (j : ℕ) (a : A) : List (Option ℕ × A) :=
  h.word c c.depth (some j, a)

theorem length_compile (j : ℕ) (a : A) :
    (h.compile c j a).length = h.factor ^ c.depth :=
  h.length_word ..

theorem select_compile (x : ℕ → Bool) (j : ℕ) (a : A) :
    rprod (select v x) (h.compile c j a) =
      if c.run x j then v a else 1 :=
  h.select_word ..

theorem address_compile (j : ℕ) (a : A) :
    ∀ b ∈ h.compile c j a, ∀ k ∈ b.1, k < c.width :=
  h.address_word c _ _

theorem compress_compile (x : ℕ → Bool) (j : ℕ) (a : A) (i : ℕ) :
    ∃ u, u.length ≤ 1 + h.factor * c.depth ∧
      rprod (select v x) ((h.compile c j a).take i) = rprod v u :=
  h.compress_word ..

/-- Program implementing a target word controlled by circuit output wire `j`. -/
def compileMany (j : ℕ) (w : List A) : List (Option ℕ × A) :=
  w.flatMap (h.compile c j)

theorem length_compileMany (j : ℕ) (w : List A) :
    (h.compileMany c j w).length = w.length * h.factor ^ c.depth :=
  UniformBlocks.length (fun a _ => h.length_compile c j a)

theorem select_compileMany (x : ℕ → Bool) (j : ℕ) (w : List A) :
    rprod (select v x) (h.compileMany c j w) =
      if c.run x j then rprod v w else 1 := by
  rw [compileMany, rprod_flatMap, funext (h.select_compile c x j)]
  cases c.run x j
  · exact rprod_one _
  · rfl

theorem address_compileMany (j : ℕ) (w : List A) :
    ∀ b ∈ h.compileMany c j w, ∀ k ∈ b.1, k < c.width := by
  intro b hb
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hb
  exact h.address_compile c j a b ha

theorem compress_compileMany (x : ℕ → Bool) (j : ℕ) (w : List A) (i : ℕ) :
    ∃ u, u.length ≤ 1 + h.factor * c.depth + w.length ∧
      rprod (select v x) ((h.compileMany c j w).take i) = rprod v u := by
  apply compress_flatMap _ _ _ _ (h.compress_compile c x j)
  intro b
  rw [compile, h.select_word]
  exact h.letter ..

end Ready

end OAI.MathematicalPhysics.NewtonianGravity.NC.Barrington
