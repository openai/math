module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Deck.DeckBoards
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Growth

/-!
# Ambient indices for the shuffle model

A stage gives the semantics at each scale: indices live on finite boards,
with an action of the ambient order group and finite fibers. Tensor indices
are simply pairs on disjoint boards. To specialize to one matrix realization,
retain the indices on the standard boards of each weight.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Deck

open scoped Classical
variable {B : Type}

/-- Family finite of polynomial size. -/
def Limited (I : ℕ+ → Type) : Prop := (∀ K, Finite (I K)) ∧ SizeBD I

namespace Limited

variable {I J : ℕ+ → Type}

lemma const (α : Type) [Finite α] : Limited (fun _ => α) :=
  ⟨fun _ => inferInstance, .const α⟩

lemma of_injective (h : Limited J) (f : ∀ K, I K → J K)
    (hi : ∀ K, Function.Injective (f K)) : Limited I :=
  have := h.1
  ⟨fun K => Finite.of_injective _ (hi K),
    h.2.mono (fun K => Nat.card_le_card_of_injective _ (hi K))⟩

lemma sum (h : Limited I) (g : Limited J) : Limited (fun K => I K ⊕ J K) :=
  have _ := h.1
  have _ := g.1
  ⟨fun _ => inferInstance, h.2.sum g.2⟩

lemma prod (h : Limited I) (g : Limited J) : Limited (fun K => I K × J K) :=
  have _ := h.1
  have _ := g.1
  ⟨fun _ => inferInstance, h.2.prod g.2⟩

end Limited

/-- Index semantics. -/
structure Stage (B : Type) where
  idx : ℕ+ → Type
  board : ∀ {K}, idx K → Board B
  act : ∀ {K}, Shift B → idx K → idx K
  act_one {K} (i : idx K) : act 1 i = i
  act_mul {K} (e f : Shift B) (i : idx K) : act (e * f) i = act e (act f i)
  board_act {K} (e : Shift B) (i : idx K) : board (act e i) = move e (board i)
  act_eq {K} (e f : Shift B) (i : idx K) :
    move e (board i) = move f (board i) → act e i = act f i
  weights : ∃ s : Finset (Multiset B), ∀ K (i : idx K), weight (board i) ∈ s
  limited (s : Board B) : Limited (fun K => {i : idx K // board i ⊆ s})

namespace Stage

attribute [simp] act_one board_act

variable (X Y Z : Stage B) {K : ℕ+}

@[simp] lemma inv_act (e : Shift B) (i : X.idx K) : X.act e⁻¹ (X.act e i) = i := by
  simp [← act_mul]

@[simp] lemma act_inv (e : Shift B) (i : X.idx K) : X.act e (X.act e⁻¹ i) = i := by
  simp [← act_mul]

def action (e : Shift B) : Equiv.Perm (X.idx K) where
  toFun := X.act e
  invFun := X.act e⁻¹
  left_inv := X.inv_act e
  right_inv := X.act_inv e

@[simp] lemma act_inj (e : Shift B) (i j : X.idx K) : X.act e i = X.act e j ↔ i = j :=
  (X.action e).apply_eq_iff_eq

lemma finite_fiber (s : Board B) : {i : X.idx K | X.board i = s}.Finite :=
  have : Finite {i : X.idx K // X.board i ⊆ s} := (X.limited s).1 K
  (Set.finite_coe_iff.mp this).subset (fun _ h => le_of_eq h)

def Normal (s : Board B) : Prop := s = standard (weight s)

lemma normal_std (w : Multiset B) : Normal (standard w) := by simp [Normal]

/-- Finite set of representatives at each scale. -/
@[ext] structure I (K : ℕ+) where
  val : X.idx K
  normal : Normal (X.board val)

lemma limited_I : Limited X.I := by
  obtain ⟨s,hs⟩ := X.weights
  exact (X.limited (s.biUnion standard)).of_injective
    (fun K i => ⟨i.val, by rw [i.normal]; exact Finset.subset_biUnion_of_mem _ (hs ..)⟩)
    (fun _ _ _ h => I.ext (congrArg Subtype.val h))

instance (K : ℕ+) : Fintype (X.I K) :=
  have := X.limited_I.1 K
  Fintype.ofFinite _

/-- Canonicalization under order symmetry. -/
def norm (i : X.idx K) : X.I K where
  val := X.act (enter (X.board i))⁻¹ i
  normal := by
    rw [board_act, Normal, weight_move]
    exact ((congrArg (move _) (enter_move (X.board i) rfl)).symm.trans (inv_move ..))

@[simp] lemma norm_val (i : X.I K) : X.norm i.val = i := by
  apply I.ext
  change X.act _ _ = _
  conv => rhs; rw [← X.act_one i.val]
  apply act_eq
  rw [move_one]
  exact ((congrArg (move _) (enter_move (X.board i.val) rfl)).symm.trans
    ((inv_move ..).trans i.normal.symm))

@[simp] lemma board_norm (i : X.idx K) :
    X.board (X.norm i).val = standard (weight (X.board i)) := by
  rw [(X.norm i).normal]
  simp [norm]

@[simp] lemma norm_act (e : Shift B) (i : X.idx K) :
    X.norm (X.act e i) = X.norm i := by
  have he : X.board (X.norm (X.act e i)).val = X.board (X.norm i).val := by simp
  apply I.ext
  simp only [norm,← act_mul] at he ⊢
  exact X.act_eq _ _ _ (by simpa only [board_act] using he)

/-! ### Constructors -/

@[instance_reducible]
def constant (A : ℕ+ → Type) (h : Limited A) : Stage B where
  idx := A
  board _ := ∅
  act _ i := i
  act_one _ := rfl
  act_mul _ _ _ := rfl
  board_act _ _ := rfl
  act_eq _ _ _ _ := rfl
  weights := ⟨{0}, by simp⟩
  limited _ := h.of_injective (fun _ => Subtype.val) (fun _ => Subtype.val_injective)

def constI (A : ℕ+ → Type) (h : Limited A) (K : ℕ+) :
    A K ≃ (constant (B := B) A h).I K where
  toFun i := ⟨i, by change Normal ∅; simp [Normal]⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible] def unit : Stage B := constant _ (Limited.const Unit)
@[instance_reducible] def zero : Stage B := constant _ (Limited.const Empty)

@[instance_reducible] def reg : Stage B :=
  constant (fun K => Fin K.val) ⟨fun _ => inferInstance,.fin⟩

@[instance_reducible]
def bath (b : B) : Stage B where
  idx _ := ℚ
  board q := {(b,q)}
  act e q := e b q
  act_one _ := rfl
  act_mul _ _ _ := rfl
  board_act _ _ := rfl
  act_eq e f i h := congrArg Prod.snd (slot_eq e f _ h (Finset.mem_singleton_self _))
  weights := ⟨{{b}}, by simp⟩
  limited s := (Limited.const s).of_injective
    (fun _ i => ⟨(b,i.val), i.prop (Finset.mem_singleton_self _)⟩)
    (fun _ _ _ h => Subtype.ext (congrArg (fun (x : s) => x.val.2) h))

@[instance_reducible]
def bathI (b : B) (K : ℕ+) : Unique ((bath b).I K) :=
  let h := (weight_eq_singleton _ b).mp (weight_standard {b})
  { default := ⟨h.choose, h.choose_spec.symm⟩
    uniq := fun i => I.ext (congrArg Prod.snd
      (Finset.singleton_injective (i.normal.trans h.choose_spec))) }

set_option backward.isDefEq.respectTransparency.types false in
/-- Disjoint union of indices. -/
@[instance_reducible]
def plus : Stage B where
  idx K := X.idx K ⊕ Y.idx K
  board := Sum.elim X.board Y.board
  act e := Sum.map (X.act e) (Y.act e)
  act_one i := by cases i <;> simp
  act_mul _ _ i := by cases i <;> simp [act_mul]
  board_act _ i := by cases i <;> simp
  act_eq _ _ i h := by
    cases i with
    | inl => exact congrArg _ (X.act_eq _ _ _ h)
    | inr => exact congrArg _ (Y.act_eq _ _ _ h)
  weights := by
    obtain ⟨s,hs⟩ := X.weights
    obtain ⟨t,ht⟩ := Y.weights
    exact ⟨s ∪ t, fun K i => by cases i <;> simp [hs,ht]⟩
  limited s := ((X.limited s).sum (Y.limited s)).of_injective
    (fun _ => fun
      | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
      | ⟨.inr i,h⟩ => .inr ⟨i,h⟩)
    (by rintro _ ⟨(_|_),_⟩ ⟨(_|_),_⟩ <;> simp)

@[instance_reducible] def plusI (K : ℕ+) : X.I K ⊕ Y.I K ≃ (X.plus Y).I K where
  toFun := Sum.elim (fun i => ⟨.inl i.val,i.normal⟩) (fun i => ⟨.inr i.val,i.normal⟩)
  invFun
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr i,h⟩ => .inr ⟨i,h⟩
  left_inv i := by cases i <;> rfl
  right_inv := by rintro ⟨(_|_),_⟩ <;> rfl

/-- Pair on disjoint boards. -/
@[ext] structure Pair (K : ℕ+) where
  l : X.idx K
  r : Y.idx K
  disj : Disjoint (X.board l) (Y.board r)

/-- External tensor. -/
@[instance_reducible]
def tensor : Stage B where
  idx := Pair X Y
  board i := X.board i.l ∪ Y.board i.r
  act e i := ⟨X.act e i.l,Y.act e i.r,by simpa using i.disj⟩
  act_one i := Pair.ext (X.act_one _) (Y.act_one _)
  act_mul _ _ _ := Pair.ext (X.act_mul ..) (Y.act_mul ..)
  board_act _ _ := by simp
  act_eq e f i h := Pair.ext
    (X.act_eq _ _ _ (move_eq e f _ _ h Finset.subset_union_left))
    (Y.act_eq _ _ _ (move_eq e f _ _ h Finset.subset_union_right))
  weights := by
    obtain ⟨s,hs⟩ := X.weights
    obtain ⟨t,ht⟩ := Y.weights
    refine ⟨s.image₂ (· + ·) t, fun _ i => ?_⟩
    rw [weight_union _ _ i.disj]
    exact Finset.mem_image₂_of_mem (hs ..) (ht ..)
  limited s := ((X.limited s).prod (Y.limited s)).of_injective
    (fun _ i => (⟨i.val.l, Finset.Subset.trans Finset.subset_union_left i.prop⟩,
      ⟨i.val.r, Finset.Subset.trans Finset.subset_union_right i.prop⟩))
    (by intro _ i j h; simp at h; exact Subtype.ext (Pair.ext h.1 h.2))

end Stage
end Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
