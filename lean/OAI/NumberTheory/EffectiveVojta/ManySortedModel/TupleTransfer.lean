module

public import OAI.NumberTheory.EffectiveVojta.FiniteTuples
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translation

/-!
# Transfer of finite tuples

For a fixed type family `A`, a single event identifies external finite tuples
in `M.ty A` with internal lists of standard length, uniformly in the length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (A B : Fam C)

def length_list : Event fun M : ManySortedModel C => ∀ l : List (M.ty A),
    M.llength (M.list l) = (l.length : M.N) := by
  at_generic M =>
    intro l
    induction l with
    | nil => rw [list_nil]; transfer; intro; rfl
    | cons x xs ih =>
      rw [List.length_cons, list_cons]
      revert ih
      transfer
      exact fun _ _ _ _ h => congrArg Nat.succ h

def list_injective : Event fun M : ManySortedModel C => Function.Injective (M.list (A := A)) := by
  at_generic M =>
    intro l
    induction l with
    | nil =>
      rintro (_ | ⟨y, ys⟩)
      · exact fun _ => rfl
      · intro h
        exfalso
        rw [list_nil, list_cons] at h
        revert h
        transfer; simp
    | cons x xs ih =>
      rintro (_ | ⟨y, ys⟩) h
      · rw [list_nil, list_cons] at h
        exfalso; revert h; transfer; simp
      · rw [list_cons, list_cons] at h
        have hh : x = y ∧ M.list xs = M.list ys := by
          revert h; transfer
          exact fun _ _ _ _ _ => List.cons.inj
        obtain ⟨rfl, h'⟩ := hh
        rw [ih h']

def exists_list : Event fun M : ManySortedModel C => ∀ (n : ℕ) (l : M.ty A.list),
    M.llength l = (n : M.N) →
    ∃ xs : List (M.ty A), xs.length = n ∧ M.list xs = l := by
  at_generic M =>
    intro n
    induction n with
    | zero =>
      intro l h
      refine ⟨[], rfl, ?_⟩
      rw [list_nil]
      revert h; transfer
      exact fun _ _ h => (List.length_eq_zero_iff.mp h).symm
    | succ n ih =>
      intro l h
      have hh : ∃ x l', M.lcons x l' = l ∧ M.llength l' = (n : M.N) := by
        revert h; transfer
        exact fun _ _ _ => List.length_eq_succ_iff.mp
      obtain ⟨x, l', rfl, hl'⟩ := hh
      obtain ⟨xs, hn, rfl⟩ := ih l' hl'
      exact ⟨x :: xs, by rw [List.length_cons, hn], M.list_cons x xs⟩

def mem_list : Event fun M : ManySortedModel C => ∀ (x : M.ty A) (l : List (M.ty A)),
    M.lmem x (M.list l) ↔ x ∈ l := by
  at_generic M =>
    intro x l
    induction l with
    | nil => rw [List.mem_nil_iff, list_nil]; transfer; simp
    | cons y ys ih =>
      rw [List.mem_cons, ← ih, list_cons]
      transfer
      exact fun _ _ _ _ => List.mem_cons

def append_list : Event fun M : ManySortedModel C => ∀ xs ys : List (M.ty A),
    M.lappend (M.list xs) (M.list ys) = M.list (xs ++ ys) := by
  at_generic M =>
    intro xs ys
    induction xs with
    | nil => rw [List.nil_append, list_nil]; transfer; simp
    | cons x xs ih =>
      rw [List.cons_append, list_cons, list_cons, ← ih]
      transfer; simp

def map_list : Event fun M : ManySortedModel C => ∀ (f : M.ty (A ⟶ₛ B)) (l : List (M.ty A)),
    M.lmap f (M.list l) = M.list (l.map f) := by
  at_generic M =>
    intro f l
    induction l with
    | nil => rw [List.map_nil, list_nil, list_nil]; transfer; simp
    | cons x xs ih =>
      rw [List.map_cons, list_cons, list_cons, ← ih]
      transfer; simp

def getD_list : Event fun M : ManySortedModel C => ∀ (l : List (M.ty A)) (i : ℕ) (d : M.ty A),
    M.lgetD (M.list l) (i : M.N) d = l.getD i d := by
  at_generic M =>
    intro l
    induction l with
    | nil => intro i d; rw [List.getD_nil, list_nil]; transfer; simp
    | cons x xs ih =>
      intro i d
      cases i with
      | zero =>
        rw [List.getD_cons_zero, list_cons]
        transfer
        exact fun _ _ _ _ => List.getD_cons_zero
      | succ i =>
        rw [List.getD_cons_succ, ← ih, list_cons]
        transfer
        exact fun _ _ _ _ _ => List.getD_cons_succ

def pack_apply : Event fun M : ManySortedModel C => ∀ (d : M.ty A) {n : ℕ} (f : Fin n → M.ty A) (i : Fin n),
    M.pack d f (i.val : M.N) = f i := by
  at_generic M =>
    intro d n f i
    have : M.lgetD (M.list (List.ofFn f)) (i.val : M.N) d = f i := by
      have hi : i.val < (List.ofFn f).length := by rw [List.length_ofFn]; exact i.isLt
      rw [here% (getD_list A), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem_ofFn]
      rfl
    rw [← this]
    transfer; intros; rfl

def sum_list [∀ c, Add (A c)] [∀ c, Zero (A c)] :
    Event fun M : ManySortedModel C => ∀ l : List (M.ty A),
      M.lsum (M.list l) = l.sum := by
  at_generic M =>
    intro l
    induction l with
    | nil => rw [List.sum_nil, list_nil]; transfer; intro; rfl
    | cons x xs ih =>
      rw [List.sum_cons, ← ih, list_cons]
      transfer
      exact fun _ _ _ => List.sum_cons

def prod_list [∀ c, Mul (A c)] [∀ c, One (A c)] :
    Event fun M : ManySortedModel C => ∀ l : List (M.ty A),
      M.lprod (M.list l) = l.prod := by
  at_generic M =>
    intro l
    induction l with
    | nil => rw [List.prod_nil, list_nil]; transfer; intro; rfl
    | cons x xs ih =>
      rw [List.prod_cons, ← ih, list_cons]
      transfer
      exact fun _ _ _ => List.prod_cons

def list_range (C : Type u) : Event fun M : ManySortedModel C => ∀ n : ℕ,
    M.lrange (n : M.N) = M.list ((List.range n).map (fun i : ℕ => (i : M.N))) := by
  at_generic M =>
    intro n
    induction n with
    | zero => rw [List.range_zero, List.map_nil, list_nil]; transfer; intro; rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← here% (append_list .nat), ← ih,
        List.map_cons, List.map_nil, list_cons, list_nil]
      transfer
      exact fun _ _ => List.range_succ

/-- Sum up to a standard numeral. The RHS is definitionally
a `Finset` sum when a compatible additive commutative monoid instance
is available (operations definitionally the same). -/
def sum_range [∀ c, Add (A c)] [∀ c, Zero (A c)] :
    Event fun M : ManySortedModel C => ∀ (n : ℕ) (f : M.ty (.nat ⟶ₛ A)),
      M.lsumRange (n : M.N) f = ((List.range n).map fun i : ℕ => f (i : M.N)).sum := by
  at_generic M =>
    intro n f
    unfold lsumRange
    rw [here% (list_range C), here% (map_list .nat A), here% (sum_list A)]
    rw [List.map_map]; rfl

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
