module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Edge

/-!
# Filling tables

A tile specifying just one anchor sign entry per shape
determines a coherent table: weave differences.

In particular, can construct a coherent table at any one
arity from the smaller ones (to be its margins)
by specifying anchor signs and anchor entries only.
This permits the arity recursion with symmetric syntax.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Function (update)
open Air Mesh

variable {P Q : Type}

namespace Tile

variable (F : Tile P) (a : P → Bool)

def swivel : Shuttle (P × Bool) P := fun (p,b) _ _ _ x =>
  if b = a p then Combo.keep p x
  else ⟨_,.sub (.single (.drop x)) (.single (.keep p x))⟩

def fill : Table P := F.weave (swivel a)

variable (s : Finset ℕ) (p : ℕ → P)

lemma fill_base : (F.fill a).rows s p (a ∘ p) = F.see s p := by
  funext D k w x
  rw [rows,fill,see_weave]
  simp only [pair,Function.comp_apply,swivel,↓reduceIte, Combo.plain]
  rfl

lemma fill_even : (F.fill a).Even s p := by
  refine ⟨fun h => Tile.see_congr _ (fun i hi => Prod.ext rfl (h i hi)), ?_⟩
  intro i hi ε
  funext D k w x z
  simp only [rows,drop,fill, Pi.add_apply, see_weave]
  rw [bag_erase hi,bag_erase hi,Combo.tuck_first, Combo.tuck_first]


  have eq :
      bag (s.erase i) (fun j => swivel a (pair p (toggle ε i) j) D k w (x j)) =
      bag (s.erase i) (fun j => swivel a (pair p ε j) D k w (x j)) :=
    bag_congr fun j hj => by simp only [pair, toggle_ne _ (Finset.mem_erase.mp hj).1]
  rw [eq]
  generalize bag _ _ = t
  simp only [swivel,pair]
  by_cases h : ε i = a (p i)
  · simp [h,Combo.keep,Combo.call]
  · erw [ite_eq_right h,ite_eq_left (toggle_eq h)]
    simp [Combo.keep, Combo.call]


/-! ## Manipulating tiles -/

instance : Zero (Tile P) := ⟨⟨0⟩⟩

instance : Add (Tile P) := ⟨fun X Y => ⟨X.raw + Y.raw⟩⟩
instance : Sub (Tile P) := ⟨fun X Y => ⟨X.raw - Y.raw⟩⟩

lemma zero_see : (0 : Tile P).see s p = 0 := rfl
lemma add_see (G : Tile P) : (F+G).see s p = F.see s p + G.see s p := rfl
lemma sub_see (G : Tile P) : (F-G).see s p = F.see s p - G.see s p := rfl

def pull (g : Q → P) : Tile Q where
  raw D k w m := F.raw D k w (m.map fun t => (g t.1,t.2))

lemma pull_see (g : Q → P) (q) : (F.pull g).see s q = F.see s (g ∘ q) := by
  unfold pull see
  dsimp only
  simp only [map_bag,Function.comp_apply]

def select (g : Multiset P → Tile P) : Tile P where
  raw D k w m := (g (m.map Prod.fst)).raw D k w m

lemma select_see (g) : (select g).see s p = (g (bag s p)).see s p := by
  unfold select see
  dsimp only
  simp only [map_bag]

variable (T : Table P)

def entry (T : Table P) (a : P → Bool) : Tile P :=
  T.pull (fun t => (t,a t))

lemma entry_see : (T.entry a).see s p = T.rows s p (a ∘ p) := by
  rw [entry,pull_see]; rfl

def branch (g : Multiset P → Table P) : Table P :=
  select (fun m => g (m.map Prod.fst))

lemma branch_rows (g) : (branch g).rows s p = (g (bag s p)).rows s p := by
  funext ε
  rw [branch, rows, select_see, map_bag]
  rfl

/-! ## Growing a new layer -/

variable {s p}

lemma unique_rows (T' : Table P)
    (h : ∀ t ⊆ s, T.Even t p) (h' : ∀ t ⊆ s, T'.Even t p)
    {ε} (he : ∀ t ⊆ s, T.rows t p ε = T'.rows t p ε) :
    T.rows s p = T'.rows s p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    refine Edge.unique ((h _ le_rfl).change ?_) (h' _ le_rfl) (he _ le_rfl)
    intro i hi
    refine ih _ (Finset.erase_ssubset hi)
      (fun t ht => h t (ht.trans (Finset.erase_subset ..)))
      (fun t ht => h' t (ht.trans (Finset.erase_subset ..)))
      (fun t ht => he t (ht.trans (Finset.erase_subset ..)))

def capstone (n : ℕ) (T : Table P) (a : P → Bool) (F : Tile P) : Table P :=
  (select fun m => if Multiset.card m = n then F else T.entry a).fill a

/-- From an old table T, build a new layer at every shape, with
margins T, pivot depending on the shape and anchor tile F. -/
def grow (T : Table P) (pivot : Multiset P → P → Bool) (F : Tile P) : Table P :=
  branch (fun m => capstone (Multiset.card m) T (pivot m) F)

variable (pivot : Multiset P → P → Bool)

variable (s p) in
lemma grow_base : (T.grow pivot F).rows s p (pivot (bag s p) ∘ p) = F.see s p := by
  rw [grow,branch_rows,capstone,fill_base,select_see,ite_eq_left rfl]

lemma grow_edge (h : ∀ t, t ⊂ s → T.Even t p) :
    Edge s ((T.grow pivot F).rows s p) (fun i => T.rows (s.erase i) p) := by
  rw [grow,branch_rows,card_bag, capstone]
  refine Edge.change (fill_even ..) ?_
  intro i hi
  refine unique_rows _ _ (fun _ _ => fill_even ..)
    (fun t ht => h t (lt_of_le_of_lt ht (Finset.erase_ssubset hi)))
    (ε := pivot (bag s p) ∘ p) ?_
  intro t ht
  have lt := Finset.card_lt_card (lt_of_le_of_lt ht (Finset.erase_ssubset hi))
  rw [fill_base,select_see,card_bag,ite_eq_right lt.ne,entry_see]

end Tile

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
