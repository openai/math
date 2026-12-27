module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.IIDBlock

/-!
# Column transposition

Two-register shuffles, in particular the permutation transposing a bit of
the copy index with the bit indexing the two registers. Its action on tensor squares
defines the replica condition in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Ad/IIDTiny.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Block

open H.Row

abbrev Pos (l : ℝ) := Bool × Copy l

variable (lam : ℕ → ℝ) {X Y : Type}

/-- Select a word of a pair; false = first. -/
def pick (x : X × X) (b : Bool) : X := if b then x.2 else x.1
@[simp] theorem pick_false (x : X × X) : pick x false = x.1 := rfl
@[simp] theorem pick_true (x : X × X) : pick x true = x.2 := rfl

theorem pick_ext {x y : X × X} (h : ∀ b, pick x b = pick y b) : x = y :=
  Prod.ext (h false) (h true)

variable [Finite X] [Finite Y]

variable (X) in
/-- Read a pair of registers as one word. -/
def weft (i : ℕ) : (reg lam X * reg lam X) i ≃ (Pos (lam i) → X) where
  toFun x p := pick x p.1 p.2
  invFun f := (fun j => f (false,j), fun j => f (true,j))
  left_inv _ := rfl
  right_inv _ := funext fun ⟨b,_⟩ => by cases b <;> rfl

theorem weft_apply (i : ℕ) (x) (p) :
    weft lam X i x p = pick x p.1 p.2 := rfl

@[simp] theorem pick_weft_symm (i : ℕ) (f) (b) (j) :
    pick ((weft lam X i).symm f) b j = f (b,j) := by cases b <;> rfl

variable (X) in
/-- Shuffle a pair of registers, covariant in positions. -/
def shuffle (r : ∀ i, Equiv.Perm (Pos (lam i))) :
    Reindex (reg lam X * reg lam X) (reg lam X * reg lam X) :=
  fun i => (weft lam X i).trans
    ((Equiv.arrowCongr (r i) (.refl X)).trans (weft lam X i).symm)

variable (r : ∀ i, Equiv.Perm (Pos (lam i)))

@[simp] theorem weft_shuffle (i : ℕ) (x) (p) :
    weft lam X i (shuffle lam X r i x) p =
      weft lam X i x ((r i).symm p) := by simp [shuffle]

theorem shuffle_symm :
    (shuffle lam X r).symm = shuffle lam X (fun i => (r i).symm) := rfl

@[simp] theorem weft_shuffle_symm (i : ℕ) (x) (p) :
    weft lam X i ((shuffle lam X r i).symm x) p =
      weft lam X i x (r i p) := weft_shuffle lam (fun i => (r i).symm) ..

theorem weft_map (i : ℕ) (x) (f : X → Y) (p) :
    weft lam Y i (f ∘ x.1, f ∘ x.2) p = f (weft lam X i x p) := by
  rcases p with ⟨(_|_),_⟩ <;> rfl

theorem shuffle_map (i : ℕ) (x) (f : X → Y) :
    shuffle lam Y r i (f ∘ x.1, f ∘ x.2) =
      (f ∘ (shuffle lam X r i x).1, f ∘ (shuffle lam X r i x).2) := by
  apply (weft lam Y i).injective
  funext p
  erw [weft_shuffle, weft_map, weft_map lam i (shuffle lam X r i x) f, weft_shuffle]

section Columns

open Function

variable (l : ℝ)

/-- Transpose a column and the twin bit. -/
def transpose (k : ℕ) : Equiv.Perm (Pos l) :=
  if h : k < columns l then
    let j := (⟨k, h⟩ : Fin (columns l))
    let f : Pos l → Pos l := fun p =>
      (p.2.1 j, (update p.2.1 j p.1, p.2.2))
    (show Involutive f from fun p => by simp [f]).toPerm
  else .refl _

@[simp] theorem transpose_symm (k : ℕ) :
    (transpose l k).symm = transpose l k := by
  unfold transpose; split <;> rfl

end Columns

variable (X) in
/-- Twin transposition. -/
def twinSwap (k : ℕ) : Reindex (reg lam X * reg lam X) (reg lam X * reg lam X) :=
  shuffle lam X (fun i => transpose (lam i) k)

@[simp] theorem weft_twinSwap (k i : ℕ) (x) (p) :
    weft lam X i (twinSwap lam X k i x) p =
      weft lam X i x (transpose (lam i) k p) := by simp [twinSwap]

@[simp] theorem twinSwap_symm (k : ℕ) :
    (twinSwap lam X k).symm = twinSwap lam X k := by
  simp [twinSwap, shuffle_symm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Block
