module

public import OAI.Geometry.Langlands.EF.Shrink.Links

/-!
# EF Shrink: operations on row-links
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Links

open Page

variable {s : Scale} {S T : Type}

theorem flip_src_src (l : Links s S) (a) :
    l.flip.src (l.src a) = a := by
  rcases a with ⟨⟨v, r⟩, i⟩
  simp [src, flip]

theorem src_flip_src (l : Links s S) (a) :
    l.src (l.flip.src a) = a := by
  rcases a with ⟨⟨v, r⟩, i⟩
  simp [src, flip]

/-- Idle links on a set of slots. -/
def emptyL : Links s S where
  pull := Equiv.refl _
  mask _ := 0

theorem src_emptyL (a : Cell s × S) : emptyL.src a = a := by
  simp [src, emptyL]

/-- Independent sets of slots in parallel. -/
def addL (l : Links s S) (r : Links s T) : Links s (S ⊕ T) where
  pull :=
    let e := Equiv.prodSumDistrib (Node s) S T
    e.trans ((l.pull.sumCongr r.pull).trans e.symm)
  mask
    | (v, .inl i) => l.mask (v, i)
    | (v, .inr j) => r.mask (v, j)

variable (l : Links s S) (r : Links s T)

theorem pull_addL_inl (v i) : (l.addL r).pull (v, .inl i) =
    ((l.pull (v, i)).1, .inl (l.pull (v, i)).2) := rfl

theorem pull_addL_inr (v i) : (l.addL r).pull (v, .inr i) =
    ((r.pull (v, i)).1, .inr (r.pull (v, i)).2) := rfl

theorem mask_addL_inl (v i) : (l.addL r).mask (v, .inl i) = l.mask (v, i) := rfl

theorem mask_addL_inr (v i) : (l.addL r).mask (v, .inr i) = r.mask (v, i) := rfl

theorem src_addL_inl (v i) : (l.addL r).src (v, .inl i) =
    ((l.src (v, i)).1, .inl (l.src (v, i)).2) := rfl

theorem src_addL_inr (v i) : (l.addL r).src (v, .inr i) =
    ((r.src (v, i)).1, .inr (r.src (v, i)).2) := rfl

end Links

/-!
## Walks

Build one set of links gathering an entire bounded-radius neighborhood.
Words of input slots are themselves slots: the output retains the word of output slots
along the way, to get a permutation. We also track commutation with symmetries of cells.
-/

namespace Links

open Page

variable {s : Scale} {S T : Type}

/-- Two-step paths. -/
def chain (l : Links s S) (r : Links s T) : Links s (S × T) where
  pull := {
    toFun a :=
      let b := l.pull (a.1, a.2.1)
      let c := r.pull (b.1, a.2.2)
      (c.1, b.2, c.2)
    invFun a :=
      let c := r.pull.symm (a.1, a.2.2)
      let b := l.pull.symm (c.1, a.2.1)
      (b.1, b.2, c.2)
    left_inv a := by simp
    right_inv a := by simp }
  mask a := l.mask (a.1, a.2.1) + r.mask ((l.pull (a.1, a.2.1)).1, a.2.2)

variable {l : Links s S} {r : Links s T}

theorem pull_chain (l : Links s S) (r : Links s T) (v i j) :
    (l.chain r).pull (v, i, j) =
      let b := l.pull (v, i)
      let c := r.pull (b.1, j)
      (c.1, b.2, c.2) := rfl

theorem src_chain (l : Links s S) (r : Links s T) (v i j) :
    (l.chain r).src (v, i, j) =
      let b := l.src (v, i)
      let c := r.src (b.1, j)
      (c.1, b.2, c.2) := by
  simp only [src, add_assoc]
  rfl

def Symmetric (l : Links s S) (τ : Cell s → Cell s) : Prop :=
  ∀ v i, l.src (τ v, i) = (τ (l.src (v, i)).1, (l.src (v, i)).2)

namespace Symmetric

variable {τ : Cell s → Cell s}

theorem flip (h : l.Symmetric τ) : l.flip.Symmetric τ := by
  intro v i
  rw [← flip_src_src l (τ (l.flip.src (v, i)).1, _), h]
  simp only [Prod.mk.eta, src_flip_src]

theorem emptyL : (emptyL : Links s S).Symmetric τ := by
  intro v i; simp only [src_emptyL]

theorem addL (hl : l.Symmetric τ) (hr : r.Symmetric τ) : (l.addL r).Symmetric τ := by
  intro v i
  cases i
  · rw [src_addL_inl, src_addL_inl, hl]
  · rw [src_addL_inr, src_addL_inr, hr]

theorem chain (hl : l.Symmetric τ) (hr : r.Symmetric τ) : (l.chain r).Symmetric τ := by
  rintro v ⟨i, j⟩
  unfold Links.Symmetric at hl hr
  simp only [src_chain, hl, hr]

end Symmetric

/-- Slot names: words of length at most the indicated radius. -/
def Paths (S : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Unit ⊕ S × Paths S n

instance pathsFintype [Fintype S] : ∀ n, Fintype (Paths S n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI : Fintype (Paths S n) := pathsFintype n
    inferInstanceAs (Fintype (Unit ⊕ S × Paths S n))

def Paths.nil {n} : Paths S n :=
  match n with
  | 0 => ()
  | _+1 => Sum.inl ()

def Paths.cons {n} (i : S) (w : Paths S n) : Paths S (n+1) :=
  Sum.inr (i, w)

def walks (l : Links s S) : (n : ℕ) → Links s (Paths S n)
  | 0 => emptyL
  | n+1 => emptyL.addL (l.chain (walks l n))

theorem walk_nil (l : Links s S) (n) (v) :
    ((l.walks n).src (v, Paths.nil)).1 = v := by
  cases n <;> exact congrArg Prod.fst (src_emptyL (v, ()))

theorem walk_cons (l : Links s S) (n) (v i w) :
    ((l.walks (n+1)).src (v, Paths.cons i w)).1 =
      ((l.walks n).src ((l.src (v, i)).1, w)).1 := by
  exact congrArg Prod.fst (src_chain l (l.walks n) v i w)

theorem Symmetric.walks {τ : Cell s → Cell s} (h : l.Symmetric τ) (n : ℕ) :
    (l.walks n).Symmetric τ := by
  induction n with
  | zero => exact Symmetric.emptyL
  | succ _ ih => exact Symmetric.emptyL.addL (h.chain ih)

end Links

end OAI.Geometry.Langlands.EF.Shrink
