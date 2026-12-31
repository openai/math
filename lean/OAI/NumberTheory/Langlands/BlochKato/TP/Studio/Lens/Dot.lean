module

import Mathlib.Data.Fintype.Prod

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Fintype.EquivFin

/-!
# Ternary channels

Part of TP Frame.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens

/-- Snapshot after `n` steps has these channels. -/
inductive Dot : ℕ → Type
  | root : Dot 0
  | l {n} (i : Dot n) : Dot (n+1)
  | r {n} (i : Dot n) : Dot (n+1)
  | b {n} (i : Dot n) : Dot (n+1)
deriving DecidableEq

variable {n : ℕ}

instance : Unique (Dot 0) := ⟨⟨.root⟩, fun i => by cases i; rfl⟩

instance : Finite (Dot n) := by
  induction n with
  | zero => infer_instance
  | succ n ih =>
    let f : Dot (n+1) → Fin 3 × Dot n
      | .l i => (0, i)
      | .r i => (1, i)
      | .b i => (2, i)
    let := Fintype.ofFinite (Dot n)
    apply Finite.of_injective f
    intro i j h
    cases i <;> cases j <;> simp_all [f]

instance : Fintype (Dot n) := Fintype.ofFinite _

/-- Degree from number of "both" steps. -/
def Dot.wt : ∀ {n}, Dot n → ℕ
  | _, .root => 0
  | _, .l i => i.wt
  | _, .r i => i.wt
  | _, .b i => i.wt + 1

variable {M : Type}

def left (x : Dot (n+1) → M) (i : Dot n) : M := x i.l
def right (x : Dot (n+1) → M) (i : Dot n) : M := x i.r
def both (x : Dot (n+1) → M) (i : Dot n) : M := x i.b
def glue (x y z : Dot n → M) : Dot (n+1) → M
  | .l i => x i
  | .r i => y i
  | .b i => z i

@[simp] lemma glue_l (x y z : Dot n → M) (i) : glue x y z i.l = x i := by rfl
@[simp] lemma glue_r (x y z : Dot n → M) (i) : glue x y z i.r = y i := by rfl
@[simp] lemma glue_b (x y z : Dot n → M) (i) : glue x y z i.b = z i := by rfl

@[simp] lemma left_glue (x y z : Dot n → M) : left (glue x y z) = x := by rfl
@[simp] lemma right_glue (x y z : Dot n → M) : right (glue x y z) = y := by rfl
@[simp] lemma both_glue (x y z : Dot n → M) : both (glue x y z) = z := by rfl
@[simp] lemma glue_parts (x : Dot (n+1) → M) : glue (left x) (right x) (both x) = x := by
  funext i; cases i <;> rfl

lemma ternary {x y : Dot (n+1) → M} (l : left x = left y) (r : right x = right y)
    (b : both x = both y) : x = y := by
  rw [← glue_parts x, l, r, b, glue_parts]

@[simp] lemma left_zero [Zero M] : left (0 : Dot (n+1) → M) = 0 := rfl
@[simp] lemma left_add [Add M] (x y : Dot (n+1) → M) :
    left (x + y) = left x + left y := rfl
@[simp] lemma left_sub [Sub M] (x y : Dot (n+1) → M) :
    left (x - y) = left x - left y := rfl
@[simp] lemma left_neg [Neg M] (x : Dot (n+1) → M) :
    left (-x) = -left x := rfl
@[simp] lemma left_smul {R : Type} [SMul R M] (r : R) (x : Dot (n+1) → M) :
    left (r • x) = r • left x := rfl

@[simp] lemma right_zero [Zero M] : right (0 : Dot (n+1) → M) = 0 := rfl
@[simp] lemma right_add [Add M] (x y : Dot (n+1) → M) :
    right (x + y) = right x + right y := rfl
@[simp] lemma right_sub [Sub M] (x y : Dot (n+1) → M) :
    right (x - y) = right x - right y := rfl
@[simp] lemma right_neg [Neg M] (x : Dot (n+1) → M) :
    right (-x) = -right x := rfl
@[simp] lemma right_smul {R : Type} [SMul R M] (r : R) (x : Dot (n+1) → M) :
    right (r • x) = r • right x := rfl

@[simp] lemma both_zero [Zero M] : both (0 : Dot (n+1) → M) = 0 := rfl
@[simp] lemma both_add [Add M] (x y : Dot (n+1) → M) :
    both (x + y) = both x + both y := rfl
@[simp] lemma both_sub [Sub M] (x y : Dot (n+1) → M) :
    both (x - y) = both x - both y := rfl
@[simp] lemma both_neg [Neg M] (x : Dot (n+1) → M) :
    both (-x) = -both x := rfl
@[simp] lemma both_smul {R : Type} [SMul R M] (r : R) (x : Dot (n+1) → M) :
    both (r • x) = r • both x := rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens
