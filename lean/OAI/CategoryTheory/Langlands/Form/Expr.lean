module

public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Arrow expressions

Syntax for arrows using generators from a quiver, composition, addition,
and all the binary biproduct structure. Enough for integer-linear combinations
and block matrices. The intended applications include evaluating cones of
these expressions in triangulated categories.

## Main definitions

* `Term G`: a biproduct expression over `G`.
* `Expr x y`: an arrow expression between terms `x` and `y`.
* `eval`: evaluation of either given a model in a preadditive category.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Form

open _root_.CategoryTheory Limits
open scoped ZeroObject

universe u v

inductive Term (G : Type u)
  | var (x : G)
  | zero
  | sum (x y : Term G)

variable {G : Type u}

inductive Expr [Quiver.{v} G] : Term G → Term G → Type (max u v)
  | edge {x y : G} (e : x ⟶ y) : Expr (.var x) (.var y)
  | zero {x y} : Expr x y
  | add {x y} (f g : Expr x y) : Expr x y
  | neg {x y} (f : Expr x y) : Expr x y
  | id (x) : Expr x x
  | comp {x y z} (f : Expr x y) (g : Expr y z) : Expr x z
  | lift {x y z} (f : Expr x y) (g : Expr x z) : Expr x (.sum y z)
  | desc {x y z} (f : Expr x z) (g : Expr y z) : Expr (.sum x y) z

variable [Quiver G]
variable {x y z w : Term G}

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (M : Prefunctor G C)

/-- Interpret a term in the target category. -/
def Term.eval : Term G → C
  | var a => M.obj a
  | zero => 0
  | sum x y => x.eval ⊞ y.eval

/-- Interpret an expression in the target category. -/
def Expr.eval : {x y : Term G} → Expr x y → (x.eval M ⟶ y.eval M)
  | _, _, edge e => M.map e
  | _, _, zero => 0
  | _, _, add f g => f.eval + g.eval
  | _, _, neg f => -f.eval
  | _, _, id _ => 𝟙 _
  | _, _, comp f g => f.eval ≫ g.eval
  | _, _, lift f g => biprod.lift f.eval g.eval
  | _, _, desc f g => biprod.desc f.eval g.eval

namespace Expr

def fst : Expr (.sum x y) x := .desc (.id _) .zero
def snd : Expr (.sum x y) y := .desc .zero (.id _)
def inl : Expr x (.sum x y) := .lift (.id _) .zero
def inr : Expr y (.sum x y) := .lift .zero (.id _)

lemma eval_fst : eval M (fst (x := x) (y := y)) = biprod.fst := by
  simp only [fst, eval, Term.eval]
  ext <;> simp

lemma eval_snd : eval M (snd (x := x) (y := y)) = biprod.snd := by
  simp only [snd, eval, Term.eval]
  ext <;> simp

lemma eval_inl : eval M (inl (x := x) (y := y)) = biprod.inl := by
  simp only [inl, eval, Term.eval]
  ext <;> simp

lemma eval_inr : eval M (inr (x := x) (y := y)) = biprod.inr := by
  simp only [inr, eval, Term.eval]
  ext <;> simp

def block (a : Expr x z) (b : Expr x w) (c : Expr y z) (d : Expr y w) :
    Expr (.sum x y) (.sum z w) := .desc (.lift a b) (.lift c d)

lemma eval_block (a : Expr x z) (b : Expr x w) (c : Expr y z) (d : Expr y w) :
    eval M (block a b c d) =
      Biprod.ofComponents (a.eval M) (b.eval M) (c.eval M) (d.eval M) := by
  simp only [block, eval, Term.eval]
  ext <;> simp

end Expr

end
end OAI.CategoryTheory.Langlands.Form
