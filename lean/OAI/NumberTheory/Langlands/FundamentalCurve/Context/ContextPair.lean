module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Context
public import Mathlib.Data.Fin.VecNotation

/-! Tupling two labels. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Context

open CategoryTheory

/-- Two-leg context with specified partition. -/
abbrev two (Z : Type) (p : Setoid (Fin 2)) : Context Z := ⟨2, p⟩

@[simp] lemma two_n {Z} (p) : (two Z p).n = 2 := rfl

variable {Z : Type} [Monoid Z] {c d : Context Z} {p : Setoid (Fin 2)}

lemma two_ext {u v : c ⟶ two Z p}
    (h : u.label 0 = v.label 0) (k : u.label 1 = v.label 1) : u = v :=
  hom_ext (Fin.forall_fin_two.mpr ⟨h, k⟩)

/-- Pair of labels as a substitution into free context. -/
def pair (i j : Label c) : c ⟶ free Z 2 := toFree ![i,j]

@[simp] lemma pair_label_zero (i j : Label c) : (pair i j).label 0 = i := rfl
@[simp] lemma pair_label_one (i j : Label c) : (pair i j).label 1 = j := rfl

lemma pair_eta (u : c ⟶ free Z 2) : pair (u.label 0) (u.label 1) = u :=
  two_ext rfl rfl

lemma comp_pair (u : c ⟶ d) (i j : Label d) :
    u ≫ pair i j = pair (u.pull i) (u.pull j) :=
  two_ext rfl rfl

lemma pair_act {A : Type*} [MulAction Z A] (i j : Label c) (x : Fin c.n → A) :
    (pair i j).act x = ![i.eval x, j.eval x] :=
  funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)

/-- Forget the partition on the result. -/
def loosen (c : Context Z) : c ⟶ free Z c.n :=
  toFree (coord c)

@[simp] lemma loosen_label (i) : c.loosen.label i = coord c i := rfl

@[simp] lemma loosen_act {A : Type*} [MulAction Z A] (x : Fin c.n → A) :
    c.loosen.act x = x := funext fun i ↦ eval_coord i x

@[simp] lemma loosen_free (Z : Type) [Monoid Z] (n : ℕ) :
    (free Z n).loosen = 𝟙 _ := rfl

lemma pair_coord (Z : Type) [Monoid Z] (p) :
    pair (coord (two Z p) 0) (coord (two Z p) 1) = (two Z p).loosen :=
  two_ext rfl rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Context
