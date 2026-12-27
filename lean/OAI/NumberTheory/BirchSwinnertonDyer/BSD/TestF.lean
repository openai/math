module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport

/-! Rewrite lemmas for the base-change abbrevs. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.Log.Proj.Hom

open _root_.CategoryTheory CategoryTheory
variable {R : P2.Realization}

section
variable {X Y Z : Raw R.A}

lemma rational_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).rational = f.rational ≫ g.rational :=
  (Raw.baseChange R.W.aAQ).map_comp f g

lemma rational_id (X : Raw R.A) : rational (𝟙 X) = 𝟙 _ :=
  (Raw.baseChange R.W.aAQ).map_id X

lemma rational_zero : (0 : X ⟶ Y).rational = 0 :=
  (Raw.baseChange R.W.aAQ).map_zero X Y

lemma rational_add (f g : X ⟶ Y) : (f + g).rational = f.rational + g.rational :=
  (Raw.baseChange R.W.aAQ).map_add

lemma rational_sub (f g : X ⟶ Y) : (f - g).rational = f.rational - g.rational :=
  (Raw.baseChange R.W.aAQ).map_sub
end

section
variable {X Y Z : Raw R.W.AQ}

lemma toReal_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toReal = f.toReal ≫ g.toReal :=
  (Raw.baseChange R.W.archAQ).map_comp f g

lemma toReal_id (X : Raw R.W.AQ) : toReal (𝟙 X) = 𝟙 _ :=
  (Raw.baseChange R.W.archAQ).map_id X

lemma toReal_zero : (0 : X ⟶ Y).toReal = 0 :=
  (Raw.baseChange R.W.archAQ).map_zero X Y

lemma toReal_add (f g : X ⟶ Y) : (f + g).toReal = f.toReal + g.toReal :=
  (Raw.baseChange R.W.archAQ).map_add

lemma toReal_sub (f g : X ⟶ Y) : (f - g).toReal = f.toReal - g.toReal :=
  (Raw.baseChange R.W.archAQ).map_sub
end

section
variable (p : Nat.Primes) {X Y Z : Raw R.W.AQ}

lemma toFinite_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFinite p = f.toFinite p ≫ g.toFinite p :=
  (Raw.baseChange (R.af p)).map_comp f g

lemma toFinite_id (X : Raw R.W.AQ) : toFinite (𝟙 X) p = 𝟙 _ :=
  (Raw.baseChange (R.af p)).map_id X

lemma toFinite_zero : (0 : X ⟶ Y).toFinite p = 0 :=
  (Raw.baseChange (R.af p)).map_zero X Y

lemma toFinite_add (f g : X ⟶ Y) : (f + g).toFinite p = f.toFinite p + g.toFinite p :=
  (Raw.baseChange (R.af p)).map_add

lemma toFinite_sub (f g : X ⟶ Y) : (f - g).toFinite p = f.toFinite p - g.toFinite p :=
  (Raw.baseChange (R.af p)).map_sub
end

section
variable (p : Nat.Primes) {X Y Z : Raw R.A}

lemma finite_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).finite p = f.finite p ≫ g.finite p :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange (R.af p)).map_comp f g

lemma finite_id (X : Raw R.A) : finite (𝟙 X) p = 𝟙 _ :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange (R.af p)).map_id X

lemma finite_zero : (0 : X ⟶ Y).finite p = 0 :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange (R.af p)).map_zero X Y

lemma finite_add (f g : X ⟶ Y) : (f + g).finite p = f.finite p + g.finite p :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange (R.af p)).map_add

lemma finite_sub (f g : X ⟶ Y) : (f - g).finite p = f.finite p - g.finite p :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange (R.af p)).map_sub
end

section
variable {X Y Z : Raw R.A}

lemma real_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).real = f.real ≫ g.real :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange R.W.archAQ).map_comp f g

lemma real_id (X : Raw R.A) : real (𝟙 X) = 𝟙 _ :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange R.W.archAQ).map_id X

lemma real_zero : (0 : X ⟶ Y).real = 0 :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange R.W.archAQ).map_zero X Y

lemma real_add (f g : X ⟶ Y) : (f + g).real = f.real + g.real :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange R.W.archAQ).map_add

lemma real_sub (f g : X ⟶ Y) : (f - g).real = f.real - g.real :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange R.W.archAQ).map_sub
end
end BSD.Log.Proj.Hom

end

/-!
# Testing bounded tower formulas by reduction

We match an arrow on base change to F with an arrow at precision n if
the entries are integral and reduce to the given ones. The raw objects
are originally over A, so on reduced objects we always use the direct
reduction; for witnesses can use just their matrices.
-/

@[expose] public noncomputable section
namespace BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Log

variable (R : Realization) (p : Nat.Primes) (n : ℕ) {X Y Z : Raw R.A}

abbrev trialF := Raw.baseChange (R.reduce (p.val ^ n))

abbrev floorF := Raw.baseChange (R.afi p)

/-- Integrality, with specified reduction. -/
def TestF (f : X.finite p ⟶ Y.finite p)
    (a : (R.trialF p n).obj X ⟶ (R.trialF p n).obj Y) : Prop :=
  ∃ M : Matrix Y.shape X.shape (R.Fi p),
    M.map (R.fi p).subtype = f.matrix ∧ M.map (R.redF p n) = a.matrix

namespace TestF

lemma of_floor (f : (R.floorF p).obj X ⟶ (R.floorF p).obj Y)
    (a : (R.trialF p n).obj X ⟶ (R.trialF p n).obj Y)
    (h : ((Raw.baseChange (R.redF p n)).map f).matrix = a.matrix) :
    R.TestF p n ((Raw.baseChange (R.fi p).subtype).map f) a :=
  ⟨f.matrix, rfl, h⟩

lemma finite (f : X ⟶ Y) :
    R.TestF p n (f.finite p) ((R.trialF p n).map f) := by
  refine of_floor _ _ _ ((R.floorF p).map f) _ ?_
  funext i j
  exact R.redF_afi p (f.matrix i j) n

variable {R p n} {f g : X.finite p ⟶ Y.finite p}
    {a b : (R.trialF p n).obj X ⟶ (R.trialF p n).obj Y}

lemma zero : R.TestF p n (0 : X.finite p ⟶ Y.finite p) 0 :=
  ⟨0, by simp, by simp⟩

lemma add (h : R.TestF p n f a) (k : R.TestF p n g b) : R.TestF p n (f+g) (a+b) := by
  obtain ⟨M,e,t⟩ := h
  obtain ⟨N,d,u⟩ := k
  exact ⟨M+N, by rw [Matrix.map_add, e,d]; rfl; exact map_add _, by rw [Matrix.map_add,t,u]; rfl; exact map_add _⟩

lemma neg (h : R.TestF p n f a) : R.TestF p n (-f) (-a) := by
  obtain ⟨M,e,t⟩ := h
  exact ⟨-M, by rw [Matrix.map_neg,e]; rfl; exact map_neg _, by rw [Matrix.map_neg,t]; rfl; exact map_neg _⟩

lemma comp {g : Y.finite p ⟶ Z.finite p}
    {b : (R.trialF p n).obj Y ⟶ (R.trialF p n).obj Z}
    (h : R.TestF p n f a) (k : R.TestF p n g b) : R.TestF p n (f ≫ g) (a ≫ b) := by
  obtain ⟨M,e,t⟩ := h
  obtain ⟨N,d,u⟩ := k
  exact ⟨N*M, by rw [Matrix.map_mul,e,d]; rfl, by rw [Matrix.map_mul,t,u]; rfl⟩

lemma sub (h : R.TestF p n f a) (k : R.TestF p n g b) :
    R.TestF p n (f - g) (a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg

lemma nsmul (h : R.TestF p n f a) (m : ℕ) : R.TestF p n (m • f) (m • a) := by
  induction m with
  | zero => rw [zero_nsmul, zero_nsmul]; exact zero
  | succ _ ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

lemma over (h : R.TestF p n f a) : f.over (R.fi p) := by
  obtain ⟨M,e,-⟩ := h
  intro i j
  rewrite [← e]
  exact (M i j).property

lemma at_entry (h : R.TestF p n f a) (hf : f.over (R.fi p)) (i j) :
    R.redF p n ⟨f.matrix i j, hf _ _⟩ = a.matrix i j := by
  obtain ⟨M,e,t⟩ := h
  rw [show (⟨_,hf i j⟩ : R.Fi p) = M i j from
    Subtype.ext (congrFun (congrFun e.symm i) j), ← t]
  rfl

lemma joint_zero (h : ∀ n, R.TestF p n f 0) : f = 0 := by
  apply Proj.Hom.ext_matrix
  funext i j
  have : (⟨_, (h 0).over i j⟩ : R.Fi p) = 0 := R.redF_ext p (fun n => by
    rw [(h n).at_entry, map_zero]; rfl)
  exact congrArg Subtype.val this

lemma joint (h : ∀ n, ∃ a, R.TestF p n f a ∧ R.TestF p n g a) : f = g := by
  apply sub_eq_zero.mp
  apply joint_zero
  intro n
  obtain ⟨a,h,k⟩ := h n
  simpa only [sub_self] using h.sub k

end BSD.P2.Realization.TestF

end

@[expose] public noncomputable section

namespace BSD.Log.Proj.Hom

open _root_.CategoryTheory CategoryTheory
open BSD.P2

variable {R : Realization} {X Y : Raw R.A}

lemma entry_nsmul {A : Type*} [Ring A] {X Y : Raw A}
    (f : X ⟶ Y) (n : ℕ) (i j) :
    (n • f).matrix i j = n • f.matrix i j := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; rfl
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, matrix_add, Matrix.add_apply, ih]

lemma clear_to_integral (f : X.rational ⟶ Y.rational) :
    ∃ (n : ℕ), 0 < n ∧ ∃ g : X ⟶ Y, g.rational = n • f := by
  obtain ⟨n,p,h⟩ := RatSpan.cleared_family
    (fun i : Y.shape × X.shape => R.W.clears_iAQ (f.matrix i.1 i.2))
  refine ⟨n,p,Columns.lift_hom _ _ (fun i j => ?_)⟩
  rw [entry_nsmul]
  exact R.W.mem_iAQ_iff.mp (h (i,j))

lemma rational_inj {f g : X ⟶ Y} (e : f.rational = g.rational) : f = g :=
  have := Raw.faithful_baseChange _ R.W.aAQ_injective
  (Raw.baseChange _).map_injective e

lemma rational_nsmul (f : X ⟶ Y) (n : ℕ) :
    (n • f).rational = n • f.rational :=
  (Raw.baseChange _).map_nsmul

variable {U V : Raw R.AQ} (p : Nat.Primes)

lemma toFinite_inj {f g : U ⟶ V} (e : f.toFinite p = g.toFinite p) : f = g :=
  have := Raw.faithful_baseChange _ (R.af_injective p)
  (Raw.baseChange _).map_injective e

lemma toFinite_nsmul (f : U ⟶ V) (n : ℕ) :
    (n • f).toFinite p = n • f.toFinite p :=
  (Raw.baseChange _).map_nsmul

lemma rational_toFinite (f : X ⟶ Y) : f.rational.toFinite p = f.finite p := rfl

lemma finite_iso (f : X ⟶ Y) [IsIso f.rational] : IsIso (f.finite p) :=
  (Raw.baseChange (R.af p)).map_isIso f.rational

end BSD.Log.Proj.Hom

namespace BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Log Proj.Hom

lemma ncancel {T : Type*} [AddCommGroup T] [Module ℚ T] {x y : T}
    {n : ℕ} (hn : 0 < n) (h : n • x = n • y) : x = y := by
  apply smul_right_injective T (show (n : ℚ) ≠ 0 by positivity)
  simpa only [Nat.cast_smul_eq_nsmul] using h


variable (R : Realization) (p : Nat.Primes) {X Y : Raw R.A}

/--
Test that `f` commutes with `j` in F. `f` is given by a roof of integral arrows
`b`, `e` with `f ≫ e = b`; `e` invertible up to denominators.
For every n we have the reduction of `j`, and that it intertwines
both `b` and `e` (with some common endomorphism at their target).
-/
lemma TestF.commutes (f : X.rational ⟶ X.rational) (e b : X ⟶ Y)
    [IsIso e.rational] (h : f ≫ e.rational = b.rational)
    (j : X.finite p ⟶ X.finite p)
    (ht : ∀ n, ∃ a a', R.TestF p n j a ∧
      a ≫ (R.trialF p n).map e = (R.trialF p n).map e ≫ a' ∧
      a ≫ (R.trialF p n).map b = (R.trialF p n).map b ≫ a') :
    f.toFinite p ≫ j = j ≫ f.toFinite p := by
  obtain ⟨k,hk,g,hg⟩ := clear_to_integral f
  have eq : g ≫ e = k • b :=
    rational_inj (by rw [rational_comp, hg, Preadditive.nsmul_comp, h, rational_nsmul])
  apply ncancel hk
  rw [← Preadditive.nsmul_comp, ← Preadditive.comp_nsmul, ← toFinite_nsmul, ← hg,
    rational_toFinite]
  have := finite_iso p e
  apply (cancel_mono (e.finite p)).mp
  refine TestF.joint (fun n => ?_)
  obtain ⟨a,a',ja,x,y⟩ := ht n
  have u := TestF.finite R p n g
  have v := TestF.finite R p n e
  refine ⟨_, (u.comp ja).comp v, ?_⟩
  suffices w :
      ((R.trialF p n).map g ≫ a) ≫ (R.trialF p n).map e =
      (a ≫ (R.trialF p n).map g) ≫ (R.trialF p n).map e from
    w.symm ▸ (ja.comp u).comp v
  rw [Category.assoc, x, ← Category.assoc, Category.assoc a,
    ← CategoryTheory.Functor.map_comp, eq, Functor.map_nsmul,
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, y]

end BSD.P2.Realization

end
end OAI.NumberTheory.BirchSwinnertonDyer
