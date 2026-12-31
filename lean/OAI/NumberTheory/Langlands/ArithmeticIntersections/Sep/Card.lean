module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.WitnessBasic

/-!
# Page matrices and exact matches
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Blk Matrix
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B} {S : Sheet F}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

namespace Assay

abbrev RT (p : B → ℕ+) (A : Row s.C) (K : ℕ+) := s.I A.obj K × s.Tape p A.grade

namespace Page

@[instance_reducible]
def mat (x : s.Page p A) (K) : Matrix (RT p A K) (x.Col K) F := (x.tri K).mat

@[instance_reducible]
def score (x : s.Page p A) (K) : x.Col K → ℝ := (x.tri K).score

def push (x : s.Page p A) (a : A.Same D) (f : Mor A.obj D.obj) (K) :
    Matrix (RT p D K) (x.Col K) F :=
  s.band p a f K * x.mat K

section
variable (x : s.Page p A)

lemma push_seq (a : A.Same D) (d : D.Same E) (f g K) :
    x.push (a.trans d) (f ≫ₐ g) K = s.band p d g K * x.push a f K := by
  rw [push,push,s.band_seq,Matrix.mul_assoc]

lemma push_aid (K) : x.push .rfl (aid _) K = x.mat K := by
  rw [push,s.band_aid,eye_mul]

lemma push_zero (a : A.Same D) (K) : x.push a 0 K = 0 := by
  rw [push,s.band_zero,Matrix.zero_mul]

lemma mat_proj (π : A.Proj D) (K) :
    (x.proj π).mat K = x.push π.same π.hom K :=
  s.proj_mat ..

lemma push_proj (π : A.Proj D) (d : D.Same E) (g K) :
    (x.proj π).push d g K = x.push (π.same.trans d) (π.hom ≫ₐ g) K := by
  rw [push,mat_proj,push_seq]

lemma mat_base (K) : (base s p A).mat K = eye := base_mat

lemma mat_cat (y : s.Page p A) (K) :
    (x.cat y).mat K = fromCols (x.mat K) (y.mat K) :=
  cat_mat ..

lemma score_cat (y : s.Page p A) (K) :
    (x.cat y).score K = Sum.elim (x.score K) (y.score K) := rfl

end

/-- Column bijection displaying the page obtained by the indicated row arrow. -/
structure Match (x : s.Page p A) (f : Mor A.obj D.obj)
    (y : s.Page p D) (c : ∀ K, x.Col K ≃ y.Col K) : Prop where
  same : A.Same D
  eq K : x.push same f K = y.mat K * move F (c K)
  scores K i : x.score K i = y.score K (c K i)

namespace Match

variable {x : s.Page p A} {y : s.Page p D} {z : s.Page p E}
  {f : Mor A.obj D.obj} {c : ∀ K, x.Col K ≃ y.Col K}

lemma witness (h : x.Match f y c) : S.Witness x f y := by
  apply Sheet.Witness.of_cols h.same
  intro K
  refine ⟨_,h.eq K,?_⟩
  change S.Budget K (x.score K) (y.score K) _ _
  intro i j
  by_cases a : i = c K j
  · simp [a,move_apply,h.scores]
  · simp [move_apply,a]

lemma trans {g d} (h : x.Match f y c) (k : y.Match g z d) :
    x.Match (f ≫ₐ g) z (fun K => (c K).trans (d K)) := by
  refine ⟨h.same.trans k.same, fun K => ?_, fun K i => (h.scores _ _).trans (k.scores _ _)⟩
  rw [x.push_seq h.same k.same,h.eq,← Matrix.mul_assoc,← push,k.eq,Matrix.mul_assoc,move_move]

lemma symm {e : A.Iso D} (h : x.Match e.hom y c) :
    y.Match e.inv x (fun K => (c K).symm) := by
  refine ⟨h.same.symm, fun K => ?_, fun K i => by rw [h.scores,Equiv.apply_symm_apply]⟩
  rw [← push_aid x, ← e.hom_inv, x.push_seq h.same h.same.symm, h.eq,
    Matrix.mul_assoc, Matrix.mul_assoc, move_move]
  simp [move_refl,push]

lemma iso {e : A.Iso D} (h : x.Match e.hom y c) :
    (S.rel s p).Iso x e y :=
  ⟨h.witness,h.symm.witness⟩

lemma refl (x : s.Page p A) :
    x.Match (aid _) x (fun _ => .refl _) :=
  ⟨.rfl,fun _ => by rw [move_refl,mul_eye,push_aid],fun _ _ => rfl⟩

lemma proj (π : A.Proj D) :
    x.Match π.hom (x.proj π) (fun _ => .refl _) :=
  ⟨π.same,fun _ => by rw [move_refl,mul_eye,mat_proj],fun _ _ => rfl⟩

lemma projected {π : A.Proj D} (h : x.Match π.hom y c) :
    (x.proj π).Match (aid _) y c :=
  ⟨.rfl,fun _ => by rw [push_aid,mat_proj,h.eq],h.scores⟩

lemma shiftZero (x : s.Page p A) :
    (x.shift 0).Match (aid _) x (fun _ => .refl _) := by
  refine ⟨.rfl,fun _ => ?_,fun _ _ => add_zero _⟩
  rw [push_aid,move_refl,mul_eye]
  rfl

lemma shift_add (x : s.Page p A) (a b : ℝ) :
    ((x.shift a).shift b).Match (aid _) (x.shift (a+b)) (fun _ => .refl _) := by
  refine ⟨.rfl,fun _ => ?_,fun _ _ => add_assoc ..⟩
  rw [push_aid,move_refl,mul_eye]
  rfl

end Match
end Page
end Assay

namespace Sheet

def Shows (S : Sheet F) (x : s.Page p A) (a : A.Same D) (f : Mor A.obj D.obj)
    (y : s.Page p D) (K : ℕ+) (ε : ℝ) : Prop :=
  ∃ N : Matrix (y.Col K) (x.Col K) F, x.push a f K = y.mat K * N ∧
    S.Budget K (x.score K) (y.score K) N ε

namespace Witness

variable {x : s.Page p A} {y : s.Page p D} {f : Mor A.obj D.obj}

lemma shows (h : S.Witness x f y) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K in S.U, S.Shows x h.same f y K ε :=
  h.ev he

lemma ofShows (a : A.Same D)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ K in S.U, S.Shows x a f y K ε) :
    S.Witness x f y :=
  mk a h

lemma allShows (a : A.Same D) (h : ∀ K, S.Shows x a f y K 0) :
    S.Witness x f y :=
  of_cols a h

end Witness
end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
