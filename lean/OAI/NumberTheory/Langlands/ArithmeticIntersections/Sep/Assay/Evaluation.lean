module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ShuffleAssay

/-!
# Evaluation lemmas for assay categories
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Assay

open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} (s : Assay F B)
  {X Y Z W : s.C} {A D E A' D' : Row s.C}

/-- Number of copies of a unit-dimensional row. -/
def mult (A : Row s.C) : ℕ+ :=
  ⟨(s.dim_nat A).choose, by
    have h := A.dim_pos
    rw [(s.dim_nat A).choose_spec] at h
    exact_mod_cast h⟩

@[simp] lemma mult_cast (A : Row s.C) : ((s.mult A).val : ℝ) = A.dim :=
  (s.dim_nat A).choose_spec.symm

lemma card_nat (A : Row s.C) K :
    Fintype.card (s.I A.obj K) = (s.mult A).val * (s.base A.grade K).val := by
  have h := s.card A K
  rw [← s.mult_cast A] at h
  exact_mod_cast h

lemma card_eq (same : A.Same D) (h : A.dim = D.dim) K :
    Fintype.card (s.I A.obj K) = Fintype.card (s.I D.obj K) := by
  apply_fun ((↑) : ℕ → ℝ)
  · rw [card, card, h, same.grade_eq]
  · exact Nat.cast_injective

instance nonemptyI (A : Row s.C) K : Nonempty (s.I A.obj K) :=
  Fintype.card_pos_iff.mp (by rw [card_nat]; positivity)

lemma row_of_grade (g : Rows.Grade s.C) : ∃ A : Row s.C, A.grade = g ∧ A.dim = 1 := by
  induction g using s.generate
  · exact ⟨1, rfl, Row.dim_one⟩
  · exact ⟨_, rfl, s.dim_reg⟩
  · exact ⟨_, rfl, s.dim_bath _⟩
  · rename_i g h a b
    obtain ⟨A,rfl,ha⟩ := a
    obtain ⟨D,rfl,hd⟩ := b
    exact ⟨A * D, rfl, by simp [ha, hd]⟩

def evAdd (X Y : s.C) (K : ℕ+) :
    Mor X Y →+ Matrix (s.I Y K) (s.I X K) F where
  toFun f := s.ev f K
  map_zero' := s.ev_zero ..
  map_add' _ _ := s.ev_add ..

lemma ev_neg (f : Mor X Y) K : s.ev (-f) K = -s.ev f K := map_neg (s.evAdd ..) _

lemma ev_sub (f g : Mor X Y) K : s.ev (f-g) K = s.ev f K - s.ev g K :=
  map_sub (s.evAdd ..) _ _

lemma ev_nsmul (f : Mor X Y) (n : ℕ) K : s.ev (n • f) K = n • s.ev f K :=
  map_nsmul (s.evAdd ..) _ _

lemma ev_zsmul (f : Mor X Y) (n : ℤ) K : s.ev (n • f) K = n • s.ev f K :=
  map_zsmul (s.evAdd ..) _ _

lemma ev_sum {ι : Type*} (S : Finset ι) (f : ι → Mor X Y) K :
    s.ev (∑ i ∈ S, f i) K = ∑ i ∈ S, s.ev (f i) K :=
  map_sum (s.evAdd ..) _ _

lemma ev_cancel (f : Mor X Y) (g : Mor Y X)
    (h : f ≫ₐ g = aid _) K : s.ev g K * s.ev f K = 1 := by
  rw [← ev_seq, h, ev_aid]

lemma ev_inv_mul (e : IsoA X Y) K : s.ev e.inv K * s.ev e.hom K = 1 :=
  s.ev_cancel _ _ e.hom_inv K
lemma ev_mul_inv (e : IsoA X Y) K : s.ev e.hom K * s.ev e.inv K = 1 :=
  s.ev_cancel _ _ e.inv_hom K

lemma ev_inl_seq (f : Mor (bip X Y) Z) K i j :
    s.ev (bip.inl ≫ₐ f) K i j = s.ev f K i (s.bipI _ _ _ (.inl j)) := by
  simp [ev_seq, Matrix.mul_apply, ev_inl]

lemma ev_inr_seq (f : Mor (bip X Y) Z) K i j :
    s.ev (bip.inr ≫ₐ f) K i j = s.ev f K i (s.bipI _ _ _ (.inr j)) := by
  simp [ev_seq, Matrix.mul_apply, ev_inr]

lemma ev_seq_fst (f : Mor Z (bip X Y)) K i j :
    s.ev (f ≫ₐ bip.fst) K i j = s.ev f K (s.bipI _ _ _ (.inl i)) j := by
  simp [ev_seq, Matrix.mul_apply, ev_fst]

lemma ev_seq_snd (f : Mor Z (bip X Y)) K i j :
    s.ev (f ≫ₐ bip.snd) K i j = s.ev f K (s.bipI _ _ _ (.inr i)) j := by
  simp [ev_seq, Matrix.mul_apply, ev_snd]

lemma ev_desc (f : Mor X Z) (g : Mor Y Z) K i j :
    s.ev (bip.desc f g) K i (s.bipI _ _ K j) =
      Sum.elim (s.ev f K i) (s.ev g K i) j := by
  cases j
  · rw [← ev_inl_seq]; simp
  · rw [← ev_inr_seq]; simp

set_option backward.isDefEq.respectTransparency.types false in
lemma ev_lift (f : Mor Z X) (g : Mor Z Y) K i j :
    s.ev (bip.lift f g) K (s.bipI _ _ K i) j =
      Sum.elim (s.ev f K) (s.ev g K) i j := by
  cases i
  · rw [← ev_seq_fst]; simp
  · rw [← ev_seq_snd]; simp

lemma ev_map (f : Mor X Z) (g : Mor Y W) K i j :
    s.ev (bip.map f g) K (s.bipI _ _ K i) (s.bipI _ _ K j) =
      Matrix.fromBlocks (s.ev f K) 0 0 (s.ev g K) i j := by
  cases j
  · rw [← ev_inl_seq]
    cases i
    · rw [← ev_seq_fst]; simp
    · rw [← ev_seq_snd]; simp [ev_zero]
  · rw [← ev_inr_seq]
    cases i
    · rw [← ev_seq_fst]; simp [ev_zero]
    · rw [← ev_seq_snd]; simp

/-- Realize a bounded matrix family as an arrow. -/
def mark (same : A.Same D) (M : ∀ K, Matrix (s.I D.obj K) (s.I A.obj K) F)
    (h : MatBD .fast M) : Mor A.obj D.obj :=
  (s.full same M h).choose

@[simp] lemma ev_mark (same : A.Same D) (M) (h) : s.ev (s.mark same M h) = M :=
  (s.full same M h).choose_spec

/-- Realize mutually inverse bounded matrix families. -/
def markIso (same : A.Same D)
    (M : ∀ K, Matrix (s.I D.obj K) (s.I A.obj K) F)
    (N : ∀ K, Matrix (s.I A.obj K) (s.I D.obj K) F)
    (h : MatBD .fast M) (h' : MatBD .fast N)
    (left : ∀ K, N K * M K = 1) (right : ∀ K, M K * N K = 1) : A.Iso D where
  same := same
  hom := s.mark same M h
  inv := s.mark same.symm N h'
  hom_inv := s.inj (by funext K; rw [ev_seq, ev_aid, ev_mark, ev_mark, left])
  inv_hom := s.inj (by funext K; rw [ev_seq, ev_aid, ev_mark, ev_mark, right])

@[simp] lemma ev_markIso_hom (same : A.Same D) (M N h h' l r) :
    s.ev (s.markIso same M N h h' l r).hom = M := s.ev_mark same M h

@[simp] lemma ev_markIso_inv (same : A.Same D) (M N h h' l r) :
    s.ev (s.markIso same M N h h' l r).inv = N := s.ev_mark same.symm N h'

/-- Small arrow: subexponential archimedean size. -/
def Small (f : Mor X Y) : Prop := MatBD .slow (s.ev f)

/-- Small isomorphism, with small inverse. -/
def SmallIso (e : IsoA X Y) : Prop := s.Small e.hom ∧ s.Small e.inv

end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
