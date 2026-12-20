module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Kron
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
# Local maps

Basic constructions for sitewise linear operations. Also `match_local`:
extend a sitewise matching of sparse entries to a cheap local map.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical Kronecker

variable {K E X Y Z X' Y' : Type} [Field K]
variable {L : Layout E X} {M : Layout E Y} {N : Layout E Z}
variable {L' : Layout E X'} {M' : Layout E Y'}
variable {A : Matrix Y X K}

namespace IsLocal

lemma raw (h : IsLocal L M A) : (M.prod L).Pure (fun i => A i.1 i.2) := h

lemma zero (L : Layout E X) (M : Layout E Y) :
    IsLocal L M (0 : Matrix Y X K) :=
  (M.prod L).pure_const 0

lemma atom (a : E) (A : Matrix Y X K) :
    IsLocal (Layout.atom a X) (Layout.atom a Y) A :=
  Layout.At.pure (s := a) fun i j h => by rw [h.1 rfl, h.2 rfl]

lemma transpose (h : IsLocal L M A) : IsLocal M L A.transpose :=
  h.raw.pull (f := Prod.swap) (M := L.prod M) fun _ _ _ r => r.symm

lemma submatrix (h : IsLocal L M A) {i : Y' → Y} {j : X' → X}
    (hi : M'.Local M i) (hj : L'.Local L j) :
    IsLocal L' M' (A.submatrix i j) :=
  h.raw.pull (M := M'.prod L') (f := Prod.map i j)
    fun _ _ _ r => ⟨hi _ r.1, hj _ r.2⟩

lemma map {E' : Type} (h : IsLocal L M A) (f : E → E') :
    IsLocal (L.map f) (M.map f) A := by
  rw [IsLocal, ← Layout.map_prod]
  exact h.raw.map f

lemma hom {F : Type} [Field F] (h : IsLocal L M A) (f : K →+* F) :
    IsLocal L M (A.map f) :=
  h.raw.hom f

lemma one [Finite X] [DecidableEq X] (L : Layout E X) :
    IsLocal L L (1 : Matrix X X K) := by
  unfold IsLocal
  simp_rw [Matrix.one_apply]
  exact Layout.pure_eq (L.local_fst L) (L.local_snd L)

lemma diagonal [Finite X] [DecidableEq X] {d : X → K} (h : L.Pure d) :
    IsLocal L L (Matrix.diagonal d) := by
  rw [IsLocal, show (fun i : X × X => Matrix.diagonal d i.1 i.2) =
    fun i => d i.1 * (1 : Matrix X X K) i.1 i.2 by
      ext; simp [Matrix.diagonal_apply, Matrix.one_apply]]
  exact (h.pull (L.local_fst L)).mul (one L).raw

lemma kron (h : IsLocal L M A) {B : Matrix Y' X' K} (h' : IsLocal L' M' B) :
    IsLocal (L.prod L') (M.prod M') (A ⊗ₖ B) :=
  (h.submatrix (M.local_fst M') (L.local_fst L')).raw.mul
    (h'.submatrix (M.local_snd M') (L.local_snd L')).raw

lemma mul [Fintype Y] {B : Matrix Z Y K} (h' : IsLocal M N B) (h : IsLocal L M A) :
    IsLocal L N (B * A) := by
  let O := (N.prod L).prod M
  have h1 : O.Pure (fun i => B i.1.1 i.2) :=
    h'.raw.pull (M := O) (f := fun i => (i.1.1, i.2)) fun _ _ _ r => ⟨r.1.1, r.2⟩
  have h2 : O.Pure (fun i => A i.2 i.1.2) :=
    h.raw.pull (M := O) (f := fun i => (i.2, i.1.2)) fun _ _ _ r => ⟨r.2, r.1.2⟩
  exact (h1.mul h2).contract

end IsLocal

lemma mv_diagonal [Finite X] [DecidableEq X] (d T : X → K) :
    mv (Matrix.diagonal d) T = fun x => d x * T x := by
  let := Fintype.ofFinite X
  ext; simp [mv_apply, Matrix.diagonal_apply]

lemma Tariff.feeOp_diagonal [Finite X] [DecidableEq X] (C : Tariff K)
    {d : X → K} {c} (h : ∀ x, C.scalar (d x) ≤ c) :
    C.feeOp (Matrix.diagonal d) ≤ c := by
  have hz {i j} (h : Matrix.diagonal d i j ≠ 0) : i = j :=
    by_contra fun e => h (by simp [e])
  refine C.feeOp_sparse (A := Matrix.diagonal d) (fun _ _ _ i j => (hz i).symm.trans (hz j))
    (fun _ _ _ i j => (hz i).trans (hz j).symm) ?_
  intro y x; rw [Matrix.diagonal_apply]; split
  · exact h _
  · simp

lemma box_pure [Finite X] {B : Set X} (h : Box L.view B) :
    L.Pure (B.indicator (fun _ => (1 : K))) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa using L.pure_const (0 : K)
  let P a x := ∃ y ∈ B, L.rel a x y
  refine ⟨L.finite_supp.toFinset, 1, fun a x => if P a x then 1 else 0, ?_, ?_⟩
  · intro a x y e
    have he : P a x ↔ P a y := exists_congr fun _ => and_congr_right' (Iff.intro
      (L.trans (L.symm e)) (L.trans e))
    simp only [he]
  · intro x
    rw [one_mul]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact (Finset.prod_eq_one fun _ _ => ite_eq_left ⟨x, hx, L.refl ..⟩).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨a, ha⟩ : ∃ a, ¬ P a x := not_forall.mp (mt (h x) hx)
      have ham : a ∈ L.supp := ⟨x, x₀, fun e => ha ⟨x₀, hx₀, e⟩⟩
      exact (Finset.prod_eq_zero (L.finite_supp.mem_toFinset.mpr ham) (ite_eq_right ha)).symm

/-- A matching. Extend sitewise via the box hull; still row and column sparse. -/
lemma match_local [Finite X] [Finite Y] [DecidableEq Y] (f : Z → X) (g : Z → Y) (s : Set Z)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ a, L.rel a (f i) (f j) ↔ M.rel a (g i) (g j))
    (C : Tariff K) :
    ∃ A : Matrix Y X K, IsLocal L M A ∧ C.feeOp A ≤ 0 ∧
      ∀ i ∈ s, ∀ y, A y (f i) = if g i = y then 1 else 0 := by
  let B : Set (Y × X) := {p | ∀ a, ∃ i ∈ s, M.rel a p.1 (g i) ∧ L.rel a p.2 (f i)}
  have hb : Box (M.prod L).view B := by
    intro p hp a
    obtain ⟨q, hq, h1, h2⟩ := hp a
    obtain ⟨i, hi, u, v⟩ := hq a
    exact ⟨i, hi, M.trans h1 u, L.trans h2 v⟩
  let A : Matrix Y X K := Matrix.of fun y x => B.indicator (fun _ => 1) (y, x)
  have hz {y x} (hn : A y x ≠ 0) : (y, x) ∈ B :=
    by_contra fun n => hn (Set.indicator_of_notMem n (fun _ => (1 : K)))
  have hc {y z x} (u : (y, x) ∈ B) (v : (z, x) ∈ B) : y = z := by
    refine M.separate fun a => ?_
    obtain ⟨i, hi, u1, u2⟩ := u a
    obtain ⟨j, hj, v1, v2⟩ := v a
    exact M.trans u1 (M.trans ((h i hi j hj a).mp (L.trans (L.symm u2) v2)) (M.symm v1))
  refine ⟨A, box_pure (K := K) hb, C.feeOp_sparse (A := A) ?_
    (fun _ _ _ u v => hc (hz u) (hz v)) ?_, ?_⟩
  · intro y x z u v
    refine L.separate fun a => ?_
    obtain ⟨i, hi, u1, u2⟩ := hz u a
    obtain ⟨j, hj, v1, v2⟩ := hz v a
    exact L.trans u2 (L.trans ((h i hi j hj a).mpr (M.trans (M.symm u1) v1)) (L.symm v2))
  · intro y x; simp only [A, Matrix.of_apply, Set.indicator]; split <;> simp
  · intro i hi y
    have u : (g i, f i) ∈ B := fun a => ⟨i, hi, M.refl .., L.refl ..⟩
    split
    · subst y; exact Set.indicator_of_mem u (fun _ => (1 : K))
    · rename_i e; exact by_contra fun hn => e (hc u (hz hn))

end OAI.NumberTheory.HeckeWeil.T
