module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Biproduct

/-!
Finite matrix rank and box tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open OAI.NumberTheory.BirchSwinnertonDyer
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u

/-!
Ranks of finite matrices.
-/
section

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def
variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] {X : C}
variable {I' J' : Type}
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable [Fintype J]

lemma matrixAct_single [DecidableEq J] (M : Matrix I J (End X)) (i j x) :
    matrixAct M (Pi.single j x) i = ap (M i j).coeHom x := by
  rw [matrixAct_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · simp

lemma matrixAct_injective : Function.Injective (matrixAct (I := I) (J := J) (X := X)) := by
  intro M N h
  ext i j
  apply End.coeHom_injective
  apply ap_ext
  intro x
  rw [← matrixAct_single, h, matrixAct_single]

lemma matrixAct_zero : matrixAct (0 : Matrix I J (End X)) = 0 := by
  apply LinearMap.ext
  intro x; ext i
  simp [matrixAct_apply]

lemma matrixAct_add (M N : Matrix I J (End X)) :
    matrixAct (M + N) = matrixAct M + matrixAct N := by
  apply LinearMap.ext
  intro x; ext i
  simp [matrixAct_apply, Finset.sum_add_distrib]

lemma matrixAct_mul [Fintype K] (M : Matrix I J (End X)) (N : Matrix J K (End X)) :
    matrixAct (M * N) = matrixAct M ∘ₗ matrixAct N := by
  apply LinearMap.ext
  intro x; ext i
  simp only [matrixAct_apply, Matrix.mul_apply, End.coeHom_sum, End.coeHom_mul,
    ap_sum, ap_comp, LinearMap.comp_apply, map_sum]
  rw [Finset.sum_comm]

lemma matrixAct_diagonal [DecidableEq J] (f : J → End X) :
    matrixAct (Matrix.diagonal f) = LinearMap.piMap (fun j => ap (f j).coeHom) := by
  apply LinearMap.ext
  intro x; ext j
  rw [matrixAct_apply, Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply_eq]; rfl
  · intro k _ hk; simp [Ne.symm hk]
  · simp

lemma matrixAct_one [DecidableEq J] :
    matrixAct (1 : Matrix J J (End X)) = LinearMap.id := by
  rw [← Matrix.diagonal_one, matrixAct_diagonal]
  apply LinearMap.ext
  intro x
  exact funext (fun i => ap_id _)

end

/-- Uncurried arrow represented by a matrix (for the categorical rank). -/
def matrixHom [Finite I] [Finite J] (M : Matrix I J (End X)) :
    (⨁ fun _ : J => X) ⟶ (⨁ fun _ : I => X) :=
  biproduct.matrix (fun j i => (M i j).coeHom)

variable [Length C]

lemma matrixRank_eq [Finite I] [Finite J] (M : Matrix I J (End X)) :
    matrixRank len M = rk (matrixHom M) := rfl

lemma rankEq_matrixAct [Finite I] [Fintype J] (M : Matrix I J (End X)) :
    RankEq (matrixAct M) (matrixRank len M) := by
  rw [matrixRank_eq]
  apply (rankEq_ap (matrixHom M)).square
    (tuple _).symm.toLinearMap (tuple _).symm.toLinearMap
    (tuple _).symm.surjective (tuple _).symm.injective
  intro x; ext i
  simpa only [matrixHom, LinearEquiv.coe_coe, tuple_symm_apply, matrixAct_apply] using
    (ap_π_matrix (fun j i => (M i j).coeHom) x i)

lemma mass_array [Fintype I] : mass C (I → El X) = Fintype.card I * len X := by
  rw [(Nice.el X).mass_power, mass_el]

lemma matrixRank_ker [Finite I] [Fintype J] (M : Matrix I J (End X)) :
    Nice C (LinearMap.ker (matrixAct M)) ∧
      mass C (LinearMap.ker (matrixAct M)) = Fintype.card J * len X - matrixRank len M := by
  rw [← mass_array]
  exact (rankEq_matrixAct M).nice_mass_ker ((Nice.el X).power _)

lemma matrixRank_diagonal [Fintype I] [DecidableEq I] (f : I → End X) :
    matrixRank len (Matrix.diagonal f) = ∑ i, rk (f i).coeHom := by
  apply (rankEq_matrixAct _).unique
  rw [matrixAct_diagonal]
  exact RankEq.piMap (fun i => rankEq_ap _)

lemma matrixRank_one [Fintype I] [DecidableEq I] :
    matrixRank len (1 : Matrix I I (End X)) = Fintype.card I * len X := by
  rw [← Matrix.diagonal_one, matrixRank_diagonal]
  simp

lemma matrixRank_mul_le_left [Finite I] [Fintype J] [Finite K]
    (M : Matrix I J (End X)) (N : Matrix J K (End X)) :
    matrixRank len (M * N) ≤ matrixRank len M := by
  let := Fintype.ofFinite K
  have h := rankEq_matrixAct (M * N)
  rw [matrixAct_mul] at h
  exact h.le_comp_left (rankEq_matrixAct _)

lemma matrixRank_mul_le_right [Finite I] [Fintype J] [Finite K]
    (M : Matrix I J (End X)) (N : Matrix J K (End X)) :
    matrixRank len (M * N) ≤ matrixRank len N := by
  let := Fintype.ofFinite K
  have h := rankEq_matrixAct (M * N)
  rw [matrixAct_mul] at h
  exact h.le_comp_right (rankEq_matrixAct _)

variable [Finite I] [Finite J] [Finite I'] [Finite J']

lemma matrixRank_nonneg (M : Matrix I J (End X)) : 0 ≤ matrixRank len M :=
  rk_nonneg (matrixHom M)

lemma matrixRank_eq_zero (M : Matrix I J (End X)) : matrixRank len M = 0 ↔ M = 0 := by
  let := Fintype.ofFinite J
  rw [(rankEq_matrixAct M).eq_zero, ← matrixAct_zero, matrixAct_injective.eq_iff]

lemma matrixRank_zero : matrixRank len (0 : Matrix I J (End X)) = 0 :=
  (matrixRank_eq_zero _).mpr rfl

lemma matrixRank_add_le (M N : Matrix I J (End X)) :
    matrixRank len (M + N) ≤ matrixRank len M + matrixRank len N := by
  let := Fintype.ofFinite J
  apply (rankEq_matrixAct M).le_add (rankEq_matrixAct N)
  · rw [← matrixAct_add]
    exact rankEq_matrixAct _
  · exact .inl ((Nice.el X).power _)

lemma matrixRank_le_rows (M : Matrix I J (End X)) :
    matrixRank len M ≤ Nat.card I * len X := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, ← mass_array]
  exact (rankEq_matrixAct M).le_target ((Nice.el X).power _)

lemma matrixRank_le_cols (M : Matrix I J (End X)) :
    matrixRank len M ≤ Nat.card J * len X := by
  let := Fintype.ofFinite J
  rw [Nat.card_eq_fintype_card, ← mass_array]
  exact (rankEq_matrixAct M).le_source ((Nice.el X).power _)

lemma matrixRank_submatrix (M : Matrix I J (End X)) (i : I' → I) (j : J' → J) :
    matrixRank len (M.submatrix i j) ≤ matrixRank len M := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  calc
    _ = matrixRank len
        (((1 : Matrix I I (End X)) * M * (1 : Matrix J J (End X))).submatrix i j) := by simp
    _ ≤ matrixRank len M := by
      rw [Matrix.submatrix_mul _ _ _ id _ bijective_id,
        Matrix.submatrix_mul _ _ _ id _ bijective_id]
      exact (matrixRank_mul_le_left ..).trans (matrixRank_mul_le_right ..)

lemma matrixRank_mono (M : Matrix I J (End X)) (N : Matrix I' J' (End X))
    (e : I → I') (f : J → J') (h : ∀ i j, M i j = N (e i) (f j)) :
    matrixRank len M ≤ matrixRank len N :=
  (show M = N.submatrix e f from Matrix.ext h) ▸ matrixRank_submatrix N e f

lemma matrixRank_congr (M : Matrix I J (End X)) (N : Matrix I' J' (End X))
    (e : I ≃ I') (f : J ≃ J') (h : ∀ i j, M i j = N (e i) (f j)) :
    matrixRank len M = matrixRank len N := by
  apply le_antisymm (matrixRank_mono _ _ _ _ h)
  exact matrixRank_mono _ _ e.symm f.symm (by intros; rw [h]; simp)

lemma matrixRank_reindex (M : Matrix I J (End X)) (e : I ≃ I') (f : J ≃ J') :
    matrixRank len (Matrix.reindex e f M) = matrixRank len M :=
  matrixRank_congr _ _ e.symm f.symm (fun _ _ => rfl)
end

/-!
Ranks of finite matrix tests.
-/
section

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X Y : C}
variable {U : Type*} [AddCommGroup U] [Module (R C) U]
  {V : Type*} [AddCommGroup V] [Module (R C) V]

/-- If $f$ is given by an ordinary matrix after surrounding it with a split
projection (input) and inclusion (output), it has exactly that rank. -/
lemma rankEq_of_matrix [Finite I] [Fintype J]
    {f : U →ₗ[R C] V} (A : Matrix I J (End X))
    (l : U →ₗ[R C] (J → El X)) (r : (I → El X) →ₗ[R C] V)
    (hl : Surjective l) (hr : Function.Injective r)
    (h : ∀ x, f x = r (matrixAct A (l x))) :
    RankEq f (matrixRank len A) := by
  rw [show f = r ∘ₗ matrixAct A ∘ₗ l from LinearMap.ext h]
  exact ((rankEq_matrixAct A).comp_surj hl).inj_comp hr

/-- Any matrix test of a rank-controlled operator has rank at most its rank. -/
lemma RankEq.test [Finite I] [Fintype J]
    {f : U →ₗ[R C] V} {d : ℝ} (hf : RankEq f d) (A : Matrix I J (End X))
    (l : (J → El X) →ₗ[R C] U) (r : V →ₗ[R C] (I → El X))
    (h : ∀ x, matrixAct A x = r (f (l x))) :
    matrixRank len A ≤ d := by
  rw [← hf.eq]
  exact (rankEq_matrixAct A).le_factor hf.nice (.inl ((Nice.el _).power _))
    (f.rangeRestrict ∘ₗ l) (r ∘ₗ (LinearMap.range f).subtype) h

namespace LM
open Series
variable (M : LM I (End X)) (S T : Finset (Cell I))

lemma rankEq_box :
    RankEq (crop S * M * crop T).act (M.boxRank S T) :=
  rankEq_of_matrix (M.box S T) (read T) (write S)
    (read_surjective _) (write_injective _) (M.act_crop_box S T)

lemma boxRank_le {d : ℝ} (h : RankEq M.act d) : M.boxRank S T ≤ d :=
  h.test _ (write T) (read S) (M.box_apply_act S T)

/-- A finite test computing the rank exactly. -/
lemma rankEq_of_box (h : crop S * M * crop T = M) :
    RankEq M.act (M.boxRank S T) := by
  have q := M.rankEq_box S T
  rw [h] at q
  exact q

lemma boxRank_nonneg : 0 ≤ M.boxRank S T := matrixRank_nonneg _

lemma boxRank_le_rows : M.boxRank S T ≤ S.card * len X := by
  simpa [boxRank, Nat.card_eq_fintype_card] using matrixRank_le_rows (M.box S T)

lemma boxRank_le_cols : M.boxRank S T ≤ T.card * len X := by
  simpa [boxRank, Nat.card_eq_fintype_card] using matrixRank_le_cols (M.box S T)

lemma boxRank_zero : (0 : LM I (End X)).boxRank S T = 0 := by
  rw [boxRank, show (0 : LM I (End X)).box S T = 0 from Matrix.ext (by simp)]
  exact matrixRank_zero

lemma boxRank_add_le (N : LM I (End X)) :
    (M + N).boxRank S T ≤ M.boxRank S T + N.boxRank S T := by
  unfold boxRank
  rw [show (M + N).box S T = M.box S T + N.box S T from Matrix.ext (by simp)]
  exact matrixRank_add_le (M.box S T) (N.box S T)

lemma boxRank_mono {S T S' T' : Finset (Cell I)} (hs : S ⊆ S') (ht : T ⊆ T') :
    M.boxRank S T ≤ M.boxRank S' T' :=
  matrixRank_mono _ _ (Set.inclusion hs) (Set.inclusion ht) (fun _ _ => rfl)

lemma Diagonal.boxRank {M : LM I (End X)} (h : M.Diagonal) :
    M.boxRank S S = ∑ i ∈ S, rk (M.entry i i).coeHom := by
  have q : M.box S S = Matrix.diagonal (fun i : S => M.entry i i) := by
    ext i j
    by_cases e : i = j
    · subst j; simp
    · rw [Matrix.diagonal_apply_ne _ e]
      exact h _ _ (fun g => e (Subtype.ext g))
  rw [LM.boxRank, q, matrixRank_diagonal]
  exact S.sum_attach (fun i => rk (M.entry i i).coeHom)

lemma Diagonal.rankEq {M : LM I (End X)} (h : M.Diagonal)
    (hs : ∀ i ∉ S, M.entry i i = 0) :
    RankEq M.act (∑ i ∈ S, rk (M.entry i i).coeHom) := by
  rw [← h.boxRank]
  apply M.rankEq_of_box
  ext i j
  rw [entry_mul_crop, entry_crop_mul]
  by_cases e : i = j
  · subst j
    by_cases q : i ∈ S
    · simp [q]
    · rw [hs i q]; simp
  · rw [h _ _ e]
    simp

lemma rankEq_crop :
    RankEq (crop S : LM I (End X)).act (S.card * len X) := by
  simpa [mass_array] using RankEq.of_factor
    (f := (crop S : LM I (End X)).act)
    ((Nice.el X).power _) (read S) (write S) (read_surjective _) (write_injective _)
    (fun x => (write_read S x).symm)

/-- As a submodule of series: those supported in T whose output under M misses S. -/
def boxKernel : Submodule (R C) (Series I X) :=
  LinearMap.range (crop T).act ⊓ LinearMap.ker (crop S * M).act

omit [Length C] in
lemma mem_boxKernel (x : Series I X) :
    x ∈ M.boxKernel S T ↔ (crop T).act x = x ∧ (crop S).act (M.act x) = 0 := by
  simp only [boxKernel, Submodule.mem_inf, LinearMap.mem_ker, act_mul]
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨x, rfl⟩
    ext i
    by_cases e : i ∈ T <;> simp [e]
  · exact fun h => ⟨x, h⟩

omit [Length C] in
lemma act_mul_eq (N : LM I (End X)) : (M * N).act = M.act ∘ₗ N.act :=
  LinearMap.ext (act_mul M N)

lemma boxKernel_mass :
    Nice C (M.boxKernel S T) ∧
      mass C (M.boxKernel S T) = T.card * len X - M.boxRank S T := by
  apply (rankEq_crop T).intersection
  rw [← act_mul_eq]
  exact M.rankEq_box S T

end LM

/-! ### Several outputs -/

namespace LM
open Series

/-- Matrix for an LM test with multiple outputs. -/
def stack {A : Type*} [Ring A] (M : J → LM I A) (S T : Finset (Cell I)) :
    Matrix (J × S) T A :=
  Matrix.of (fun i j => (M i.1).entry i.2 j)

section
omit [Length C]
variable (S : Finset (Cell I))

def stackRead : (J → Series I X) →ₗ[R C] (J × S → El X) :=
  LinearMap.pi (fun i => eval i.2 ∘ₗ LinearMap.proj i.1)

lemma stackRead_apply (v : J → Series I X) (i) :
    stackRead S v i = v i.1 i.2 := rfl

def stackWrite : (J × S → El X) →ₗ[R C] (J → Series I X) :=
  LinearMap.pi (fun j => write S ∘ₗ LinearMap.pi (fun i => LinearMap.proj (j, i)))

lemma stackWrite_apply (x : J × S → El X) (j) :
    stackWrite S x j = write S (fun i => x (j, i)) := rfl

lemma stackRead_stackWrite (x : J × S → El X) : stackRead S (stackWrite S x) = x := by
  ext i
  rw [stackRead_apply, stackWrite_apply, write_val]

lemma stackWrite_stackRead (v : J → Series I X) (j) :
    stackWrite S (stackRead S v) j = (crop S).act (v j) :=
  write_read S (v j)

lemma stackWrite_injective : Function.Injective (stackWrite (X := X) (J := J) S) :=
  LeftInverse.injective (stackRead_stackWrite S)
end
variable (M : J → LM I (End X)) (S T : Finset (Cell I))

omit [Length C] in
lemma stack_act (x) : matrixAct (stack M S T) x =
    stackRead S (fun j => (M j).act (write T x)) := by
  funext i
  exact congrFun ((M i.1).box_apply_act S T x) i.2

variable [Finite J]

lemma rankEq_stack :
    RankEq (LinearMap.pi (fun j => (crop S * M j * crop T).act))
      (matrixRank len (stack M S T)) := by
  apply rankEq_of_matrix _ (read T) (stackWrite S) (read_surjective _) (stackWrite_injective _)
  intro x; funext j
  rw [stack_act, stackWrite_stackRead]
  simp [write_read]

lemma rankEq_of_stack (h : ∀ j, crop S * M j * crop T = M j) :
    RankEq (LinearMap.pi (fun j => (M j).act)) (matrixRank len (stack M S T)) := by
  simpa only [h] using rankEq_stack M S T

lemma stack_le {d : ℝ} (h : RankEq (LinearMap.pi (fun j => (M j).act)) d) :
    matrixRank len (stack M S T) ≤ d :=
  h.test _ (write T) (stackRead S) (stack_act M S T)

lemma rankEq_stack_sup (h : ∀ j, crop S * M j * crop S = M j) :
    RankEq (LinearMap.pi (fun j => (M j).act)) (⨆ T, matrixRank len (stack M T T)) := by
  have r := rankEq_of_stack M S S h
  have e : (⨆ T, matrixRank len (stack M T T)) = matrixRank len (stack M S S) :=
    ciSup_eq_of_forall_le_of_forall_lt_exists_gt
      (fun T => stack_le M T T r) (fun d hd => ⟨S, hd⟩)
  rw [e]; exact r

end LM
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
