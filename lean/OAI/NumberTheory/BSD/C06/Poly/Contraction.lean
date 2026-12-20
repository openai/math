module

public import OAI.NumberTheory.BSD.C06.Poly.TestAPI
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C06.Poly.Five
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.EP.Circuits
open scoped Quaternion
open Finset

variable {K : Set Color} {b s : Scope} {c d : Color}

/-- Two fresh orthonormal bases. The second one goes backwards. -/
public structure Bases (K : Set Color) (b : Scope) (c d : Color) where
  fwd : Fin 4 → Test
  rev : Fin 4 → Test
  fwd_is : ∀ i, (fwd i).Is K b c d (qb i)
  rev_is : ∀ i, (rev i).Is K b d c (star (qb i))
  fwd_disj : Pairwise fun i j => Disjoint (fwd i).scope (fwd j).scope
  rev_disj : Pairwise fun i j => Disjoint (rev i).scope (rev j).scope
  disj : ∀ i j, Disjoint (fwd i).scope (rev j).scope

namespace Bases

@[expose] public def weaken (F : Bases K b c d) {b' : Scope} (h : b' ⊆ b) :
    Bases K b' c d where
  fwd := F.fwd
  rev := F.rev
  fwd_is i := (F.fwd_is i).weaken h
  rev_is i := (F.rev_is i).weaken h
  fwd_disj := F.fwd_disj
  rev_disj := F.rev_disj
  disj := F.disj

lemma many (hc : c ∈ K) (hd : d ∈ K) (b : Scope) {n : ℕ} (q : Fin n → ℍ)
    (hq : ∀ i, ‖q i‖ = 1) :
    ∃ f : Fin n → Test, (∀ i, (f i).Is K b c d (q i)) ∧
      Pairwise fun i j => Disjoint (f i).scope (f j).scope := by
  induction n generalizing b with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun {i} => i.elim0⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := fresh_is hc hd b (.mk _ (hq 0))
    obtain ⟨f, hf, d⟩ := ih (b ∪ t.scope) (fun i => q i.succ) (fun i => hq _)
    refine ⟨Fin.cons t f, Fin.cases ht (fun i => (hf i).weaken subset_union_left), ?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> intro ne
    · exact (ne rfl).elim
    · exact (hf _).ok.disj_test.mono_left subset_union_right
    · exact ((hf _).ok.disj_test.mono_left subset_union_right).symm
    · exact d (fun e => ne (congrArg Fin.succ e))

public theorem exists_bases (hc : c ∈ K) (hd : d ∈ K) (b : Scope) :
    Nonempty (Bases K b c d) := by
  obtain ⟨f, hf, df⟩ := many hc hd b qb qb.norm_eq_one
  obtain ⟨g, hg, dg⟩ := many hd hc (b ∪ axes (univ.image f))
    (fun i => star (qb i)) (fun i => (norm_star _).trans (qb.norm_eq_one i))
  refine ⟨⟨f, g, hf, fun i => (hg i).weaken subset_union_left, df, dg,
    fun i j => (hg j).ok.disj_test.mono_left ?_⟩⟩
  exact (scope_subset_axes (mem_image_of_mem f (mem_univ i))).trans subset_union_right

lemma ok_of_bunch {T : Finset Test} (hb : Bunch T) (h : ∀ t ∈ T, OK K b {t}) :
    OK K b T where
  bunch := hb
  disj := by
    rw [disjoint_left]
    intro i hi hm
    obtain ⟨t, ht, hm⟩ := mem_biUnion.mp hm
    exact disjoint_left.mp (h t ht).disj_test hi hm
  colors := by
    intro i hm
    obtain ⟨t, ht, hm⟩ := mem_biUnion.mp hm
    exact (ok_singleton.mp (h t ht)).2 hm

variable (F : Bases K b c d)

def pool (r t : Finset (Fin 4)) := r.image F.fwd ∪ t.image F.rev

lemma ok (r t : Finset (Fin 4)) : OK K b (F.pool r t) := by
  apply ok_of_bunch
  · intro x hx y hy ne
    change x ∈ F.pool r t at hx
    change y ∈ F.pool r t at hy
    simp only [pool, mem_union, mem_image] at hx hy
    rcases hx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rcases hy with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact F.fwd_disj fun e => ne (congrArg _ e)
    · exact F.disj ..
    · exact (F.disj ..).symm
    · exact F.rev_disj fun e => ne (congrArg _ e)
  · intro x hx
    simp only [pool, mem_union, mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact (F.fwd_is _).ok
    · exact (F.rev_is _).ok

variable {r t : Finset (Fin 4)} {i j : Fin 4}

lemma disj_pair (hi : i ∉ r) (hj : j ∉ t) :
    Disjoint (F.pool r t) {F.fwd i, F.rev j} := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [pool, mem_union, mem_image] at hx
  simp only [mem_insert, mem_singleton] at hx'
  rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> rcases hx' with e | e
  · exact test_ne (F.fwd_disj (show k ≠ i from by rintro rfl; contradiction)) e
  · exact test_ne (F.disj ..) e
  · exact test_ne (F.disj ..) e.symm
  · exact test_ne (F.rev_disj (show k ≠ j from by rintro rfl; contradiction)) e

lemma pool_insert :
    F.pool (insert i r) (insert j t) = F.pool r t ∪ {F.fwd i, F.rev j} := by
  simp only [pool, image_insert, insert_union, union_insert, union_singleton, insert_comm]

lemma pool_empty : F.pool ∅ ∅ = ∅ := by simp [pool]

lemma pool_singleton : F.pool {i} {j} = {F.fwd i, F.rev j} := by simp [pool]

lemma fwd_scope (hi : i ∈ r) : (F.fwd i).scope ⊆ axes (F.pool r t) :=
  scope_subset_axes (mem_union_left _ (mem_image_of_mem _ hi))

lemma rev_scope (hj : j ∈ t) : (F.rev j).scope ⊆ axes (F.pool r t) :=
  scope_subset_axes (mem_union_right _ (mem_image_of_mem _ hj))

def matchOp (i j : Fin 4) : Op :=
  e (F.fwd i).a.row (F.rev j).b.row * e (F.fwd i).b.row (F.rev j).a.row

lemma match_on {v : Scope} (hi : (F.fwd i).scope ⊆ v) (hj : (F.rev j).scope ⊆ v) :
    (F.matchOp i j).On v :=
  .mul (.e ((F.fwd i).good_a.2.trans hi) ((F.rev j).good_b.2.trans hj))
    (.e ((F.fwd i).good_b.2.trans hi) ((F.rev j).good_a.2.trans hj))

variable {τ P : Family} {W : Width} {z : Op}

lemma match_val (qt : QT τ) (i j : Fin 4) :
    (F.matchOp i j • τ {F.fwd i, F.rev j}) 0 = if i = j then -2 else 0 := by
  have cf := F.fwd_is i
  have cr := F.rev_is j
  have h := qt.cycle₂ _ _ (F.disj i j)
  rw [matchOp, e_comm, mul_comm, h.tr (cf.dst.trans cr.src.symm) (cr.dst.trans cf.src.symm),
    cf.label, cr.label, qre_mul_comm, ← Quaternion.inner_def,
    orthonormal_iff_ite.mp qb.orthonormal]
  split <;> simp

variable (h : IsXP τ K b s P) (hw : W.In s)
include h hw

lemma peel (hi : i ∉ r) (hj : j ∉ t)
    (hz : z.On (s ∪ axes (F.pool r t))) :
    ((z * F.matchOp i j) • P (F.pool (insert i r) (insert j t))) W =
      (z • P (F.pool r t)) W * (if i = j then -2 else 0) := by
  have ho := F.ok (insert i r) (insert j t)
  rw [pool_insert] at ho ⊢
  have hm : (F.matchOp i j).On (axes {F.fwd i, F.rev j}) :=
    F.match_on (scope_subset_axes (by simp)) (scope_subset_axes (by simp))
  rw [((h.split ho (F.disj_pair hi hj)).ops hz hm).left (hw.mono subset_union_left),
    F.match_val h.qt]

lemma diag (hz : z.On (s ∪ axes (F.pool r r))) {p : Finset (Fin 4)}
    (d : Disjoint p r) :
    ((z * ∏ i ∈ p, F.matchOp i i) • P (F.pool (p ∪ r) (p ∪ r))) W =
      (z • P (F.pool r r)) W * (-2)^p.card := by
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, insert_union, pow_succ, ← mul_assoc,
      mul_right_comm z]
    obtain ⟨hir, d⟩ := disjoint_insert_left.mp d
    have hin : i ∉ p ∪ r := by simp [hi, hir]
    rw [F.peel h hw hin hin, ite_eq_left rfl, ih d, mul_assoc]
    refine .mul (hz.mono (union_subset_union_right (axes_mono ?_))) (.prod fun j hj => ?_)
    · exact union_subset_union (image_subset_image subset_union_right)
        (image_subset_image subset_union_right)
    · exact (F.match_on (F.fwd_scope (mem_union_left _ hj))
        (F.rev_scope (mem_union_left _ hj))).mono subset_union_right

omit h hw

abbrev Idx := Option (Fin 4)

def Sparse (s : Scope) (M : Matrix Idx Idx Op) : Prop :=
  (∀ i j, M (some i) (some j) = F.matchOp i j) ∧
  ∀ r t (l k : Idx), (∀ i, l = some i → i ∈ r) → (∀ j, k = some j → j ∈ t) →
    (M l k).On (s ∪ axes (F.pool r t))

variable {M : Matrix Idx Idx Op}
include h hw

lemma zero_off (hs : F.Sparse s M) (σ : Equiv.Perm Idx)
    (hm : σ (some j) = some i) (ne : i ≠ j) :
    ((∏ l, M (σ l) l) • P (F.pool univ univ)) W = 0 := by
  let z := ∏ l ∈ univ.erase (some j), M (σ l) l
  have hz : z.On (s ∪ axes (F.pool (univ.erase i) (univ.erase j))) := by
    apply Op.On.prod
    intro l hl
    have n := (mem_erase.mp hl).1
    apply hs.2
    · intro p hp
      exact mem_erase.mpr ⟨fun e => n (σ.injective (by rw [hp, hm, e])), mem_univ _⟩
    · intro p hp
      exact mem_erase.mpr ⟨fun e => n (by rw [hp, e]), mem_univ _⟩
  rw [← prod_erase_mul _ _ (mem_univ (some j)), hm, hs.1]
  have e := F.peel h hw (notMem_erase i univ) (notMem_erase j univ) hz
  rwa [ite_eq_right ne, mul_zero, insert_erase (mem_univ _), insert_erase (mem_univ _)] at e

lemma sparse (hs : F.Sparse s M) (hd : M.det = 0) :
    (M none none • P ∅) W =
      -1 / 2 * ∑ i, ((M (some i) none * M none (some i)) • P {F.fwd i, F.rev i}) W := by
  let L : Op →+ ℝ := {
    toFun := fun z => (z • P (F.pool univ univ)) W
    map_zero' := by rw [zero_smul, Poly.zero_apply]
    map_add' := by intros; rw [add_smul, Poly.add_apply]
  }
  have det := sparse_det L M hd fun σ _ _ e n => F.zero_off h hw hs σ e n.symm
  simp only [hs.1] at det
  have val : L (M none none * ∏ i, F.matchOp i i) = (M none none • P ∅) W * (-2)^4 := by
    have hz := hs.2 ∅ ∅ none none (by simp) (by simp)
    simpa only [union_empty, pool_empty, card_univ, Fintype.card_fin] using!
      F.diag h hw hz (p := univ) (by simp)
  have term (i : Fin 4) : L (M (some i) none * M none (some i) *
      ∏ j ∈ univ.erase i, F.matchOp j j) =
      ((M (some i) none * M none (some i)) • P {F.fwd i, F.rev i}) W * (-2)^3 := by
    have hz := (hs.2 {i} {i} (some i) none (by simp [eq_comm]) (by simp)).mul
      (hs.2 {i} {i} none (some i) (by simp) (by simp [eq_comm]))
    have d := F.diag h hw hz (p := univ.erase i) (by simp)
    rw [union_singleton, insert_erase (mem_univ _), pool_singleton,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at d
    exact d
  simp only [val, term, ← Finset.sum_mul] at det
  linear_combination det / 16

variable {x x' y y' : MarkRow}

public theorem contraction (hx : RealRowIn s c x) (hy : RealRowIn s d y)
    (hx' : RealRowIn s c x') (hy' : RealRowIn s d y') :
    ((e x x' * e y y') • P ∅) W =
      -1 / 2 * ∑ i, (((F.fwd i).op x y * (F.rev i).op y' x') • P {F.fwd i, F.rev i}) W := by
  let A (l : Idx) := l.elim x' (fun i => (F.fwd i).a.row)
  let B (l : Idx) := l.elim y' (fun i => (F.fwd i).b.row)
  let X (l : Idx) := l.elim x (fun i => (F.rev i).b.row)
  let Y (l : Idx) := l.elim y (fun i => (F.rev i).a.row)
  let M := Matrix.of fun l k => e (A l) (X k) * e (B l) (Y k)
  have hd : M.det = 0 := by
    apply det_e_mul_e (c := c) (d := d)
    · rintro (_ | i)
      · exact hx'.1
      · change RealRow c (F.fwd i).a.row
        -- avoid dependent rewrite
        exact (congrArg (fun z => RealRow z (F.fwd i).a.row)
          (F.fwd_is i).src).mp (F.fwd i).real_a
    · rintro (_ | i)
      · exact hy'.1
      · exact (congrArg (fun z => RealRow z (F.fwd i).b.row)
          (F.fwd_is i).dst).mp (F.fwd i).real_b
    · rintro (_ | i)
      · exact hx.1
      · exact (congrArg (fun z => RealRow z (F.rev i).b.row)
          (F.rev_is i).dst).mp (F.rev i).real_b
    · rintro (_ | i)
      · exact hy.1
      · exact (congrArg (fun z => RealRow z (F.rev i).a.row)
          (F.rev_is i).src).mp (F.rev i).real_a
    · simp [Idx]
  have fw (i : Fin 4) : M (some i) none = (F.fwd i).op x y :=
    congrArg (· * _) (e_comm _ _)
  have rv (i : Fin 4) : M none (some i) = (F.rev i).op y' x' := by
    rw [Test.op, mul_comm, e_comm]
    rfl
  have base : e x x' * e y y' = M none none :=
    congrArg₂ (· * ·) (e_comm _ _) (e_comm _ _)
  have hs : F.Sparse s M := by
    refine ⟨fun _ _ => rfl, ?_⟩
    rintro r t (_ | i) (_ | j) hi hj
    · rw [← base]
      exact ((Op.On.e hx.2 hx'.2).mul (.e hy.2 hy'.2)).mono subset_union_left
    · rw [rv]
      exact (F.rev j).op_on ((F.rev_scope (hj j rfl)).trans subset_union_right)
        (hy'.2.trans subset_union_left) (hx'.2.trans subset_union_left)
    · rw [fw]
      exact (F.fwd i).op_on ((F.fwd_scope (hi i rfl)).trans subset_union_right)
        (hx.2.trans subset_union_left) (hy.2.trans subset_union_left)
    · exact (F.match_on (F.fwd_scope (hi i rfl)) (F.rev_scope (hj j rfl))).mono subset_union_right
  rw [base, F.sparse h hw hs hd]
  simp only [fw, rv]

end Bases
end OAI.NumberTheory.BSD.EP.Circuits
