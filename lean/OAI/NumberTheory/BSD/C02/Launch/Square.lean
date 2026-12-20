module

public import OAI.NumberTheory.BSD.C02.Graphs.Defs
public import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Graphs
open Lit Filter
open scoped Kronecker

variable {F : NF} {i j k : ℕ}

abbrev Squares (F : NF) (j : ℕ) := ∀ D, Matrix (Idx j D) (Idx j D) F

namespace Growth

variable {M N : Squares F j} {a b : ℝ}

lemma zero : Growth (0 : Squares F j) 0 := by
  simp [Growth, Real.exp_nonneg]

lemma binary (h : ∀ D i j, M D i j = 0 ∨ M D i j = 1) : Growth M 0 := by
  refine ⟨le_rfl, fun ε hε => .of_forall fun D f i j => ?_⟩
  have he := Real.one_le_exp (show 0 ≤ K D * (0 + ε) by positivity)
  rcases h D i j with e|e
  · simpa [e] using (zero_le_one.trans he)
  · simpa [e] using he

lemma one : Growth (1 : Squares F j) 0 :=
  binary (fun D _ _ => by simp only [Pi.one_apply, Matrix.one_apply]; split <;> simp)

lemma mono (h : Growth M a) (hab : a ≤ b) : Growth M b := by
  refine ⟨h.1.trans hab, fun ε hε => ?_⟩
  filter_upwards [h.2 ε hε] with _ hD f i j
  exact (hD f i j).trans (by gcongr)

lemma transpose (h : Growth M a) : Growth (fun D => (M D).transpose) a :=
  ⟨h.1, fun ε hε => (h.2 ε hε).mono fun _ hD f i j => hD f j i⟩

lemma neg (h : Growth M a) : Growth (-M) a :=
  ⟨h.1, fun ε hε => (h.2 ε hε).mono fun _ hD f i j => by simpa using hD f i j⟩

open Real (exp) in
lemma add (h : Growth M a) (g : Growth N a) : Growth (M+N) a := by
  refine ⟨h.1, fun ε hε => ?_⟩
  have lim := Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp K_tendsto).atTop_mul_const (half_pos hε))
  filter_upwards [h.2 _ (half_pos hε), g.2 _ (half_pos hε), lim.eventually (eventually_ge_atTop 2)]
    with D hD gD h2 f i j
  rw [Pi.add_apply, Matrix.add_apply, map_add]
  refine (norm_add_le ..).trans ((add_le_add (hD f i j) (gD f i j)).trans ?_)
  rw [← two_mul]
  calc
    _ ≤ exp ((K D) * (ε/2)) * exp (_ * _) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma sub (h : Growth M a) (g : Growth N a) : Growth (M-N) a := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

open Real (exp) in
lemma mul (h : Growth M a) (g : Growth N b) : Growth (M*N) (a+b) := by
  refine ⟨add_nonneg h.1 g.1, fun ε hε => ?_⟩
  have he : 0 < ε / 3 := by positivity
  have lim := (Real.summable_pow_mul_exp_neg_nat_mul j he).tendsto_atTop_zero
  filter_upwards [h.2 _ he, g.2 _ he, (lim.comp K_tendsto).eventually
    (ge_mem_nhds zero_lt_one)] with D hD gD hl f r c
  have hl' : (K D : ℝ)^j ≤ exp (K D * (ε/3)) := by
    change _ * exp (_ * _) ≤ 1 at hl
    rwa [neg_mul, mul_comm _ (K D : ℝ), Real.exp_neg, ← div_eq_mul_inv,
      div_le_one (Real.exp_pos _)] at hl
  rw [Pi.mul_apply, Matrix.mul_apply, map_sum]
  let A := K D * (a + ε/3)
  let B := K D * (b + ε/3)
  calc
    _ ≤ ∑ _t : Idx j D, exp A * exp B :=
      norm_sum_le_of_le _ (fun t _ => by
        rw [map_mul, norm_mul]
        exact mul_le_mul (hD f r t) (gD f t c) (norm_nonneg _) (Real.exp_nonneg _))
    _ ≤ exp (K D * (ε/3)) * exp (A+B) := by
      rw [← Real.exp_add, Finset.sum_const, Finset.card_univ, card_idx, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right hl' (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold A B; ring

lemma tens (e : i + j = k)
    {M : Squares F i} (h : Growth M a) (g : Growth N b) :
    Growth (fun D => Matrix.reindex (append e D) (append e D) (M D ⊗ₖ N D)) (a+b) := by
  refine ⟨add_nonneg h.1 g.1, fun ε hε => ?_⟩
  filter_upwards [h.2 _ (half_pos hε), g.2 _ (half_pos hε)] with D hD gD f r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    map_mul, norm_mul]
  refine (mul_le_mul (hD f _ _) (gD f _ _) (norm_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

end Growth

namespace Sq

/-- Ring structure, via transfer from the appropriate subring of a product. -/
def ring (F : NF) (j : ℕ) : Subring (Squares F j) where
  carrier := {M | (∀ D i j, IsIntegral ℤ (M D i j)) ∧ ∃ b, Growth M b}
  zero_mem' := ⟨fun _ _ _ => isIntegral_zero, 0, Growth.zero⟩
  one_mem' := ⟨fun _ _ _ => by
    rw [Pi.one_apply, Matrix.one_apply]
    split
    · exact isIntegral_one
    · exact isIntegral_zero, 0, Growth.one⟩
  neg_mem' := by
    rintro M ⟨m,a,h⟩
    exact ⟨fun _ _ _ => (m ..).neg, a, h.neg⟩
  add_mem' := by
    rintro M N ⟨m,a,h⟩ ⟨n,b,g⟩
    exact ⟨fun _ _ _ => (m ..).add (n ..), max a b,
      (h.mono (le_max_left ..)).add (g.mono (le_max_right ..))⟩
  mul_mem' := by
    rintro M N ⟨m,a,h⟩ ⟨n,b,g⟩
    exact ⟨fun _ _ _ => IsIntegral.sum _ fun _ _ => (m ..).mul (n ..), a+b, h.mul g⟩

def asRing : Sq F j ≃ ring F j where
  toFun M := ⟨M.val, M.integral, M.growth⟩
  invFun M := ⟨M.val, M.property.1, M.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Ring (Sq F j) := asRing.ring

def eval (F : NF) (j : ℕ) (D : ℕ+) : Sq F j →+* Matrix (Idx j D) (Idx j D) F where
  toFun M := M D
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[ext] theorem ext {M N : Sq F j} (h : ∀ D, M D = N D) : M = N := DFunLike.ext _ _ h

variable (M N : Sq F j) (D : ℕ+)

@[simp] theorem eval_apply : eval F j D M = M D := rfl
@[simp] theorem zero_apply : (0 : Sq F j) D = 0 := rfl
@[simp] theorem one_apply : (1 : Sq F j) D = 1 := rfl
@[simp] theorem add_apply : (M + N) D = M D + N D := rfl
@[simp] theorem mul_apply : (M * N) D = M D * N D := rfl
@[simp] theorem sub_apply : (M - N) D = M D - N D := rfl
@[simp] theorem neg_apply : (-M) D = -(M D) := rfl

def transpose : Sq F j :=
  ⟨fun D => (M D).transpose, fun _ _ _ => M.integral ..,
    M.growth.imp (fun _ => Growth.transpose)⟩

@[simp] theorem transpose_apply : M.transpose D = (M D).transpose := rfl

def tens (e : i + j = k) (M : Sq F i) (N : Sq F j) : Sq F k where
  val D := Matrix.reindex (append e D) (append e D) (M D ⊗ₖ N D)
  integral _ _ _ := (M.integral ..).mul (N.integral ..)
  growth := by
    obtain ⟨a,h⟩ := M.growth
    obtain ⟨b,g⟩ := N.growth
    exact ⟨a+b, h.tens e g⟩

theorem tens_apply (e : i + j = k) (M : Sq F i) (N : Sq F j) (D : ℕ+) :
    M.tens e N D = Matrix.reindex (append e D) (append e D) (M D ⊗ₖ N D) := rfl

theorem tens_append (e : i + j = k) (M : Sq F i) (N : Sq F j) {D} (a b c d) :
    M.tens e N D (append e D (a, b)) (append e D (c, d)) = M D a c * N D b d := by
  rw [tens_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- Exchange of tuple blocks. -/
def braid (F : NF) (e : i + j = k) (e' : j + i = k) : Sq F k where
  val D := Matrix.of fun a c => if swap e e' D c = a then 1 else 0
  integral _ _ _ := by
    rw [Matrix.of_apply]; split
    · exact isIntegral_one
    · exact isIntegral_zero
  growth := ⟨0, Growth.binary (fun _ _ _ => by rw [Matrix.of_apply]; split <;> simp)⟩

theorem braid_def (F : NF) (e : i + j = k) (e' : j + i = k) :
    IsSwap e e' (braid F e e') := fun _ _ _ => rfl

end Sq
end OAI.NumberTheory.BSD.C02.Graphs
