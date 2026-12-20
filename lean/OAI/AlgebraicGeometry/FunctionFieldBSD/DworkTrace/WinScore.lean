module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Matrix
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.WinCmp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Square
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Witt

/-!
# Score via window matrices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function La

variable {p k z M : ℕ} [Fact p.Prime]

private lemma lang {α : Wn p k} (hu : IsUnit α) (ha : aWn p k α = z * α) :
    (∀ t, t - z • φWn p k t = 0 ↔ ∃ x, α * znWn p k x = t) ∧
      Surjective (fun t => t - z • φWn p k t) := by
  have eq : (z : Wn p k) * φWn p k α = α := by
    rw [← map_natCast (φWn p k), ← map_mul, ← ha]
    exact (aWn p k).symm_apply_apply _
  have twist x : α * x - z • φWn p k (α * x) = α * (x - φWn p k x) := by
    rw [nsmul_eq_mul,map_mul,← mul_assoc,eq,mul_sub]

  constructor <;> intro t <;> obtain ⟨t,rfl⟩ := hu.dvd (a := t)
  · simp only [twist,hu.mul_right_eq_zero,hu.mul_right_inj]
    exact exact_φWn p k t
  · obtain ⟨x,rfl⟩ := surjective_sub_φWn p k t
    exact ⟨_,twist x⟩

variable {I : Type}

private def embed (α : Wn p k) : ((I × win M) → ZMod (p^k)) →+ Slot p I k M where
  toFun x i := α * znWn p k (x i)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

private lemma ses {α : Wn p k} (hu : IsUnit α) (ha : aWn p k α = z * α)
    {φ : Slot p I k M →+ Slot p I k M} (eq : ∀ x i, φ x i = φWn p k (x i)) :
    LangSES z (embed α) φ := by
  refine ⟨fun x y e => funext fun i => znWn_injective p k (hu.mul_right_inj.mp (congrFun e i)),
    fun x => ?_,fun x => ?_⟩
  · simp only [Set.mem_range,funext_iff,Pi.sub_apply,Pi.smul_apply,eq,Pi.zero_apply,(lang hu ha).1]
    exact Classical.skolem
  · choose y hy using fun i => (lang hu ha).2 (x i)
    exact ⟨y, funext fun i => by simpa [eq] using hy i⟩

variable [Fintype I] [DecidableEq I]

private lemma edge {P : Coefs p I} {diag : I → ℕ} {α : Wn p k}
    (ha : aWn p k α = z * α)
    {h : Slot p I k M →+ Slot p I k M} (rule : Slot.Rule p P diag h)
    (x) : h (embed α x) = embed α (redMat k (hor P diag M z) x) := by
  have fixed y : aWn p k (znWn p k y) = znWn p k y := by
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective y
    simp
  funext ⟨i,j⟩
  rw [rule]
  change _ = α * znWn p k (((hor P diag M z).map (PadicInt.toZModPow k)).mulVec x (i,j))
  simp [embed,Matrix.mulVec,dotProduct,hor,winMat,znWn_toZModPow,sub_mul,
    Finset.sum_sub_distrib,Matrix.diagonal_apply,ha,fixed,nsmul_eq_mul]
  rw [mul_sub]
  congr 1
  · simp [apply_ite (zWn p k),ite_mul]
    exact mul_left_comm ..
  · rw [Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [mul_comm (z:Wn p k) α, mul_assoc, mul_left_comm _ α,
      mul_left_comm _ (z:Wn p k), mul_assoc]

def Horizon (P V : Coefs p I) (diag : I → ℕ) (m M : ℕ) (w : ℤ) : Prop :=
  let A := hor P diag M (probe p m)
  let B := hor V (fun _ => 1) (M/2) (probe p m)
  InvCost A (m^2/2) ∧ InvCost B (m^2/2) ∧
  (A.det.valuation : ℤ) - B.det.valuation = w

theorem win_score {P V : Coefs p I} {diag : I → ℕ} {F : Sel.Frame} {m : ℕ} (hm : 0 < m) {w : ℤ}
    (cmp : ∀ k, 0 < k → k ≤ m^2 → WinCmp p P V diag k M _ (TΦ F (p^k)))
    (horz : Horizon P V diag m M w) : Score F p m w := by
  suffices h : ∀ k, 0 < k → k ≤ m^2 → Profile p (runCx F p m k) ∧
      (k=m^2 → net p (runCx F p m k) = w) from
    ⟨fun k h₁ h₂ => (h k h₁ h₂).1,(h _ (pow_pos hm _) le_rfl).2 rfl⟩
  intro k pos le
  obtain ⟨S,t,b,φ,ht,hb,eq⟩ := cmp k pos le
  obtain ⟨α,hu,h⟩ := exists_eigen_aWn p k hm
  have ha : aWn p k α = probe p m * α := by simpa [probe] using h
  obtain ⟨pr,n⟩ := profile_square φ eq _ _ _ _ (ses hu ha ht) (ses hu ha hb)
    (edge ha t) (edge ha b)
  refine ⟨pr,?_⟩
  rintro rfl
  exact (n horz.1 horz.2.1).trans horz.2.2

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
