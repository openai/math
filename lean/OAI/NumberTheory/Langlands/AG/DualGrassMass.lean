module

public import OAI.NumberTheory.Langlands.AG.ChowSegre
public import OAI.NumberTheory.Langlands.AG.ChowFlat
import OAI.NumberTheory.Langlands.AG.QC.TensorFunctor
import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
import OAI.NumberTheory.Langlands.GrassDuality

/-! # Mass of dual projective space -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    {X Y : Space k} {n : ℕ}

omit [Orientation k] in
lemma Op.ProjLaw.integral_top_add {f : Y ⟶ X} {α : Op f} {ξ : A Y}
    (h : α.ProjLaw ξ (n+1)) (b : A X) :
    α.integral ((ξ + A.pull f b)^n) = 1 := by
  rw [add_pow,map_sum,Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
    pow_zero,Nat.cast_one,mul_one,mul_one, h.integral_pow (by omega), ite_eq_left rfl]
  suffices ∀ i ∈ Finset.range n,
      α.integral (ξ^i * (A.pull f b)^(n-i) * (n.choose i : A Y)) = 0 by
    rw [Finset.sum_eq_zero this,zero_add]
  intro i hi; rw [Finset.mem_range] at hi
  rw [mul_assoc,mul_comm,
    ← map_natCast (A.pull f) (n.choose i), ← map_pow, ← map_mul,
    α.integral_pull_mul h.proper, h.integral_pow (by omega), ite_eq_right (by omega), mul_zero]

variable [ChernAPI k]

lemma c1_dual_add (L : QC.Line X) : c1 L.dual + c1 L = 0 := by
  let U := QC.Line.one X
  rw [← c1_mul, c1_iso (M := U) L.evalIso]
  refine add_left_cancel (a := c1 L) ?_
  rw [add_zero, ← c1_mul]
  exact c1_iso ((QC.tensorRightUnit X).app _)

lemma chern_dual_one (E : Bund X) (he : E.obj.HasRank 1) :
    chern (QC.dual E) 1 = -chern E.obj 1 :=
  eq_neg_of_add_eq_zero_left (c1_dual_add ⟨_,he⟩)

namespace Grass
variable {E : Bund X} (h : E.obj.HasRank (n+1))

private lemma relation :
    A.pull (duality E h).hom (hyperplane (QC.dual E)) +
        A.pull (π E.obj n) (chern E.obj 1) = chern (Q E.obj n) 1 := by
  have hk : (K E.obj n).HasRank 1 := by simpa using hasRank_K n h
  have hq := (hasRank_Q E.obj n).isBundle
  have he := h.isBundle
  rw [hyperplane, ← chern_pull (hasRank_Q ..).isBundle, ← chern_pull he,
    chern_iso ((hasRank_Q ..).isBundle.pull _) (dualityQuotient E h),
    chern_dual_one _ hk,
    chern_ses hk.isBundle (he.pull (π _ n)) hq (ι ..) (q ..)
      (fun _ x => ⟨injective_ι x,exact_ι_q x,surjective_q _ _ x⟩)]
  simp [Finset.Nat.antidiagonal_succ, chern_zero hk.isBundle, chern_zero hq]

variable [FlatBasic k] [ProjChowAPI k]

lemma dual_mass {M : QC X} (h : M.HasRank (n+1)) :
    (flatOp (π M n)).integral (chern (Q M n) 1 ^ n) = 1 := by
  let E : Bund X := ⟨_,h.isBundle⟩
  have h' : E.obj.HasRank (n+1) := h
  let b := hyperplane (QC.dual E) + A.pull (π (QC.dual E) 1) (chern E.obj 1)
  let f := (duality E h').hom
  have eq : A.pull f (b ^ n) = chern (Q E.obj n) 1 ^ n := by
    simp only [b,map_pow,map_add, ← A.pull_comp,f,duality_hom_π,relation h']
  have hr := h'.dual
  have hf := BProper.iso f
  have hx : (flatOp f).integral (A.pull f (b^n)) = b^n := by
    rw [← mul_one (A.pull f (b ^ n)), Op.integral_pull_mul _ hf, flatOp_iso, BEquiv.integral_one,mul_one]
  rw [← eq, ← flatOp_thenAs (grass_smooth hr _).flat (BSmooth.iso f).flat
    (duality_hom_π E h'), Op.integral_thenAs _ _ (grass_proper hr.isBundle _) hf,hx]
  exact (projLaw hr).integral_top_add _

end OAI.NumberTheory.Langlands.AG.Grass
