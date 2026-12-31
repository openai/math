module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Match.Efficient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Quantize
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Hex.HexWidth
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.CAT0Mean
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Pool

/-!
# Nearby zero-width flag for any coded charge
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators

namespace Hex

open bipro Recording
open scoped Ac

private theorem invariant
    {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
    {U : Type*} [AddGroup U] [Fintype U] (g : U → IsoA E E)
    (add : ∀ u v, g (u + v) = (g u).trans (g v))
    {F : Score (Sb E)} (h : F.L2) {r : ℝ} (hr : ∀ u, cost F (g u) ≤ r) :
    ∃ A : Score (Sb E), A.L2 ∧ F.nd2 A ≤ r ∧ ∀ u, (g u).score A = A := by
  let x : Score2 (Sb E) := ⟨F,h⟩
  let f (u : U) (z : Score2 (Sb E)) : Score2 (Sb E) :=
    ⟨(g u).score z.toScore, by simpa using z.l2⟩
  obtain ⟨a,ha⟩ := exists_isGeoMean (geoWeights_one Finset.univ_nonempty)
    (fun u => f u x)
  refine ⟨a.toScore,a.l2, ?_, fun u => ?_⟩
  · have e := (isGeoMean_const ha.weights x).dist_le ha
    simp only [one_mul, Score2.dist_eq] at e
    apply (mul_le_mul_iff_right₀ ha.weights.pos).mp
    rw [Score.nd2, ← mul_div_assoc]
    apply le_trans (div_le_div_of_nonneg_right e (Real.sqrt_nonneg _))
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ => by rw [one_mul]; exact hr u

  · suffices a = f u a by exact congrArg Score2.toScore this.symm
    apply ha.eq_of_le
    apply le_of_eq
    symm
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun v => ?_
    have e : f (Equiv.addRight u v) x = f u (f v x) :=
      Score2.toScore_injective (by simp [f,add,IsoA.trans_score])
    have iso (z w : Score2 (Sb E)) : dist (f u z) (f u w) = dist z w := by
      simp [Score2.dist_eq, f, IsoA.score]
    simp only [e,iso]

variable {I : Type*} [Fintype I] {S : Type*} [Finite S]
  {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {X : S → C} (F : Score (Sb (bipro X)))
  (p : S → Equiv.Perm I) {D : Type*} [Fintype D]

private theorem nearby (label : D → I → Bool)
    (q : S → ℝ) (hq : ∀ s t, (∀ k i, label k (p s i) = label k (p t i)) → q s = q t)
    (h : F.L2) :
    ∃ Y : Score (Sb (bipro X)), Y.L2 ∧ F.nd2 Y ≤ 16 * Fintype.card D * bitCost F p ∧
      Y.width q = 0 := by
  classical
  obtain ⟨A,ha,hd,hst⟩ := invariant (fun u => spin X (phaseCode p label u))
    (by intros; rw [phaseCode_add,spin_add])
    (diag_l2 F h) (price_phaseCode F p label h)
  exact ⟨_, ha.head boolOrd true, (last_bound F h A ha).trans
    ((mul_le_mul_of_nonneg_left hd (by norm_num)).trans_eq (by ring)),
    width_zero_last p label q hq A ha hst⟩

end Hex

variable {I S : Type*} [Fintype I] [DecidableEq I] {n : ℕ} [Fintype S]
  {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {X : S → C} {F : Score (Sb (bipro X))}
  {K : ℝ} {M : Match I S} (he : M.Efficient F n K)

include he

theorem Match.Efficient.nearby (Q : Quant) (ω : Sample I n) (q : Fin n → ℝ) :
    ∃ Y : Score (Sb (bipro X)), Y.L2 ∧
      √n * F.nd2 Y ≤ 16 * Q.d * K ∧ Y.width (M.approx Q ω q) = 0 := by
  let label k i := Q.encode (row ω.2 i q) k
  have hq : ∀ s t : S, (∀ k i, label k (M.p s i) = label k (M.p t i)) →
      M.approx Q ω q s = M.approx Q ω q t := by
    intro s t h
    have e i : Q.get (row ω.2 (M.p s i) q) = Q.get (row ω.2 (M.p t i) q) :=
      congrArg Q.decode (funext fun k => h k i)
    simp [approx,e]
  obtain ⟨Y,hl,hd,hw⟩ := Hex.nearby F M.p label _ hq he.l2
  refine ⟨Y,hl,?_,hw⟩
  have hn := he.pos
  rw [mul_comm, ← le_div_iff₀ (by positivity), mul_div_assoc]
  rw [Fintype.card_fin] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left he.bit (by positivity))

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
