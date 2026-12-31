module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
import OAI.NumberTheory.Langlands.Score.ScoreAffine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HNSection
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PatchHN
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarPatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.LovaszMajorant
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Old split bills

On a bounded-slope row, use a split flag as a test for a change of lattice.
On a split flag itself the baseline HN cost is exact by tightness of every
level (direct summands).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open LMS

variable {R : Arith}

private def Direct (A : R.Bundle) (x : A.Cut) : Prop :=
  ∃ y, x ⊓ y = ⊥ ∧ x ⊔ y = ⊤ ∧ ↑A.deg ≤ A.d x + A.d y

private theorem Direct.prod {A B : R.Bundle} {x y} (hx : Direct A x) (hy : Direct B y) :
    Direct (A.bip B) (x.prod y) := by
  obtain ⟨p, hp, hp', hp''⟩ := hx
  obtain ⟨q, hq, hq', hq''⟩ := hy
  refine ⟨p.prod q, ?_, ?_, ?_⟩
  · rw [← Sb.prod_inf, hp, hq]; simp
  · rw [← Sb.prod_sup, hp', hq']; simp
  · rw [Bundle.d_prod, Bundle.d_prod, add_add_add_comm (A.d x),
        show (A.bip B).deg = A.deg + B.deg from R.deg_bip .., EReal.coe_add]
    exact add_le_add hp'' hq''

private theorem Direct.iso {A B : Row R.B} {x} (h : Direct A.bdl x) (e : A.Iso B) :
    Direct B.bdl (e.bdlGen.sub x) := by
  obtain ⟨p, hp, hp', hp''⟩ := h
  refine ⟨e.bdlGen.sub p, ?_, ?_, ?_⟩
  · rw [← map_inf, hp, map_bot]
  · rw [← map_sup, hp', map_top]
  · have b := (A.bdl.integral_map B.bdl e.hom).d_le_d_push e.bdlGen.hom_monic
    rw [show B.bdl.deg = A.bdl.deg from (R.deg_iso e.bdlObj).symm]
    exact hp''.trans (add_le_add (b x) (b p))

section
variable [Coherent R]

private theorem Direct.tight {A : R.Bundle} {x} (hx : Direct A x) : A.degree.Tight x := by
  obtain ⟨p, hp, hp', hp''⟩ := hx
  let D := A.degree
  rw [D.tight_iff_eq_pair_hn]
  refine le_antisymm (D.le_pair_hn x)
    ((EReal.addLECancellable_coe (D.hn.pair (.ind p))).add_le_add_iff_right.mp ?_)
  rw [← Score.degree_apply D.hn_l1, ← Score.degree_apply D.hn_l1]
  refine (D.hn.degree.supermod x p).trans ?_
  rw [hp, hp', Degree.bot, add_zero, Score.degree_apply D.hn_l1, Score.pair_ind_top,
    D.mean_hn]
  have t : D.total = A.deg := by
    rw [Degree.total, Bundle.degree_apply, Bundle.d_top, EReal.toReal_coe]
  rw [t, Score.degree_apply D.hn_l1]
  exact hp''.trans (add_le_add le_rfl (D.le_pair_hn p))

end

section
variable [Compatible R] [BsClosed R]

private theorem direct {A} {y : R.generic.pull R.bs.inclR A}
    (h : (R.generic.pull R.bs.inclR).Split y) (t : ℝ) :
    Direct A.asB.bdl ((A.asB.toScore y).ge t) := by
  induction h generalizing t with
  | zero A =>
    change Direct _ ((A.asB.toScore 0).ge t)
    rw [Row.toScore_zero, Score2.toScore_zero]
    change Direct _ ((Score.constant 0).ge t)
    rw [Score.ge_constant]
    split
    · exact ⟨⊥, by simp [Bundle.d_top, Bundle.d_bot]⟩
    · exact ⟨⊤, by simp [Bundle.d_top, Bundle.d_bot]⟩
  | shift _ r ih =>
    rw [Row.toScore_shift, Score2.toScore_addConst, Score.ge_addConst]
    apply ih
  | act _ e ih =>
    rw [pull_act, Row.toScore_act, IsoA.ge_score]
    exact (ih t).iso _
  | sum _ _ s ih ik =>
    rw [pull_sum, FullSub.inclR_sumIso, act_refl]
    erw [Row.toScore_sum (R.bs.inclR.same s), Score2.toScore_prod, Score.ge_prod]
    exact (ih t).prod (ik t)


omit [Compatible R] [BsClosed R] in
private theorem estimate [LengthComplete R.G] (A : Row R.B)
    (D : Degree A.bdl.Cut) (k x : R.generic A)
    (hk : D.hn = (A.toScore k).toScore) :
    let lo := ↑(-pairing x k)
    let hi := ↑(A.dim⁻¹) * D.cost (A.toScore x)
    lo ≤ hi ∧ ((∀ t, D.Tight ((A.toScore x).ge t)) → hi = lo) := by
  dsimp only
  have hn : D.hn.Pairable (A.toScore x) :=
    Score.L2.pairable (hk.symm ▸ Score2.l2 _) (Score2.l2 _)
  have hlo : (-pairing x k) = A.dim⁻¹ * -D.hn.pair (A.toScore x) := by
    rw [hk, ← Score2.pairing_eq, Row.pairing_toScore, mul_neg,
      inv_mul_cancel_left₀ A.dim_pos.ne']
    exact congrArg Neg.neg (by simp [pairing, add_comm, dist_comm])
  rw [hlo, EReal.coe_mul, Degree.cost, EReal.coe_neg]
  refine ⟨mul_le_mul_of_nonneg_left (EReal.neg_le_neg_iff.mpr
      (D.lovasz_le_pair_of_pairable hn))
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr A.dim_pos.le)), fun ht => ?_⟩
  rw [D.lovasz_eq_pair hn ht]

public theorem split_cost {A} {x : R.generic.pull R.bs.inclR A}
    (h : (R.generic.pull R.bs.inclR).Split x) :
    R.rowCost x = ↑(-pairing x (R.hnFlag A)) :=
  (estimate A.asB A.asB.bdl.degree (R.hnFlag A) x (R.toScore_hnFlag A).symm).2
    fun t => (direct h t).tight

end

public theorem split_bill [CompletionTheory.{0}] [JTheory.{0}]
    [Compatible R] [BsClosed R] {I : Type*} [Fintype I]
    (v : I → R.Place) (hc : Pairwise fun i j => (v i).Coprime (v j))
    (τ : ∀ i, Specialization (v i)) [∀ i, (τ i).Good]
    {A} (x y : R.generic.pull R.bs.inclR A)
    (h : (R.generic.pull R.bs.inclR).Split y) :
    ↑((∑ i, (v i).weight * (τ i).solar.J x ((τ i).solar y)) -
      pairing x (coneAdd (R.hnFlag A) (dilate (∑ i, (v i).weight) y))) ≤ R.rowCost x := by
  obtain ⟨z, hz, he⟩ := patch_hn v hc τ h
  have h₁ := (estimate A.asB _ _ x he).1
  rw [Bundle.cost_patch_solar τ A.asB z (hc.set_pairwise _)] at h₁
  simp_rw [hz] at h₁
  rw [sub_eq_add_neg, EReal.coe_add]
  rw [add_comm]
  refine (add_le_add_left h₁ _).trans ?_
  exact EReal.sub_add_cancel.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
