module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Canonical
import OAI.NumberTheory.Langlands.AG.AmpleBaseChange
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.HeightProof

/-!
# Height from any generated power of theta
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG

variable {k : Type} [Field k]

open ED Trop

variable [Curve] [OriginData] [CurveLaw] [Algebra K0 k]
    {R : CommAlgCat.{0} k}

theorem q_height (h : ManyUnits k R) (x : Ek k R) (n : ℕ)
    (L : QC.Line (Ek k))
    (hL : L.cls = n • (theta.baseChange (algebraMap K0 k) : QC.Line (Ek k)).cls)
    {ι : Type} [Finite ι] {s : ι → L.sheaf.Sec} (hs : QC.Generates s)
    (e : L.Frame x) (a : Price k R) :
    (n : ℝ) * a.q (RPt.of x) = a (cost e hs) := by
  have eq : (2 : ℕ) • L.cls = n • (L2 k).cls := by
    erw [hL, two_smul, ← smul_add, L2_def, ← Pic.baseChange_cls, ← Pic.baseChange_cls,
      QC.Line.cls_mul, map_add]
    rfl
  have v := ((Charge.pay e hs).nsmul 2).unique Valid.proper
    ((charge_pic h.isFlatRing x).nsmul n) eq
  have p := congrArg (priceL a) v
  rw [map_nsmul, map_nsmul, map_smul, priceL_cl,
    nsmul_eq_mul, nsmul_eq_mul, Rat.smul_def] at p
  norm_num only [Nat.cast_ofNat, Rat.cast_ofNat] at p
  rw [q_pic _ h]
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
