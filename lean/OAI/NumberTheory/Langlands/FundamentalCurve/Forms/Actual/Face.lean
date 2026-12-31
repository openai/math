module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.ThetaBC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Cost
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.GeometricLift
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Charge

/-!
# Stable price dictionary: charge and quadratic form
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG ED Trop

variable [Curve] [OriginData] {k : Type} [Field k] [Algebra K0 k]
  [Pieces k] [Valid k] [Good k] [Points.HeightAPI k] [ProperTest k]
variable {A : CommAlgCat.{0} k} (hm : ManyUnits k A)

/-- The origin line after base change to k. -/
@[expose] public def originLine : QC.Line (Ek k) := theta.baseChange (algebraMap K0 k)

include hm in
public theorem price_power_theta (a : Price k A) (x : Ek k A)
    {L : QC.Line (Ek k)} (n : ℕ)
    (hL : L.cls = n • originLine.cls)
    {ι : Type} [Finite ι] {s : ι → L.sheaf.Sec} (hs : QC.Generates s) (e : L.Frame x) :
    a (cost e hs) = n * a.q (RPt.of x) := by
  have hn : 2 • L.cls = n • (L2 k).cls := by
    have : L2 k = originLine.mul originLine := by
      rw [L2_def, QC.Line.baseChange_mul]; rfl
    rw [hL, this, QC.Line.cls_mul, smul_comm, two_smul]
  obtain ⟨b⟩ := Valid.basis (k := k)
  have hb := generates_basis b Valid.generated
  obtain ⟨f⟩ := nonempty_frame (L := L2 k) (x := x) hm.isFlatRing
  have h := ((Charge.pay e hs).nsmul 2).unique Valid.proper ((Charge.pay f hb).nsmul n) hn
  have h' := congrArg (priceL a) h
  rw [map_nsmul, priceL_cl, map_nsmul, priceL_cl, two_smul, nsmul_eq_mul] at h'
  have hl : Phi.Lift (R := A) (RPt.of x) ((2:ℚ)⁻¹ • cost f hb) := by
    rw [lift_iff hb]
    refine ⟨1, by decide, x, one_smul _ _ |>.symm, f, ?_⟩
    norm_num [smul_smul]
  rw [a.q_lift hm hl, map_smul, Rat.smul_def]
  push_cast
  linear_combination h' / 2

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
