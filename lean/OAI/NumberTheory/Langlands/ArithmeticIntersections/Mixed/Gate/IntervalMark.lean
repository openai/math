module

public import OAI.NumberTheory.Langlands.Jensen.MarkMotion
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Height interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Jensen BLine

namespace Gate

theorem interval_mark {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [IsAlgClosed K]
    {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
    [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
    {U : Set (BLine K)} (ho : IsOpen U) {g} {x : K → ℝ → S A}
    {H a : ℝ} (hp : 0 < H)
    (speed : ∀ z, pt z ∈ U → ∀ t ∈ Set.Icc (0:ℝ) H, ∀ u ∈ Set.Icc (0:ℝ) H,
      dist (x z t) (x z u) = |t-u| * a)
    (ini : MarkOn S U g (fun z => x z 0))
    (fin : MarkOn S U g (fun z => x z H))
    {f} (harm : HarmOn U f) (hf : ∀ z, pt z ∈ U → f z ∈ Set.Icc (0:ℝ) H) :
    MarkOn S U g (fun z => x z (f z)) := by
  have l := Set.left_mem_Icc.mpr hp.le
  have r := Set.right_mem_Icc.mpr hp.le
  have d z (hz : pt z ∈ U) : dist (x z 0) (x z H) = H * a := by
    rw [speed z hz 0 l H r, zero_sub, abs_neg, abs_of_pos hp]
  have fh z (hz : pt z ∈ U) : H⁻¹ * f z ∈ Set.Icc (0:ℝ) 1 := by
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg (hf z hz).1 hp.le, (div_le_one hp).mpr (hf z hz).2⟩

  have hd : HarmOn U (fun z => dist (x z 0) (x z H) ^ 2) := by
    refine (harmOn_const ((H*a)^2)).congr fun p hp => ?_
    filter_upwards [(tendsto_pt_cn p).eventually (ho.eventually_mem hp)] with z hz
    rw [d z hz]
  refine (ini.interp fin (harm.const_mul _) fh hd).congr ho fun z hz => ?_
  have scale : H⁻¹ * f z * (H*a) = f z * a := by field_simp
  symm
  apply eq_interp (fh z hz).1 (fh z hz).2
  · rw [speed z hz _ (hf z hz) _ l, sub_zero, abs_of_nonneg (hf z hz).1, d z hz, scale]
  · rw [speed z hz _ (hf z hz) _ r, abs_sub_comm, abs_of_nonneg
      (sub_nonneg.mpr (hf z hz).2), d z hz, sub_mul, sub_mul, one_mul, scale]

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
