module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
public import OAI.NumberTheory.Langlands.SatTensor
public import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Bookkeeping around the focal filter

For both halves of `transfer:finite`.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Arith.Bundle

variable {R : Arith} {A B : R.Bundle} {X Y : A.Cut}

/-- Real degree of a rational cut. -/
def valD (A : R.Bundle) (X : A.Cut) : ℝ := (A.d X).toReal

lemma Rational.valD_eq (h : A.Rational X) : (↑(A.valD X) : EReal) = A.d X := by
  rw [valD, h.d_eq, EReal.toReal_coe]

lemma valD_top (A : R.Bundle) : A.valD ⊤ = A.deg := by rw [valD, d_top, EReal.toReal_coe]

lemma Rational.valD_tensor (h : A.Rational X) {Z : B.Cut} (k : B.Rational Z) :
    (A.tensor B).valD (X.tensor Z) = A.valD X * rk Z + B.valD Z * rk X := by
  rw [← EReal.coe_eq_coe_iff, (h.tensor k).valD_eq, EReal.coe_add,
    EReal.coe_mul, EReal.coe_mul, h.valD_eq, k.valD_eq]
  exact d_tensor h k

lemma Rational.valD_super (h : A.Rational X) (k : A.Rational Y) :
    A.valD X + A.valD Y ≤ A.valD (X ⊔ Y) + A.valD (X ⊓ Y) := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add,
    h.valD_eq, k.valD_eq, (h.sup k).valD_eq, (h.inf k).valD_eq]
  exact A.d_add_d_le ..

/-- Mask for the finite test estimate and prior removal. -/
structure IsMask (A : R.Bundle) (M : ℝ → A.Cut) : Prop where
  rational (n) : A.Rational (M n)
  tendsto : Tendsto (fun n => A.valD (M n)) atTop (𝓝 0)

lemma Neutral.top_mask (ha : A.Neutral) : A.IsMask (fun _ => ⊤) :=
  ⟨fun _ => A.rational_top, by simp only [valD_top, ha.deg]; exact tendsto_const_nhds⟩

end Arith.Bundle

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] {R : Arith} {k : KernelSource R G}
  {z : TimeGroup G} {w : ℝ}

/-- Focal unit: rank of the tape residue. -/
def focal (k : KernelSource R G) (F : Profile G) : ℝ := k.mult * F.mass

namespace RankLaws

variable [T2Space G] [SecondCountableTopology G]
variable (hk : k.RankLaws)
include hk

lemma eventually_focal (hw : 0 < w) (z : TimeGroup G) :
    ∀ᶠ F in k.focusing w z,
      0 < k.focal F ∧ (k.T w).Rational (k.ker w F) ∧
      (k.T w).rank - rk (k.ker w F) = k.focal F ∧
      (k.residue w F).rank = k.focal F := by
  have h := k.aims_focusing w z
  filter_upwards [h.mass_pos, h.mass.eventually (ge_mem_nhds hw),
    h.rational hk hw tendsto_const_nhds] with F hpos hm hf
  change F.mass ≤ w at hm
  refine ⟨mul_pos hk.mult_pos hpos,hf,?_,hk.rank_residue hm hf⟩
  rw [hk.source.rank hw.le, hk.rk_ker_of_le hm, focal]
  ring

omit [T2Space G] [SecondCountableTopology G] in
lemma focal_pos (w : ℝ) (z : TimeGroup G) :
    ∀ᶠ F in k.focusing w z, 0 < k.focal F :=
  (k.aims_focusing w z).mass_pos.mono (fun _ h => mul_pos hk.mult_pos h)

omit [T2Space G] [SecondCountableTopology G] hk in
lemma moment_focal (k : KernelSource R G) (w : ℝ) (z : TimeGroup G) :
    Tendsto (fun F => F.moment / k.focal F) (k.focusing w z) (𝓝 (scale z / k.mult)) := by
  apply ((k.aims_focusing w z).moment_div_mass.div_const k.mult).congr
  intro F
  simp [focal, div_eq_mul_inv, mul_assoc]

omit [T2Space G] [SecondCountableTopology G] in
lemma convert_moment (w : ℝ) (z : TimeGroup G) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ F in k.focusing w z, ∀ x : ℝ, 0 ≤ x → x ≤ C →
      |F.moment*x - k.focal F * (scale z / k.mult * x)| ≤ k.focal F * ε := by
  have h := ((moment_focal k w z).sub_const (scale z / k.mult)).abs.mul_const C
  rw [sub_self, abs_zero, zero_mul] at h
  filter_upwards [h.eventually (ge_mem_nhds hε), hk.focal_pos w z] with F h hp x hx hx'
  rw [← div_le_iff₀' hp, ← abs_of_pos hp, ← abs_div, abs_of_pos hp,
    sub_div, mul_div_cancel_left₀ _ hp.ne', mul_div_right_comm, ← sub_mul, abs_mul,
    abs_of_nonneg hx]
  exact (mul_le_mul_of_nonneg_left hx' (abs_nonneg _)).trans h

lemma focal_budget (hw : 0 < w) (z : TimeGroup G) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ F in k.focusing w z, ∀ x : ℝ, 0 ≤ x → x ≤ C →
      let A := k.T w
      let K := k.ker w F;
      -(k.focal F * ε) ≤ (A.valD K + F.moment * rk K) * x := by
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ > (0 : ℝ), (δ+δ)*C < ε := by
    have h : Tendsto (fun t => (t+t)*C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).add tendsto_id).mul_const C
    have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    exact (hp.and (h.eventually (gt_mem_nhds hε))).exists
  have h := k.aims_focusing w z
  filter_upwards [h.cheap hδ, h.moment.eventually (ge_mem_nhds hδ),
    hk.eventually_focal hw z] with F hf hm hfoc x hx hx' A K
  change F.moment ≤ δ at hm
  obtain ⟨hp,hr,he,_⟩ := hfoc
  rw [hk.source.rank hw.le] at he
  change k.mult * w - rk K = k.mult * F.mass at he
  have hd : -(k.mult * (w * F.moment + δ * F.mass)) ≤ A.valD K := by
    rw [← EReal.coe_le_coe_iff]
    unfold A K
    rw [hr.valD_eq, hk.d_ker hw.le, EReal.coe_neg, EReal.coe_mul]
    refine EReal.neg_le_neg_iff.mpr (mul_le_mul_of_nonneg_left
      ((EReal.coe_ennreal_le_coe_ennreal_iff.mpr hf).trans ?_)
      (EReal.coe_nonneg.mpr hk.mult_pos.le))
    change (↑(ENNReal.ofReal (w*F.moment + δ*F.mass)) : EReal) ≤ _
    rw [EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg (mul_nonneg hw.le F.moment_nonneg)
      (mul_nonneg hδ.le F.mass_nonneg))]
  have hk' : -(k.focal F * (δ+δ)) ≤ A.valD K + F.moment * rk K := by
    have h' := mul_le_mul_of_nonneg_right hm hp.le
    unfold focal at h' ⊢
    linarith only [hd, h', congrArg (F.moment * ·) he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk' hx)
  rw [neg_mul, neg_le_neg_iff, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hx' (by positivity)).trans hδ'.le) hp.le

end RankLaws
end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
