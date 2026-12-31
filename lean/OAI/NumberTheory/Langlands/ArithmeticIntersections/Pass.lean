module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Focal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Earn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Stairs

/-!
# Physical lower bound for finite tests

Arbitrary conditions satisfying the successive gain criterion.
We also allow a mask of asymptotically zero cost, to use later in
one-factor prior removal.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Arith.Bundle

variable {R : Arith} {A B : R.Bundle}

private lemma seed {X M : A.Cut} (hx : A.Rational X) (hm : A.Rational M) (h : X ≤ M)
    (hb : B.Neutral) {K : B.Cut} (hk : B.Rational K) (p : ℝ) :
    ∃ Y : (A.tensor B).Cut,
      Y ≤ X.boxPlus K ∧ Y ≤ (tRight B.gen).sub M ∧ (A.tensor B).Rational Y ∧
      (B.rank - rk K) * A.valD X + p * (B.rank * rk X) +
        rk K * A.valD M + (B.valD K + p * rk K) * (rk M - rk X) ≤
        (A.tensor B).valD Y + p * rk Y := by
  let W := X.tensor (⊤ : B.Cut)
  let Z := M.tensor K
  have hw := hx.tensor B.rational_top
  have hz := hm.tensor hk
  refine ⟨W ⊔ Z, sup_le ?_ ?_, sup_le ?_ ?_, hw.sup hz, ?_⟩
  · unfold W; rw [Sb.tensor_top]; exact le_sup_left
  · unfold Z; rw [Sb.tensor_eq_inf, Sb.boxPlus]; exact inf_le_right.trans le_sup_right
  · unfold W; rw [Sb.tensor_top]; exact AF.sub_mono _ h
  · unfold Z; rw [Sb.tensor_eq_inf]; exact inf_le_left
  · have e : W ⊓ Z = X.tensor K := by
      unfold W Z
      rw [Sb.tensor_top, Sb.tensor_eq_inf, ← inf_assoc, inf_eq_left.mpr (AF.sub_mono _ h),
        Sb.tensor_eq_inf]
    have he : rk (⊤ : B.Cut) = B.rank := Sb.rk_top _
    rw [eq_sub_of_add_eq (rk_sup_add_rk_inf W Z), e]
    have h' := hw.valD_super hz
    unfold W Z at *
    rw [e, hx.valD_tensor hk, hm.valD_tensor hk, hx.valD_tensor B.rational_top,
      B.valD_top, hb.deg, he] at h'
    rw [Sb.rk_tensor, Sb.rk_tensor, Sb.rk_tensor, he]
    linarith only [h']

end Arith.Bundle

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ} {k : KernelSource R G}

/-- `S` passes for a rank lower bound at `z` if splicing it onto the
focal plus `X` incurs only predicted charge `D` per focal unit. -/
def Pass (k : KernelSource R G) (w : ℝ) (z : TimeGroup G) (A : R.Bundle)
    (X : ℝ → A.Cut) (S : ℝ → (A.tensor (k.T w)).Cut) (D : ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ F in k.focusing w z,
    (A.tensor (k.T w)).Gain F.moment (fun n => (X n).boxPlus (k.ker w F))
      S (fun n => k.focal F * (D n + ε))

namespace Pass

variable {w : ℝ} {z : TimeGroup G} {A : R.Bundle}
  {X : ℝ → A.Cut} {S S' : ℝ → (A.tensor (k.T w)).Cut} {D D' : ℝ → ℝ}

lemma inf (h : k.Pass w z A X S D) (h' : k.Pass w z A X S' D') :
    k.Pass w z A X (fun n => S n ⊓ S' n) (fun n => D n + D' n) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with F hf hf'
  convert hf.inf hf' using 1
  ext; ring

lemma top (hk : k.RankLaws) : k.Pass w z A X (fun _ => ⊤) (fun _ => 0) := by
  intro ε hε
  filter_upwards [hk.focal_pos w z] with F hp
  exact Arith.Bundle.Gain.top.mono (fun _ => mul_nonneg hp.le (by positivity))

lemma mono (h : k.Pass w z A X S D) (hk : k.RankLaws) (hle : D ≤ D') :
    k.Pass w z A X S D' := by
  intro ε hε
  filter_upwards [h _ hε, hk.focal_pos w z] with F hf hp
  exact hf.mono (fun n => mul_le_mul_of_nonneg_left (add_le_add (hle n) le_rfl) hp.le)

variable [T2Space G] [SecondCountableTopology G] [Arith.NeutralTensor R]

/-- Lower bound in masked form. Apply gain to a seed containing
the focal kernel portion of the mask and the trial cut cylinder.
Its earnings are estimated by modularity, tensor degrees and the
focal height bound. -/
lemma masked (h : k.Pass w z A X S D) (hk : k.Good s m) (hw : 0 < w)
    (ha : A.Neutral) (hx : ∀ n, A.Rational (X n))
    {M : ℝ → A.Cut} (hm : A.IsMask M) (hx' : X ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      A.valD (X n) + scale z * w * rk (X n) - D n ≤
        scale z * (rk (S n ⊓ (tRight (k.T w).gen).sub (M n)) / k.mult) + ε := by
  let B := k.T w
  let C := A.tensor B
  let δ := ε/6
  have hδ : 0 < δ := by unfold δ; positivity
  have hb := hk.source.neutral hw.le
  have hc : C.Neutral := ha.tensor hb
  have := CanFocus.neBot hk.canFocus hw z
  obtain ⟨F, ⟨hp,hr,he,_⟩, hg, hbud, hxconv, hconv⟩ :=
    ((hk.eventually_focal hw z).and ((h _ hδ).and
      ((hk.focal_budget hw z A.rank hδ).and
        ((hk.convert_moment w z (B.rank*A.rank) hδ).and
          (hk.convert_moment w z C.rank hδ))))).exists
  let K := k.ker w F
  choose Y hy hy' hyr hseed using fun n =>
    Arith.Bundle.seed (hx n) (hm.rational n) (hx' n) hb hr F.moment
  have hpδ := mul_pos hp hδ
  have hearn : C.Earns F.moment Y (fun n => C.valD (Y n) + F.moment * rk (Y n)) :=
    .exact_of hyr
  have ht := hm.tendsto.const_mul (rk K)
  rw [mul_zero] at ht
  filter_upwards [(hg hy hearn).rank hc hpδ,
    ht.eventually (le_mem_nhds (neg_neg_of_pos hpδ))] with n hn hn'
  let Q := S n ⊓ (tRight (k.T w).gen).sub (M n)
  have hn₁ := hn.trans (mul_le_mul_of_nonneg_left (rk_mono
    (show Y n ⊓ S n ≤ Q from le_inf inf_le_right (inf_le_left.trans (hy' n)))) F.moment_nonneg)
  have hbud' := hbud _ (sub_nonneg.mpr (rk_mono (hx' n)))
    ((sub_le_self _ (A.cut_rank_nonneg _)).trans (A.cut_rank_le _))
  have hb' : 0 ≤ B.rank := R.rank_nonneg _
  have hxpay := (abs_le.mp (hxconv (B.rank * rk (X n))
    (mul_nonneg hb' (A.cut_rank_nonneg _))
    (mul_le_mul_of_nonneg_left (A.cut_rank_le _) hb'))).1
  rw [show scale z / k.mult * (B.rank * rk (X n)) =
      scale z * w * rk (X n) by
    unfold B; rw [hk.source.rank hw.le]; field_simp [hk.mult_pos.ne']] at hxpay
  have hqpay := (abs_le.mp (hconv _ (C.cut_rank_nonneg Q) (C.cut_rank_le Q))).2
  rw [show scale z / k.mult * rk Q = scale z * (rk Q/k.mult) by ring] at hqpay
  specialize hseed n
  rw [he] at hseed
  rw [show ε = 6*δ by unfold δ; ring]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hxpay,hqpay,hseed,hbud',hn',hn₁]

lemma fixed {X : A.Cut} {c b : ℝ}
    (h : k.Pass w z A (fun _ => X) S (fun _ => c)) (hk : k.Good s m) (hw : 0 < w)
    (ha : A.Neutral) (hx : A.Rational X) (hb : ∀ n, rk (S n) = b) :
    A.valD X + scale z * w * rk X - c ≤ scale z * (b / k.mult) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,hn⟩ := (h.masked hk hw ha (fun _ => hx) ha.top_mask (fun _ => le_top) hε).exists
  simpa only [AF.sub_top, inf_top_eq, hb] using hn

end Pass
end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
