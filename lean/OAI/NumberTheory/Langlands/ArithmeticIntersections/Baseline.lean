module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Clearing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TestLower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Unperturbed baseline accounting

Use charged slope convolution and focus concentration to control
the baseline profit for the quotient accounting, uniformly even with
a moving (possibly large) charge.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Arith.Bundle

variable {R : Arith}

section
variable (A B : R.Bundle) (J : CutTilt A.Cut)

lemma charge_cyl (X : A.Cut) :
    (J.refMap (tRight B.gen).sub).charge ((tRight B.gen).sub X) =
      J.charge X * B.rank := by
  induction J with
  | nil => simp
  | cons p J ih =>
    simp only [CutTilt.refMap_cons,CutTilt.charge_cons,ih]
    rw [← Sb.boxPlus_bot, ← Sb.boxPlus_bot, Sb.gap_boxPlus_left,Sb.rk_bot,sub_zero, add_mul,
      mul_assoc]
    rfl

lemma rational_cyl {X : A.Cut} (hx : A.Rational X) :
    (A.tensor B).Rational ((tRight B.gen).sub X) := by
  rw [← Sb.tensor_top]
  exact hx.tensor B.rational_top

lemma testBid_cyl {X : A.Cut} (hx : A.Rational X) (t c : ℝ) :
    (A.tensor B).testBid (J.refMap (tRight B.gen).sub) t ((tRight B.gen).sub X) =
      B.rank * A.testBid J (t+c) X + rk X * (B.deg - c * B.rank) := by
  rw [testBid, charge_cyl, ← Sb.tensor_top, hx.valD_tensor B.rational_top, valD_top, Sb.rk_tensor,
    Sb.rk_top,testBid]
  ring!

variable [Coherent R]

def cylDegree : Degree (A.tensor B).Cut :=
  (A.tensor B).degree + (J.refMap (tRight B.gen).sub).charges

lemma cyl_reward {X : A.Cut} (hx : A.Rational X) (t c : ℝ) :
    (↑(B.rank * A.testBid J (t+c) X - B.dAbs c * A.rank) : EReal) ≤
      (A.cylDegree B J).reward t ((tRight B.gen).sub X) := by
  rw [cylDegree, ← coe_testBid _ _ _ (A.rational_cyl B hx), EReal.coe_le_coe_iff,
    A.testBid_cyl B J hx t c]
  have hr : rk X ≤ A.rank := (rk_mono le_top).trans_eq (Sb.rk_top _)
  linarith only [mul_le_mul_of_nonneg_left hr (B.dAbs_nonneg c),
    mul_le_mul_of_nonneg_left (abs_le.mp (B.abs_le_dAbs c)).1 (rk_nonneg X)]

end

lemma cyl_profit [Ambient R] [ChargeTensorAPI] [DeviationAPI]
    (A B : R.Bundle) (J : CutTilt A.Cut) (t c : ℝ) :
    (A.cylDegree B J).profit (-t) ≤
      B.rank * (A.degree + J.charges).capacity ⊤ (t+c) + B.dAbs c * A.rank := by
  have h := ((A.tensorLaw_left B).charges J).concentration ⊤ t c
  rw [show (tRight B.gen).sub (⊤ : A.Cut) = ⊤ by simp, Sb.rk_top, Sb.rk_top] at h
  rw [← Degree.capacity_top,dAbs_integral]
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

variable [Coherent R] (A : R.Bundle) (J : CutTilt A.Cut) (X : A.Cut)

omit [Coherent R] in
lemma testBid_add_mask (b : NNReal) (v : ℝ) {Y : A.Cut} (hy : Y ≤ X) :
    A.testBid ((b,X)::J) v Y = A.testBid J v Y := by simp [testBid,gap_eq_zero.mpr hy]

lemma degree_add_charge (b : NNReal) :
    A.degree + CutTilt.charges ((b,X)::J) = (A.degree + J.charges).penalize X b := by
  rw [CutTilt.charges_cons,Degree.penalize, add_comm _ J.charges, add_assoc]

lemma mask_penalty (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : NNReal in atTop,
      (A.degree + CutTilt.charges ((b,X)::J)).capacity ⊤ v ≤
        (A.degree + J.charges).capacity X v + ε := by
  simp only [degree_add_charge]
  exact (Degree.tendsto_capacity_penalize_top ..).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ hε))

end Arith.Bundle

open scoped Ac

lemma Sample.Sound.market_cyl {R : Arith} {P : PrimePlaces R}
    {G : Type} [MeasurableSpace G] {s : Sample P G}
    (hs : s.Sound) (A T : R.Bundle) {K : T.Cut} (hk : T.Rational K) :
    ∃ M : s.Market (A.tensor T) (A.tensor hk.quotBundle),
      M.p.ker = (tLeft A.gen).sub K ∧
      ∀ X : A.Cut, M.p.pull ((tRight hk.quotBundle.gen).sub X) = X.boxPlus K := by
  have he := hk.ses.left A
  have hker : (A.gen ◁ₐ K.proj).ker = (tLeft A.gen).sub K := by
    rw [← he.short.exact.range]
    rfl
  have hr : (A.tensor T).Rational (A.gen ◁ₐ K.proj).ker := by
    rw [hker, ← Sb.top_tensor]
    exact A.rational_top.tensor hk
  refine ⟨⟨_,hs,he.short.epic,hr,fun X => ?_⟩, hker, fun X => ?_⟩
  · rw [he.d_pull, ← he.short.exact.range, he.d_range]
  · have hp : (A.gen ◁ₐ K.proj).push ((tRight T.gen).sub X) =
        (tRight hk.quotBundle.gen).sub X := by
      rw [← Sb.tensor_top, Sb.push_tensor,Mor.push_top,K.proj_epic.range, Sb.tensor_top]
      simp
      rfl
    rw [← hp]
    change (A.gen ◁ₐ K.proj).pull _ = _
    rw [Mor.pull_push,hker]
    rfl

namespace Sample.Market

variable {R : Arith} [Arith.Ambient R] {P : PrimePlaces R}
  {G : Type} [MeasurableSpace G] [TopologicalSpace G] [Group G] {s : Sample P G}
  {A B T : R.Bundle}
  [Arith.ChargeTensorAPI] [Arith.DeviationAPI] [Arith.EvalRank] [Arith.Excess R]

/-- Settlement with cylinder accounting. Book with arbitrary added mask
charge; choose a high enough one here so calculation can be made using
capacity on masked cuts. -/
lemma settle (hs : s.Action) (M : s.Market (A.tensor T) (A.tensor B))
    {L m t v h ε : ℝ} (hrk : B.rank = L) (hL : 0 < L)
    (hm : 0 < m) (hh : 0 ≤ h) (hε : 0 < ε)
    (ht : (A.tensor T).degree.capacity M.p.ker t = 0)
    (hk : s.Core (A.tensor T) M.p.ker)
    (he : ∀ Y : (A.tensor T).Cut, L / m * rk Y ≤ t * rk Y + L * ε)
    (hd : B.dAbs (v-t) * A.rank ≤ L * ε)
    {J : CutTilt A.Cut} {X : A.Cut} {sq e : ℝ}
    {p : (A.tensor T).Cut → Prop}
    (hbook : ∀ b, ∃ Y, p Y ∧ M.Cleared (A.cylDegree B ((b,X)::J)) (L*ε) sq (L/m)
      h Y (L*(e+ε))) :
    let D := A.degree + J.charges
    ∃ Y, p Y ∧
      rk Y / m ≤ D.capacity X v + e + A.rank * √sq + 5*ε ∧
      (0 < h → ∃ W, s.Core (A.tensor T) W ∧ M.p.ker ≤ W ∧
        ∀ Z ≤ X, A.Rational Z →
          h * dist W (M.p.pull ((tRight B.gen).sub Z)) ≤
            L * (D.capacity X (v+h) + D.capacity X (v-h) - A.testBid J v Z - rk Y / m +
              e + 2 * A.rank * √sq + 9*ε)) := by
  intro D
  have hp (t' v' : ℝ) (heq : t' + (v-t) = v') :
      ∀ᶠ b : NNReal in atTop,
        (A.cylDegree B ((b,X)::J)).profit (-t') ≤ L * (D.capacity X v' + ε) + L * ε := by
    filter_upwards [A.mask_penalty J X v' hε] with b hb
    refine (A.cyl_profit B _ t' (v-t)).trans ?_
    rw [hrk,heq]
    exact add_le_add (mul_le_mul_of_nonneg_left hb hL.le) hd
  obtain ⟨b,hp₀,hp₁,hp₂⟩ := ((hp t v (by ring)).and
    ((hp (t+h) (v+h) (by ring)).and (hp (t-h) (v-h) (by ring)))).exists
  obtain ⟨Y,hy,hclr⟩ := hbook b
  have hb := hclr.bounds hs (div_nonneg hL.le hm.le) hh ht hk he
  dsimp only at hb
  have hrk' : (A.tensor B).rank = A.rank * L := by
    rw [← hrk]
    exact R.rank_tensor ..
  rw [hrk', div_mul_eq_mul_div, mul_div_assoc] at hb
  obtain ⟨hu,hb⟩ := hb
  refine ⟨Y,hy,(mul_le_mul_iff_right₀ hL).mp ?_, fun hh => ?_⟩
  · linarith only [hu,hp₀]
  obtain ⟨W,hw,hw',hs⟩ := hb hh
  refine ⟨W,hw,hw',fun Z hz hr => ?_⟩
  have hh' := hs _ _ (A.cyl_reward B _ hr t (v-t))
  rw [show t + (v-t) = v by ring, A.testBid_add_mask J X b v hz,hrk] at hh'
  rw [show -(t+h) = -t-h by ring] at hp₁
  rw [show -(t-h) = -t+h by ring] at hp₂
  linarith only [hh',hp₁,hp₂,hd]

end Sample.Market
end OAI.NumberTheory.Langlands.ArithmeticIntersections
