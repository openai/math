module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Restrict
import OAI.NumberTheory.Langlands.Profit
import OAI.NumberTheory.Langlands.CutTilt.CutTiltNear
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.Probability.Langlands.Call
import OAI.Probability.Langlands.CallConvolution

/-!
# Extending the upper bound

The tilted product profit bound `Pricing.Upper` persists on
the rank closure of the reference classes. Indeed the excess
over the convolution changes by at most

  twice (movement on A times mass B plus movement on B times mass A).

It also passes to restriction if the marginal profits don't change.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing

open Probability.Langlands

open scoped Ac
open _root_.MeasureTheory

variable {C : Ac} [Tensor C] {S : Symbols C} {V W : WireSys C}
  [V.Complete] [W.Complete] {A B : C}
variable (P : Pricing S W)

private theorem law_restrict (f : V.Emb W) (x : S.sym A) (J : CutTilt (V.pred A))
    (h : ((P.restrict f).tilt x J).profit = (P.tilt x (J.refMap f.app)).profit) :
    ((P.restrict f).tilt x J).hn.law = (P.tilt x (J.refMap f.app)).hn.law := by
  refine measure_ext_of_callPayoff (Degree.hn_l1 _) (Degree.hn_l1 _) fun t => ?_
  rw [← Degree.profit_eq_callPayoff, ← Degree.profit_eq_callPayoff, h]

theorem restrict_upper (f : V.Emb W) (x : S.sym A) (y : S.sym B)
    (J : CutTilt (V.pred A)) (K : CutTilt (V.pred B))
    (hx : ((P.restrict f).tilt x J).profit = (P.tilt x (J.refMap f.app)).profit)
    (hy : ((P.restrict f).tilt y K).profit = (P.tilt y (K.refMap f.app)).profit)
    (hu : P.Upper x y (J.refMap f.app) (K.refMap f.app)) :
    (P.restrict f).Upper x y J K := by
  intro t
  rw [P.law_restrict f x J hx, P.law_restrict f y K hy]
  apply (P.restrict_profit_le f _ _ t).trans
  have h₁ : f.app ∘ (V.ten.cyl B : V.pred A → _) = W.ten.cyl B ∘ f.app :=
    funext (f.app_cyl B)
  have h₂ : f.app ∘ (V.ten.lcyl A : V.pred B → _) = W.ten.lcyl A ∘ f.app :=
    funext (f.app_lcyl A)
  rw [CutTilt.refMap_append, ← J.refMap_comp, ← K.refMap_comp, h₁, h₂,
    J.refMap_comp, K.refMap_comp]
  exact hu t

noncomputable section

variable (x : S.sym A) (y : S.sym B)

private def joint (J : CutTilt (W.pred A)) (K : CutTilt (W.pred B)) :=
  P.tilt (S.tensor x y) (J.refMap (W.ten.cyl B) ++ K.refMap (W.ten.lcyl A))

private def convCall (J : CutTilt (W.pred A)) (K : CutTilt (W.pred B)) :=
  callPayoff ((P.tilt x J).hn.law ∗ (P.tilt y K).hn.law)

private theorem joint_sub {J J' : CutTilt (W.pred A)} {K K' : CutTilt (W.pred B)}
    {ε δ : ℝ} (hj : J.Near J' ε) (hk : K.Near K' δ) (t : ℝ) :
    (P.joint x y J K).profit t - (P.joint x y J' K').profit t ≤
      ε * W.mass B + δ * W.mass A := by
  have hj' := hj.map (W.ten.cyl B) (W.mass_nonneg B) (fun p q => (W.dist_cyl B p q).le)
  have hk' := hk.map (W.ten.lcyl A) (W.mass_nonneg A)
    (fun p q => ((W.dist_lcyl A p q).trans (mul_comm ..)).le)
  exact (hj'.append hk').profit_sub_le _ t

private theorem convCall_sub {J J' : CutTilt (W.pred A)} {K K' : CutTilt (W.pred B)}
    {ε δ : ℝ} (hj : J.Near J' ε) (hk : K.Near K' δ) (t : ℝ) :
    P.convCall x y J K t - P.convCall x y J' K' t ≤
      ε * W.mass B + δ * W.mass A := by
  refine le_trans (callPayoff_conv_sub_le (Degree.hn_l1 _) (Degree.hn_l1 _)
    (Degree.hn_l1 _) (Degree.hn_l1 _) (a := ε) (b := δ) (fun r => ?_) (fun r => ?_) t) ?_
  · rw [← Degree.profit_eq_callPayoff, ← Degree.profit_eq_callPayoff]
    exact hj.profit_sub_le _ r
  · rw [← Degree.profit_eq_callPayoff, ← Degree.profit_eq_callPayoff]
    exact hk.profit_sub_le _ r
  · rw [Score.law_real_univ, Score.law_real_univ, W.rk_top, W.rk_top, mul_comm ε, mul_comm δ]

theorem upper_closure {ι κ : Type*} (f : ι → W.pred A) (g : κ → W.pred B)
    (h : ∀ U : CutTilt ι, ∀ V : CutTilt κ, P.Upper x y (U.refMap f) (V.refMap g))
    (J : CutTilt (W.pred A)) (K : CutTilt (W.pred B))
    (hj : J.Uses (· ∈ closure (Set.range f))) (hk : K.Uses (· ∈ closure (Set.range g))) :
    P.Upper x y J K := by
  intro t
  have hc : Continuous (fun ε => P.convCall x y J K t + ε * (2 * (W.mass B + W.mass A))) :=
    continuous_const.add (continuous_id.mul continuous_const)
  change (P.joint x y J K).profit t ≤ P.convCall x y J K t
  rw [← add_zero (P.convCall x y J K t), ← zero_mul (2 * (W.mass B + W.mass A))]
  apply ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨U, hu⟩ := J.exists_near_map f hj he
  obtain ⟨V, hv⟩ := K.exists_near_map g hk he
  have h₁ := P.joint_sub x y hu hv t
  have h₂ := P.convCall_sub x y hu.symm hv.symm t
  have h₃ : (P.joint x y (U.refMap f) (V.refMap g)).profit t ≤
      P.convCall x y (U.refMap f) (V.refMap g) t := h U V t
  linarith only [h₁, h₂, h₃]

theorem Full.upper_all {P : Pricing S W} (h : P.Full) (x : S.sym A) (y : S.sym B)
    (J : CutTilt (W.pred A)) (K : CutTilt (W.pred B)) :
    P.Upper x y J K := by
  have hd (A : C) : DenseRange (Subtype.val : {p : W.pred A // P.Rational p} → _) := by
    apply Dense.mono _ (h.denseRat A)
    exact fun p hp => ⟨⟨p,hp⟩, rfl⟩
  refine P.upper_closure x y _ _ ?_ J K (fun p _ => hd A p.2) (fun p _ => hd B p.2)
  exact fun _ _ => h.upper _ _ _ _
    ((CutTilt.uses_refMap ..).mpr fun p _ => p.2.2)
    ((CutTilt.uses_refMap ..).mpr fun p _ => p.2.2)

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing
