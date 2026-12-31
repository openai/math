module

public import OAI.NumberTheory.Langlands.Charts.Volume.Sharp
import OAI.NumberTheory.Langlands.Charts.Volume.FromScore
import OAI.NumberTheory.Langlands.Charts.Bridge
import OAI.NumberTheory.Langlands.LMS.CompletionExists

/-!
# Sharp cube property

Taking catalytic prices controls squared-distance growth along powers by
the output distance (to arbitrary accuracy after division by the number of copies).
The difference in squared distances controls gaps uniformly in strike.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Charts.Volume

open Filter Topology Set _root_.MeasureTheory

attribute [local instance] quad LMS.completionTheory

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A : Row C} (o : V.Output) (hT : V.Tails) (x y : H A)

private def D (t : ℝ) : ℝ :=
  dg V.first (V.chart x) (sh (V.chart y) t) - dg o.score (V.chart x) (sh (V.chart y) t)

private theorem D_nonneg (t : ℝ) : 0 ≤ D o x y t := by
  rw [D, sh_chart, dg_first_chart]
  exact sub_nonneg.mpr (o.safe.dg_chart ..)

private theorem D_slope {t u : ℝ} (htu : t ≤ u) :
    D o x y t ≤ D o x y u + (u - t) := by
  have h : _ := V.safe_first.mono <|
    sup_le_sup (le_refl (V.chart x)) (sh_mono (le_refl (V.chart y)) htu)
  have g : _ := o.safe.anti_dg (V.chart x) (V.chart y) htu
  unfold D
  simp only [dg, V.safe_first.on_sh] at g ⊢
  linarith

private theorem D_neg (t : ℝ) : D o x y t = D o y x (-t) := by
  conv_rhs =>
    rw [D, ← V.safe_first.dg_sh _ _ t, ← o.safe.dg_sh _ _ t, sh_sh,
      neg_add_cancel, sh_zero]
  simp only [D, dg, V.safe_first.on_sh, V.safe_first.on_chart,
    o.safe.on_sh, o.safe.on_chart, sup_comm]
  ring

include hT

private theorem D_sq_area {t : ℝ} (ht : 0 ≤ t) :
    D o x y t ^ 2 ≤ 4 *
      (area V.first (V.chart x) (V.chart y) - area o.score (V.chart x) (V.chart y)) := by
  let d := D o x y t / 2
  have hd : 0 ≤ d := div_nonneg (D_nonneg o x y t) (by norm_num)
  let J := Ioc t (t+d)
  have sub : J ⊆ Ici 0 := fun _ z => ht.trans z.1.le
  have hi : IntegrableOn (D o x y) (Ici 0) :=
    (V.safe_first.integrable_dg hT ..).sub (o.safe.integrable_dg hT ..)

  rw [area, area, ← integral_sub (V.safe_first.integrable_dg hT ..)
    (o.safe.integrable_dg hT ..)]
  calc
    _ = 4 * ∫ _u in J, d := by
      simp [J, hd]; dsimp [d]; ring
    _ ≤ 4 * ∫ u in J, D o x y u := by
      refine mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
          (hi.mono_set sub) measurableSet_Ioc (fun u hu => ?_)) (by norm_num)
      linarith only [hu.2, D_slope o x y hu.1.le, show d = D o x y t / 2 from rfl]
    _ ≤ 4 * ∫ u in Ici 0, D o x y u :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
        (Eventually.of_forall (D_nonneg o x y)) (Eventually.of_forall (@sub))) (by norm_num)

private theorem D_sq (t : ℝ) :
    D o x y t ^ 2 ≤ 2 * (cd V.first x y ^ 2 - cd o.score x y ^ 2) := by
  have h (x y : H A) : 0 ≤ area V.first (V.chart x) (V.chart y) -
      area o.score (V.chart x) (V.chart y) := by
    linarith only [D_sq_area o hT x y (le_refl 0), sq_nonneg (D o x y 0)]
  rw [cd, cd, V.safe_first.du_sq, o.safe.du_sq]
  rcases le_total 0 t with k|k
  · linarith only [h y x, D_sq_area o hT x y k]
  · rw [D_neg]
    linarith only [h x y, D_sq_area o hT y x (neg_nonneg.mpr k)]

private theorem D_small (e : A.Iso A) (w : V.W.Iso x e y) (w' : V.W.Iso y e x)
    (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, D o (H.sq x n) (H.sq y n) t ≤ ε * Real.sqrt (2 ^ n) := by
  let d (s : V.Score) (n : ℕ) := cd s (H.sq x n) (H.sq y n) / Real.sqrt (2 ^ n)
  have nonneg (s n) : 0 ≤ d s n := div_nonneg (du_nonneg ..) (by positivity)
  have lim (s : V.Score) (hs : Good s) : Tendsto (d s) atTop (𝓝 (⨅ n, d s n)) :=
    tendsto_atTop_ciInf (Polar.sq_antitone hs x y e w w')
      ⟨0, by rintro _ ⟨n,rfl⟩; exact nonneg s n⟩
  have lv := lim _ (good_first hT)
  have lo := lim o.score ⟨o.safe,hT⟩
  have le (m) : (⨅ n, d V.first n) ≤ d o.score m := by
    obtain ⟨u, hu, ht⟩ := exists_seq_du hT o.approx
      (V.chart (H.sq x m)) (V.chart (H.sq y m))
    apply ge_of_tendsto (ht.div_const _)
    filter_upwards with k
    change _ ≤ d (u k) m
    obtain ⟨c,-,hc⟩ := du_first_le hT (hu k)
    have ht : Tendsto (fun n : ℕ => Real.sqrt (2 ^ n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

    rw [← add_zero (d (u k) m)]
    apply le_of_tendsto_of_tendsto lv ((ht.const_div_atTop c).const_add _)
    filter_upwards [eventually_ge_atTop m] with n hn
    have h : d (u k) n ≤ d (u k) m :=
      Polar.sq_antitone ⟨catalysts_safe (hu k),hT⟩ _ _ e w w' hn
    refine le_trans ?_ (add_le_add_left h _)
    unfold d
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hc ..) (by positivity)
  have le' := le_ciInf le
  have h : (⨅ n, d V.first n) ^ 2 - (⨅ n, d o.score n) ^ 2 < ε ^ 2 / 2 :=
    lt_of_le_of_lt (sub_nonpos.mpr
      (pow_le_pow_left₀ (le_ciInf (nonneg _)) le' 2)) (by positivity)
  filter_upwards [((lv.pow 2).sub (lo.pow 2)).eventually (gt_mem_nhds h)] with n hn t
  apply le_of_sq_le_sq _ (by positivity)
  apply (D_sq o hT _ _ _).trans
  dsimp [d] at hn
  rw [div_pow, div_pow, ← sub_div, div_lt_iff₀ (by positivity)] at hn
  linarith only [hn]

end OAI.NumberTheory.Langlands.Charts.Volume

namespace OAI.NumberTheory.Langlands.Charts.Volume
open Filter

attribute [local instance] quad LMS.completionTheory

public theorem sharpAPI : SharpAPI where
  sharp V h := by
    have hT : V.Tails := Polar.tails h
    obtain ⟨o⟩ := exists_output hT
    refine ⟨Polar.realization h o, ?_⟩
    intro A x y e w w' ε hp
    filter_upwards [D_small o hT x y e w w' ε hp] with n hn t
    rw [← sub_le_iff_le_add']
    change V.gap _ _ - Langlands.gap (o.ev _) (BT.shift (o.ev _) t) ≤ _
    rw [← o.ev_sh, o.gap_ev, ← dg_first_chart, ← sh_chart]
    exact hn t

end OAI.NumberTheory.Langlands.Charts.Volume
