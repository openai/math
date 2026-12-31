module

public import OAI.Geometry.Langlands.SmthLaw.SmthMetric
import OAI.NumberTheory.Langlands.WidthNoise
import OAI.NumberTheory.Langlands.AptMetric
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# BT curvature via smoothing

A companion argument (P1 calculus, proof at lines 738–754) to the uncrossing
proof in `OAI.NumberTheory.Langlands.BT.CAT`. That module still supplies the instance used
downstream.

First, prerequisites on smoothed flags: see also `SmthLaw.SmthMetric`, where we
already have the long-window estimates, assuming a smoothing law. We prove
that law here, as well as some results for `SmoothingClosure`.
-/

noncomputable section
namespace OAI.Geometry.Langlands.SmoothCAT

open NumberTheory.Langlands
open BT _root_.MeasureTheory Set _root_.Filter
open scoped Topology

private theorem ofCuts {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (g : ℝ → L) (μ : Measure ℝ) [IsFiniteMeasure μ] (hm : Antitone g)
    (hmass : μ.real univ = rk (⊤ : L))
    (he : ∀ t, μ.real (Ici t) = rk (g t)) :
    ∃ S : Score L, ∀ t, S.ge t = g t := by
  have sub {ι : Type} [Nonempty ι] [LinearOrder ι]
      [IsCountablyGenerated (atTop : Filter ι)]
      (f : ι → ℝ) (hf : Monotone f) {u : L} (hu : ∀ i, u ≤ g (f i)) :
      rk u ≤ μ.real (⋂ i, Ici (f i)) := by
    have t := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (s := fun i => Ici (f i))
        (fun _ => measurableSet_Ici.nullMeasurableSet)
        (fun _ _ h => Ici_subset_Ici.mpr (hf h))
        ⟨Classical.ofNonempty, measure_ne_top μ _⟩)
    exact ge_of_tendsto' t fun i => (rk_mono (hu i)).trans_eq (he _).symm
  refine ⟨⟨g, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro t
    apply eq_of_le_of_rk_ge (le_iInf₂ fun _ h => hm h.le)
    obtain ⟨u, hu, lt, lim⟩ := exists_seq_strictMono_tendsto t
    have e : (⋂ i, Ici (u i)) = Ici t := by
      ext x
      simp only [mem_iInter, mem_Ici]
      exact ⟨le_of_tendsto' lim, fun h i => (lt i).le.trans h⟩
    rw [← he, ← e]
    exact sub _ hu.monotone (fun i => iInf₂_le (u i) (lt i))
  · apply eq_of_le_of_rk_ge le_top
    have t := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (s := fun i : ℝ => Ici (-i))
        (fun _ _ h => Ici_subset_Ici.mpr (neg_le_neg h)))
    have e : (⋃ i : ℝ, Ici (-i)) = univ := eq_univ_of_forall fun x =>
      mem_iUnion.mpr ⟨-x, by simp⟩
    rw [← hmass, ← e]
    exact le_of_tendsto' t fun i => (he _).trans_le (rk_mono (le_iSup g _))
  · symm
    apply eq_of_le_of_rk_ge bot_le
    have e : (⋂ i : ℝ, Ici i) = ∅ := eq_empty_of_forall_notMem fun x hx =>
      (lt_add_one x).not_ge (mem_iInter.mp hx (x+1))
    rw [rk_bot, ← measureReal_empty (μ := μ), ← e]
    exact sub _ monotone_id (fun i => iInf_le _ i)


variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X]


variable (o : X) (w : PosReal) (x y : X)

private theorem mass_win : rk (⊤ : BTWin o w) = BT.mass X :=
  (BTWin.system o).rk_top w

private theorem tail (t : ℝ) :
    (((displacement o x).prod (widthNoise w)).map (fun p => p.1 + p.2)).real (Ici t) =
      rk (BTWin.clip o w (shift x (w.val/2-t))) := by
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ici]
  have pre : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ici t = {p | t-p.1 ≤ p.2} := by
    ext; simp [add_comm]
  apply mul_left_cancel₀ w.2.ne'
  rw [pre, ← measureReal_def, widthNoise.prod_tail w (f := fun x => t-x) (by fun_prop),
    BTWin.len_eq, BTWin.val_val_clip]
  have := charted X
  let r := (Ramp.id.add (w.val/2-t) ⊓ (0:Ramp).add w.val) ⊔ 0
  have hr : apt o x r = shift x (w.val/2-t) ⊓ shift o w.val ⊔ o := by
    simp [r, apt_sup, apt_inf, apt_add]
  rw [← hr, rk_apt, add_sub_cancel_left]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [r, Ramp.sup_apply, Ramp.inf_apply, Ramp.add_apply, Ramp.zero_apply, Ramp.id_apply]
  have := w.2
  grind

public theorem base :
    (∀ t, (smth o w x).ge t = BTWin.clip o w (shift x (w.val/2-t))) ∧
    (smth o w x).law = ((displacement o x).prod (widthNoise w)).map (fun p => p.1 + p.2) := by
  obtain ⟨F, h⟩ := ofCuts (fun t => BTWin.clip o w (shift x (w.val/2-t)))
    (((displacement o x).prod (widthNoise w)).map (fun p => p.1 + p.2))
    (fun s t h => BTWin.monotone_clip _ _ (shift_mono le_rfl (sub_le_sub_left h _)))
    (by rw [measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
            preimage_univ, ← univ_prod_univ, Measure.prod_prod, show widthNoise w univ = 1 from measure_univ, mul_one,
            ← measureReal_def, displacement_univ, mass_win])
    (tail o w x)
  have law : F.law = ((displacement o x).prod (widthNoise w)).map (fun p => p.1 + p.2) := by
    apply Measure.ext_of_Ici
    intro t
    rw [← ofReal_measureReal (μ := F.law), ← ofReal_measureReal
      (μ := Measure.map _ _), tail, Score.law_real_Ici, h]
  have hf : F.L2 := by
    rw [Score.L2, law]
    exact (widthNoise.add_memLp w (memLp_displacement o x)).integrable_sq
  have step : ∀ t, (smth o w x).ge t = BTWin.clip o w (shift x (w.val/2-t)) := by
    have : Nonempty (Score2 (BTWin o w)) := ⟨0⟩
    let P (S : Score2 (BTWin o w)) := ∀ t, S.ge t = BTWin.clip o w (shift x (w.val/2-t))
    exact Classical.epsilon_spec (show ∃ S, P S from ⟨⟨F,hf⟩,h⟩)
  have e : (smth o w x).toScore = F := Score.ext (funext fun t => (step t).trans (h t).symm)
  exact ⟨step, by rw [e, law]⟩


public theorem rad_sq :
    dist (smth o w x) 0 ^ 2 = d₂ x o ^ 2 + w.val^2 * BT.mass X / 12 := by
  change Score.d2 _ 0 ^ 2 = _
  rw [Score.d2_sq_eq_diffLaw, Score.diffLaw_zero, (base o w x).2,
      widthNoise.add_sq w (memLp_displacement o x), displacement_univ, integral_sq_displacement, d₂_comm]

public theorem law : SmthLaw o where
  cut w x := (base o w x).1
  mean w x := by
    have hn : ∫ t, t ∂widthNoise w = 0 := by
      rw [widthNoise, integral_smul_measure, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [w.2]), integral_id]
      simp
    rw [Score.mean, (base o w x).2, integral_map (by fun_prop) (by fun_prop)]
    change (∫ p : ℝ × ℝ, id p.1 + id p.2 ∂_) = _
    rw [integral_add ((memLp_displacement o x).comp_fst _ |>.integrable (by norm_num))
                   ((widthNoise.memLp w).comp_snd _ |>.integrable (by norm_num)),
      integral_fun_fst, integral_fun_snd]
    simp [integral_displacement, hn]


section
include o
variable [MetricSpace X] [BTMetric X]

/-- If three distances have zero interpolation defect, curvature comparison follows.
Smooth in the long windows with arbitrary origin `o`. -/
private theorem comparison_of_zero_defect (m : X) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hm : (1 - t) * dist x m ^ 2 + t * dist y m ^ 2 -
      t * (1 - t) * dist x y ^ 2 = 0) :
    IsComparisonPoint x y t m := by
  let F := smth o
  let p w := interp (F w x) (F w y) t
  have tends (a b : X) :
      Tendsto (fun w => dist (F w a) (F w b)) atTop (𝓝 (dist a b)) := by
    rw [dist_eq_d₂ a b]
    exact (law o).tendsto_dist a b
  have rhs (z : X) :=
    ((((tends x z).pow 2).const_mul (1-t)).add (((tends y z).pow 2).const_mul t)).sub
      (((tends x y).pow 2).const_mul (t * (1-t)))
  have bound (z : X) (w : PosReal) := dist_interp_sq_le (F w x) (F w y) (F w z) ht hu
  -- Smooth m. It's asymptotically at p by comparison in the flag space.
  have zero_sq : Tendsto (fun w => dist (p w) (F w m) ^ 2) atTop (𝓝 0) := by
    have limit := rhs m
    rw [hm] at limit
    exact squeeze_zero (fun _ => sq_nonneg _) (bound m) limit
  have zero : Tendsto (fun w => dist (p w) (F w m)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using zero_sq.sqrt
  -- Now take z arbitrary. The comparison passes to the limit.
  intro z
  have error : Tendsto
      (fun w => dist (p w) (F w z) - dist (F w m) (F w z)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun _ => abs_dist_sub_le _ _ _) zero
  have last : Tendsto (fun w => dist (p w) (F w z)) atTop (𝓝 (dist m z)) := by
    simpa only [sub_add_cancel, zero_add] using error.add (tends m z)
  exact le_of_tendsto_of_tendsto' (last.pow 2) (rhs z) (bound z)

omit o

private theorem comparison (f g : Ramp) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    IsComparisonPoint (apt x y f) (apt x y g) t (apt x y (f.mix g t)) := by
  have := charted X
  apply comparison_of_zero_defect x _ _ _ ht hu
  rw [← dist_apt_mix_sq x y f g (f.mix g t) ht hu, dist_self, zero_pow]
  norm_num

/- Package the conclusions, as at the end of `OAI.NumberTheory.Langlands.BT.CAT`. -/

variable (X) in
private theorem curvature : CAT0 X where
  comparison x y _ ht hu := by
    have := charted X
    exact ⟨_, by simpa using comparison x y 0 .id ht hu⟩

end

variable (X) in
private theorem flat : Flat X where
  toCharted := charted X
  cat := curvature X
  apt_mix x y f g t := by
    have := curvature X
    let s := max 0 (min t 1)
    have hs : 0 ≤ s := le_max_left ..
    have hs' : s ≤ 1 := max_le zero_le_one (min_le_right ..)
    have hc := comparison x y f g hs hs'
    have hm : f.mix g t = f.mix g s := by
      ext
      rw [Ramp.mix_apply _ _ hs hs']
      rfl
    rw [hm, ← interp_clamp]
    exact eq_interp hs hs' (hc.dist_left hs hs').le (hc.dist_right hs hs').le

/-- A second proof of the same API provided by `OAI.NumberTheory.Langlands.BT.CAT`, obtaining
curvature
by long-window measurements and comparison in the flag space instead. -/
public theorem via_long_windows : AptAPI where
  flat X _ _ _ _ := flat X

end OAI.Geometry.Langlands.SmoothCAT
