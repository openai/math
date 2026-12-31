module

public import OAI.NumberTheory.Langlands.AR.Room.Prism
public import OAI.NumberTheory.Langlands.Mor.Canopy
public import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.PrismSandwich
import OAI.NumberTheory.Langlands.BTEnergy
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Image bound for a specialized score inside a window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Room

variable {I : Type} {n : I → ℝ} {R : AR n} {S : R.Stationary}
  {v : I} {x y : R.C} (P : R.Room S v x) (Q : R.Room S v y)
  {f : Score (Sb (R.gen x))} {g : Score (Sb (R.gen y))}
  {T : ℝ}

/-- Specialized score, read on a window. -/
def solar (a b : ℝ) (f : Score (Sb (R.gen x))) : Sb (R.win v x a b) :=
  P.cut a b (P.prism.send f)

variable {a b : ℝ}

lemma lift_solar (hf : f.InRange a b) : P.lift (P.solar a b f) = P.prism.send f := by
  obtain ⟨hl,hr⟩ := (P.prism.sends_bounded ⟨_,_,hf⟩).bounds hf
  exact P.lift_cut_of_mem hl hr

lemma solar_le (hf : f.InRange a b) (U) :
    P.solar a b f ≤ U ↔
      ∀ t, t ≤ b → ((R.win v x).ch a t a b).push (R.sp v (f.ge t) a t) ≤ U := by
  have he := P.prism.sends_bounded ⟨_,_,hf⟩
  have hl := (he.bounds hf).1
  rw [← P.lift_le, P.lift_solar hf]
  constructor
  · intro h t ht
    rw [← P.lift_le, P.lift_push le_rfl ht, ← P.prism_strip]
    refine sup_le ?_ (hl.trans h)
    exact (he.strip_le a t).trans (sup_le h (hl.trans h))
  · intro h
    refine le_sup_left.trans ((he a).2 ?_)
    rintro _ ⟨t,rfl⟩
    dsimp only
    by_cases ht : t ≤ b
    · have hh := P.lift_le.mpr (h t ht)
      rw [P.lift_push le_rfl ht, ← P.prism_strip] at hh
      exact le_sup_left.trans hh
    · have hb : f.ge t = ⊥ := le_bot_iff.mp (by simpa [Score.ge_constant, ht] using hf.2 t)
      rw [hb, P.prism.strip_bot]
      exact P.shift_le_lift _

lemma push_solar_le (hf : f.InRange a b) (hg : g.InRange a b)
    (p : Mor x y) (h : ∀ t, (R.gen.map p).push (f.ge t) ≤ g.ge t) :
    ((R.winAt v a b).map p).push (P.solar a b f) ≤ Q.solar a b g := by
  rw [Mor.push_le_iff, P.solar_le hf]
  intro t ht
  rw [← Mor.push_le_iff, ← Mor.seq_push, R.winAt_map, Mor.seg_nat _ le_rfl ht, Mor.seq_push]
  refine le_trans ?_ ((Q.solar_le hg _).mp le_rfl t ht)
  exact Mor.push_mono _ (R.sp_natural v p (h t) a t)

lemma solar_support (hf : f.InRange a b) : P.solar a b f ≤ R.sp v (f.gt a) a b := by
  rw [P.solar_le hf]
  intro t ht
  rcases le_or_gt t a with ha | ha
  · rw [← P.lift_le, P.lift_push le_rfl ht, P.lift_of_ge ha, sup_idem]
    exact P.shift_le_lift _
  · rw [Mor.push_le_iff, (R.sp_strict _ _).pull ha.le ht]
    exact R.sp_mono _ (f.ge_le_gt ha) _ _


/-- Auxiliary radial mean hypothesis (to isolate the dependency). -/
def MeanLaw : Prop :=
  ∀ f : Score (Sb (R.gen x)), f.Bounded → rk (P.prism.send f) = f.mean

lemma rk_solar (hp : P.MeanLaw) (hf : f.InRange 0 T) :
    rk (P.solar 0 T f) = f.mean := by
  rw [←hp f ⟨_,_,hf⟩, ← P.lift_solar hf, P.rk_lift]
  simp

variable {p : Mor x y} (hp : P.MeanLaw) (hq : Q.MeanLaw)
  (hh : R.Strict p) (he : (R.gen.map p).Epic)
  {h : Score (Sb (R.gen y))} (hg : g.InRange 0 T) (hT : 0 ≤ T)

private lemma rank_pull {C : Ac} [Abel C] [Measured C]
    {x y : C} {p : Mor x y} (h : p.Epic) (U) : rk (p.pull U) = rk U + rk p.ker := by
  rw [Sb.rk_eq, Length.sb_pull, h.range, inf_top_eq]
  rfl

include hp hq hh he hg hT

lemma solar_canopy :
    P.solar 0 T ((R.gen.map p).canopy T g) =
      ((R.winAt v 0 T).map p).pull (Q.solar 0 T g) := by
  have hb := (R.gen.map p).canopy_range hg.1 hT
  refine eq_of_le_of_rk_ge (Mor.push_le_iff.mp
    (P.push_solar_le Q hb hg p (fun t => (he.canopy_push_ge hg.2 t).le))) ?_
  rw [P.rk_solar hp hb, he.mean_canopy hg.2 hg.bounded.l2.l1,
    rank_pull (hh.epic he v 0 T), Q.rk_solar hq hg, ← hh.sp_ker, R.rk_sp,
    sub_zero, max_eq_left hT]

lemma gap_canopy (hu : h.InRange 0 T) :
    gap (P.prism.send ((R.gen.map p).canopy T g)) (P.prism.send ((R.gen.map p).canopy T h)) =
      gap (Q.prism.send g) (Q.prism.send h) := by
  rw [← P.lift_solar ((R.gen.map p).canopy_range hg.1 hT),
    ← P.lift_solar ((R.gen.map p).canopy_range hu.1 hT),
    ← Q.lift_solar hg, ← Q.lift_solar hu, P.gap_lift, Q.gap_lift,
    P.solar_canopy Q hp hq hh he hg hT, P.solar_canopy Q hp hq hh he hu hT]
  rw [gap, ← Mor.pull_inf, rank_pull (hh.epic he v 0 T),
    rank_pull (hh.epic he v 0 T), add_sub_add_right_eq_sub, gap]

private lemma sqGap_canopy (hu : h.InRange 0 T) :
    sqGap (P.prism.send ((R.gen.map p).canopy T g)) (P.prism.send ((R.gen.map p).canopy T h)) =
      sqGap (Q.prism.send g) (Q.prism.send h) := by
  unfold sqGap
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  dsimp only
  have ht0 : 0 ≤ t := le_of_lt ht
  have ub := ((Q.prism.sends_bounded hg.bounded).bounds hg).2
  have hb := (R.gen.map p).canopy_range hg.1 hT
  have ub' := ((P.prism.sends_bounded hb.bounded).bounds hb).2
  rw [← BT.gap_inf_of_le _ ub, ← BT.gap_inf_of_le _ ub',
    ← ((Q.prism.sends_bounded hu.bounded).addConst t |>.inf_constant T).send_eq,
    ← ((P.prism.sends_bounded ((R.gen.map p).canopy_range hu.1 hT).bounded).addConst t
      |>.inf_constant T).send_eq,
    Mor.addConst_canopy, Mor.canopy_inf_constant _ (le_add_of_nonneg_right ht0)]
  apply P.gap_canopy Q hp hq hh he hg hT
  exact ⟨le_inf ((Score.constant_mono (by linarith : 0 ≤ 0+t)).trans (hu.addConst t).1)
    (Score.constant_mono hT), inf_le_right⟩

lemma dist_canopy (hu : h.InRange 0 T) :
    dist (P.prism.send ((R.gen.map p).canopy T g)) (P.prism.send ((R.gen.map p).canopy T h)) =
      dist (Q.prism.send g) (Q.prism.send h) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_d₂, dist_eq_d₂, d₂_sq, d₂_sq, sqGap_canopy P Q hp hq hh he hg hT hu,
    sqGap_canopy P Q hp hq hh he hu hT hg]

end OAI.NumberTheory.Langlands.AR.Room
