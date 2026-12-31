module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.CoreRigidity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.VisiblePP
import OAI.NumberTheory.Langlands.Sb.SbPair
import OAI.NumberTheory.Langlands.RankHomLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Cheap.CheapMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PayBasic

/-!
# Action on core cuts

Operations on core families induce operations on core cuts
and commute with translation, by rigidity of core families.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample

open Filter TimeGroup
open scoped _root_.Topology Ac

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
    {R : Arith} {P : PrimePlaces R}
    {s : Sample P G} {m : ℝ}
    {A B : R.Bundle}
    {F H : TimeGroup G → A.Cut}

section Operations

variable [GermExactAPI] (hs : s.Valid m)

include hs

private lemma matching_inf_sup (h : s.IsCoreFamily A F) (k : s.IsCoreFamily A H)
    (op : A.Cut → A.Cut → A.Cut)
    (hop : op = (· ⊓ ·) ∨ op = (· ⊔ ·)) :
    s.Matching A (fun z => op (F z) (H z)) := by
  intro ε hε
  obtain ⟨c,hc,hm⟩ := h.matching (ε/2) (half_pos hε)
  obtain ⟨d,hd,km⟩ := k.matching (ε/2) (half_pos hε)
  refine ⟨min c d, lt_min hc hd, fun z γ hsel b hb hle => ?_⟩
  rw [min_mul_of_nonneg _ _ (scale_pos z).le] at hle
  specialize hm z γ hsel hb (le_min_iff.mp hle).1
  specialize km z γ hsel hb (le_min_iff.mp hle).2
  have hg := hsel.good hs.places
  rw [γ.distance_eq] at hm km ⊢
  refine le_trans ?_ ((add_le_add hm km).trans (by rw [← mul_add, add_halves]))
  rcases hop with rfl | rfl
  · rw [hg.bar_inf _ (h.visible _) (k.visible _),
      hg.cheap_inf _ h.neutral (h.cheap _) (k.cheap _)]
    exact le_trans (le_add_of_nonneg_left (rdist_nonneg ..)) (rdist_sup_add_rdist_inf ..)
  · rw [hg.bar_sup _ (h.visible _) (k.visible _),
      hg.cheap_sup _ h.neutral (h.cheap _) (k.cheap _)]
    exact le_trans (le_add_of_nonneg_right (rdist_nonneg ..)) (rdist_sup_add_rdist_inf ..)

private lemma matching_comp (h : s.IsCoreFamily A F)
    (op : A.Cut → B.Cut) (r : ℝ) (hr : 0 ≤ r)
    (bound : ∀ {γ : ReturnGerm P} (_ : γ.Good) (b : ℝ) (U : A.Cut) (_ : A.Visible U)
      (V : ℝ → A.Cut) (_ : A.Cheap V),
      dist (γ.bar B b (fun _ => op U)) (γ.bar B b (fun n => op (V n))) ≤
        r * dist (γ.bar A b (fun _ => U)) (γ.bar A b V)) :
    s.Matching B (fun z => op (F z)) := by
  intro ε hε
  obtain ⟨c,hc,hm⟩ := h.matching (ε/(r+1)) (by positivity)
  refine ⟨c,hc,fun z γ hsel b hb hle => ?_⟩
  specialize hm z γ hsel hb hle
  rw [γ.distance_eq] at hm ⊢
  refine (bound (hsel.good hs.places) _ _ (h.visible _) _ (h.cheap _)).trans
    (le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hm dist_nonneg (by positivity)) ?_)
  rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]

omit hs [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
private lemma core_clear_const (ha : A.Neutral) {X : A.Cut} (hx : A.Clear X) :
    s.IsCoreFamily A (fun _ => X) where
  neutral := ha
  visible _ := (Arith.Bundle.d_ne_bot.mp (by rw [hx]; exact EReal.zero_ne_bot)).visible
  continuous := continuous_const
  cheap _ := Arith.Bundle.Clear.cheap hx
  matching := by
    intro ε hε
    refine ⟨1,zero_lt_one,fun z γ hsel b hb hle => ?_⟩
    rw [γ.distance_eq, dist_self]
    exact mul_nonneg hb.le hε.le

open scoped RankMetric

private lemma core_inf (h : s.IsCoreFamily A F) (k : s.IsCoreFamily A H) :
    s.IsCoreFamily A (fun z => F z ⊓ H z) where
  neutral := h.neutral
  visible z := (h.visible z).inf (k.visible z)
  continuous := h.continuous.inf k.continuous
  cheap _ := (h.cheap _).inf (k.cheap _) h.neutral
  matching := matching_inf_sup hs h k _ (.inl rfl)

private lemma core_sup (h : s.IsCoreFamily A F) (k : s.IsCoreFamily A H) :
    s.IsCoreFamily A (fun z => F z ⊔ H z) where
  neutral := h.neutral
  visible z := (h.visible z).sup (k.visible z)
  continuous := h.continuous.sup k.continuous
  cheap _ := (h.cheap _).sup (k.cheap _) h.neutral
  matching := matching_inf_sup hs h k _ (.inr rfl)

private lemma core_push (h : s.IsCoreFamily A F) (hb : B.Neutral)
    {f : Mor A.gen B.gen} (hf : A.Integral B f) :
    s.IsCoreFamily B (fun z => f.push (F z)) where
  neutral := hb
  visible z := by
    obtain ⟨g,rfl⟩ := hf
    exact (h.visible z).push _ _
  continuous := f.continuous_push.comp h.continuous
  cheap _ := (h.cheap _).push h.neutral hf
  matching := by
    apply matching_comp hs h _ _ zero_le_one
    obtain ⟨g,rfl⟩ := hf
    intro γ hg b U hu V hv
    rw [hg.bar_push A B b _ hu, hg.cheap_push b h.neutral hb _ hv, one_mul]
    exact (γ.forward_gc A B b _).rdist_l_le ..

variable {K : TimeGroup G → B.Cut}

private lemma core_pull (k : s.IsCoreFamily B K) (ha : A.Neutral)
    {f : Mor A.gen B.gen} (hf : A.Integral B f) :
    s.IsCoreFamily A (fun z => f.pull (K z)) where
  neutral := ha
  visible z := by
    obtain ⟨g,rfl⟩ := hf
    exact (k.visible z).pull _ _
  continuous := f.continuous_pull.comp k.continuous
  cheap _ := (k.cheap _).pull ha k.neutral hf
  matching := by
    apply matching_comp hs k _ _ zero_le_one
    obtain ⟨g,rfl⟩ := hf
    intro γ hg b U hu V hv
    rw [hg.bar_pull A B b _ hu, hg.cheap_pull b ha k.neutral _ hv, one_mul]
    exact (γ.forward_gc A B b _).rdist_u_le ..

variable [Arith.NeutralTensor R]

private lemma core_tRight (h : s.IsCoreFamily A F) (hn : B.Neutral) :
    s.IsCoreFamily (A.tensor B) (fun z => (tRight B.gen).sub (F z)) where
  neutral := h.neutral.tensor hn
  visible z := (h.visible z).right _
  continuous := by
    let g := (Sb.pair A.gen B.gen).leftHom' (by rw [Sb.rk_top]; exact R.rank_nonneg _)
    exact g.continuous.comp h.continuous
  cheap _ := (h.cheap _).tRight hn
  matching := by
    apply matching_comp hs h _ B.rank (R.rank_nonneg _)
    intro γ hg b U _ V _
    rw [← hg.left_bar A B b (fun _ => U), ← hg.left_bar A B b V,
      (γ.cyl_left A B).dist_map, mul_comm]

private lemma core_tLeft (h : s.IsCoreFamily B K) (hn : A.Neutral) :
    s.IsCoreFamily (A.tensor B) (fun z => (tLeft A.gen).sub (K z)) where
  neutral := hn.tensor h.neutral
  visible z := (h.visible z).left _
  continuous := by
    let g := (Sb.pair A.gen B.gen).rightHom' (by rw [Sb.rk_top]; exact R.rank_nonneg _)
    exact g.continuous.comp h.continuous
  cheap _ := (h.cheap _).tLeft hn
  matching := by
    apply matching_comp hs h _ A.rank (R.rank_nonneg _)
    intro γ hg b U _ V _
    rw [← hg.right_bar A B b (fun _ => U), ← hg.right_bar A B b V,
      (γ.cyl_right A B).dist_map, mul_comm]

end Operations

open Arith.Bundle

variable [T2Space G] [GermExactAPI] (hs : s.Valid m)

include hs

private lemma rigid_rk (h : s.IsCoreFamily A F) (z : TimeGroup G) :
    rk (F z) = rk (F 1) := by
  have hb : s.IsCoreFamily A (fun _ => ⊥) := core_clear_const h.neutral A.d_bot
  simpa only [dist_eq_rdist, rdist, gap, bot_inf_eq, inf_bot_eq, Sb.rk_bot,
    sub_self, sub_zero, add_zero] using rigid_dist hs h hb z

private lemma action_of_germ [Arith.Coherent R] [Arith.NeutralTensor R] : s.Action where
  eq_act h := rigid_act hs h rfl
  rk_act h z := (rigid_rk hs h.family z).trans (congrArg rk h.act_one)
  core_clear hn _ h := (core_clear_const hn h).core_one
  act_clear hn _ h z := (rigid_act hs (core_clear_const hn h) rfl z).symm
  clear_of_fixed h hf := h.cheap.clear h.neutral tendsto_id (by simp only [hf]; exact tendsto_const_nhds)
  core_top hn := (core_clear_const hn ((d_top _).trans (by rw [hn.deg, EReal.coe_zero]))).core_one
  core_bot hn := (core_clear_const hn (d_bot _)).core_one
  closed := isClosed_core hs
  tendsto_rk_inf h := tendsto_rk_inf_core hs h.family (rigid_rk hs h.family)
  core_inf h k :=
    ⟨_,core_inf hs h.family k.family, by rw [h.act_one, k.act_one]⟩
  act_inf h k z :=
    (rigid_act hs (core_inf hs h.family k.family) (by rw [h.act_one, k.act_one]) z).symm
  core_sup h k :=
    ⟨_,core_sup hs h.family k.family, by rw [h.act_one, k.act_one]⟩
  act_sup h k z :=
    (rigid_act hs (core_sup hs h.family k.family) (by rw [h.act_one, k.act_one]) z).symm
  core_push h hn _ hf :=
    ⟨_,core_push hs h.family hn hf, by rw [h.act_one]⟩
  act_push h hn _ hf z :=
    (rigid_act hs (core_push hs h.family hn hf) (by rw [h.act_one]) z).symm
  core_pull h hn _ hf :=
    ⟨_,core_pull hs h.family hn hf, by rw [h.act_one]⟩
  act_pull h hn _ hf z :=
    (rigid_act hs (core_pull hs h.family hn hf) (by rw [h.act_one]) z).symm
  core_tRight h hn :=
    ⟨_,core_tRight hs h.family hn, by rw [h.act_one]⟩
  act_tRight h hn z :=
    (rigid_act hs (core_tRight hs h.family hn) (by rw [h.act_one]) z).symm
  core_tLeft h hn :=
    ⟨_,core_tLeft hs h.family hn, by rw [h.act_one]⟩
  act_tLeft h hn z :=
    (rigid_act hs (core_tLeft hs h.family hn) (by rw [h.act_one]) z).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem CoreAPI.of_germ [GermExactAPI] : CoreAPI where
  action hs := Sample.action_of_germ hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections
