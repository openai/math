module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Centered
import OAI.NumberTheory.Langlands.BlochKato.Centering

/-!
# Closure rules for admissibility

All twists have finite intercept. Joins/meets and disjoint gluings stay admissible.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [F.Sound] [AxisAPI]
  {M N P : F.Model}

lemma Admissible.shift (hm : M.Admissible) (d) : (twist d M).Admissible := by
  intro r
  obtain ⟨p,hp⟩ := B.D.pr_deg (B.D.deg d)
  obtain ⟨c,hc⟩ := hm (r + B.spread (d-p.val))
  refine ⟨c + (quad (B.D.deg p) + polar (B.D.deg p) M.charges),
    fun e he he' => ?_⟩
  have hd : B.D.deg (e + d - p) = 0 := by rw [map_sub, map_add, he, hp, zero_add, sub_self]
  rw [← twist_add, ← add_sub_cancel (p : B.D) (e + d)]
  rw [twist_add, F.ax.chi_twist_pr, F.ax.charges_twist, hd, add_zero, EReal.coe_add]
  refine add_le_add (hc _ hd ?_) le_rfl
  rw [add_sub_assoc]
  exact (B.spread_add ..).trans (add_le_add he' le_rfl)

lemma Admissible.finite_twist (hm : M.Admissible) (d) : (twist d M).FiniteChi :=
  (hm.shift d).finite

variable [RRAPI]

lemma upper_center (M : F.Model) :
    ∃ a : ℝ, ∀ d, B.D.deg d = 0 → (twist d M).chi ≤ ↑a := by
  obtain ⟨a,h⟩ := M.bound_center (F.rr.regular_bot.cell F.rr.regular_top bot_le)
  refine ⟨a, fun d hd => ?_⟩
  by_cases e : (twist d M).chi = ⊥
  · exact e.trans_le bot_le
  rw [← EReal.coe_toReal (F.ax.chi_ne_top _) e, EReal.coe_le_coe_iff]
  exact h d hd e

private lemma admissible_of_sum (hm : M.Admissible) (hn : N.Admissible) (Q : F.Model)
    (le : ∀ d, (twist d M).chi + (twist d N).chi ≤ (twist d P).chi + (twist d Q).chi) :
    P.Admissible := by
  intro r
  obtain ⟨a,ha⟩ := hm r
  obtain ⟨b,hb⟩ := hn r
  obtain ⟨c,hc⟩ := Q.upper_center
  refine ⟨a + b - c, fun d hd hd' => ?_⟩
  rw [EReal.coe_sub, EReal.coe_add, EReal.sub_le_iff_le_add (by simp) (by simp)]
  exact (add_le_add (ha _ hd hd') (hb _ hd hd')).trans ((le d).trans (add_le_add le_rfl (hc d hd)))

lemma Admissible.sup (hm : M.Admissible) (hn : N.Admissible) : (M ⊔ N).Admissible := by
  refine admissible_of_sum hm hn (M ⊓ N) (fun d => ?_)
  rw [OrderIso.map_sup, OrderIso.map_inf]
  exact F.ax.chi_super ..

lemma Admissible.inf (hm : M.Admissible) (hn : N.Admissible) : (M ⊓ N).Admissible := by
  refine admissible_of_sum hm hn (M ⊔ N) (fun d => ?_)
  rw [add_comm (twist d (M ⊓ N)).chi, OrderIso.map_sup, OrderIso.map_inf]
  exact F.ax.chi_super ..

lemma Admissible.glue (hm : M.Admissible) (hn : N.Admissible)
    {d e} (hde : d ⊓ e = 0) (hg : Glue d e M N P) : P.Admissible := by
  obtain ⟨_,h⟩ := (hg.eventually_eq hde).exists
  rw [h]
  exact (hm.shift _).inf (hn.shift _)

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model
