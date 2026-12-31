module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.PairingLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Exposure
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Removing exposure penalties
-/

noncomputable section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

variable {L M : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {S : ScorePair L M} {x : Score L} {y : Score M}

open Exposure

public theorem rel.test (h : S.rel x y) (m r) :
    S.rel (Exposure.test x m r) (Exposure.test y m r) :=
  (h.scale _).shift _

private lemma formula (x : Score L) (m r) :
    (Exposure.test x m r).pair (.ind (x.gt 0)) = ∫ a : ℝ,
      (max (2*m/r) 0 * a + -m) * (Set.Ioi 0).indicator (fun _ => 1) a ∂x.law := by
  rw [← x.cut_grid_Ioi]
  exact ((x.realizes.scale_max _).addConst _).pair (x.grid.realizes_ind (.Ioi _))

public theorem rel.value (h : S.rel x y) (m r) :
    (Exposure.test y m r).pair (.ind (y.gt 0)) =
      S.ratio * (Exposure.test x m r).pair (.ind (x.gt 0)) := by
  rw [formula, formula, h.law, integral_smul_nnreal_measure]
  rfl

/-- Degree regularity needed here: local upper semicontinuity and a global
rank-linear upper bound. -/
public structure Tame (d : L → EReal) : Prop where
  usc (x : L) (a : ℝ) : d x < a → ∃ r > 0, ∀ y, rdist y x < r → d y ≤ a
  cap : ∃ b : ℝ, ∀ y, d y ≤ ↑(b * rk y)

private lemma tame_bound {d : L → EReal} (hd : Tame d) (u : L) (a : ℝ) (ha : d u < a) :
    ∃ m, 0 ≤ m ∧ ∀ v, d v ≤ ↑(a + m * rdist v u) := by
  obtain ⟨r,hr,hr'⟩ := hd.usc _ _ ha
  obtain ⟨b,hb⟩ := hd.cap
  let B := |b| * rk (⊤ : L)
  let m := max 0 ((B-a)/r)
  have hm : 0 ≤ m := le_max_left ..
  refine ⟨m,hm, fun v => ?_⟩
  by_cases h : rdist v u < r
  · exact (hr' v h).trans (EReal.coe_le_coe_iff.mpr
      (le_add_of_nonneg_right (mul_nonneg hm (rdist_nonneg ..))))
  refine (hb v).trans (EReal.coe_le_coe_iff.mpr ?_)
  have h1 : b * rk v ≤ B :=
    mul_le_mul (le_abs_self b) (rk_mono le_top) (rk_nonneg _) (abs_nonneg _)
  have h2 : B - a ≤ m * r := (div_le_iff₀ hr).mp (le_max_right ..)
  linarith [mul_le_mul_of_nonneg_left (not_lt.mp h) hm]

public theorem peel {d : L → EReal} (hd : Tame d) (hx : x.L1)
    (c : EReal)
    (h : ∀ m r, ∃ v, c + ↑((test x m r).pair (.ind (x.gt 0))) ≤
      d v + ↑((test x m r).pair (.ind v))) :
    c ≤ d (x.gt 0) := by
  by_contra! hlt
  obtain ⟨a, ha, hac⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨b, hab, hbc⟩ := EReal.exists_between_coe_real hac
  obtain ⟨m, hm, hm'⟩ := tame_bound hd _ _ ha
  have hpos : 0 < b - a := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hab)
  obtain ⟨r, hr, hr'⟩ := (eventually_mem_nhdsWithin.and
    ((loss_tendsto x m).eventually (gt_mem_nhds hpos))).exists
  change loss x m r < b - a at hr'
  obtain ⟨v, hv⟩ := h m r
  have him := ((add_le_add_left hbc.le _).trans hv).trans (add_le_add_left (hm' v) _)
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at him
  linarith [pin hx hm hr v]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair
