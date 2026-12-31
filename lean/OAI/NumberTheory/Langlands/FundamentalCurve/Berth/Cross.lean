module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Berth.Reach.Combine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Relay
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic
import Mathlib.Tactic.LinearCombination

/-!
Two ways of estimating across marks in the specialized range. The barrier
estimate compares on one short segment; the other estimates concern gap
to/from the end mark.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Berth

open Payload Filter
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} {D : W.Denoms} {C : Ac.{0}} {j : W.C → C}
  {γ : Ultrafilter G.Far} {χ : G.Pt} {v : ℝ}
  {p : Payload W j γ} {P H : Pattern G.Z} {X Y : W.C}

variable {f : G.Z → G.Z → Mor X Y} {B K : Pattern G.Z} {δ ε : ℝ}

namespace Payload.Valid

variable {R : p.S.pred (bip (j X) (j Y))} (hp : p.Valid D P χ v)

include hp

theorem note_zero [Pattern.CylRules G.K] (X : W.C) : p.note 0 X = ⊤ := by
  have e := p.ch.reflect_eq (hp.tab_rel .zero X) (p.ch.top _) <|
    fun a => .of_forall fun i => hp.mark_zero X a i
  rw [note, e, p.σ.sp_top]

theorem note_le (hB : Fits B P) (hK : Fits K P) (hle : B ≤ K) (X : W.C) :
    p.note K X ≤ p.note B X :=
  p.σ.mono <| p.ch.reflect_le (hp.tab_rel hK X) (hp.tab_rel hB X)
    (fun a => .of_forall fun i => hp.mark_le hle hK.le X a i)

theorem cross [W.Laws] [Pattern.CylRules G.K] (hR : p.Hit R H f ε) (hh : Fits H P)
    (sf : ∀ x y, W.Strict (f x y)) {r : Mor X Y} (hr : W.Strict r)
    (hB : B.IsProfile) (hK : K.IsProfile) (hle : B + K ≤ H)
    (near : W.score.CloseFar γ f r K δ) :
    gap (p.U.image (p.fixed r) (p.note B X)) (p.U.ran (p.σ.sp R) ⊔ p.note (B + K) Y)
      ≤ v * (K.mass * δ + 2 * ε) := by
  have fit : Fits (B + K) P := ⟨hB.add hK, hle.trans hh.le⟩
  have fit' : Fits B P := ⟨hB, (le_add_of_nonneg_right (Pattern.zero_le K)).trans fit.le⟩
  have toll : p.S.toll R (p.fix r) (p.tab B X) (p.tab (B + K) Y) ≤ ε + K.mass * δ := by
    apply hR.near.toll_bound (hp.fix_rel hr) (hp.tab_rel fit' X) (hp.tab_rel fit Y)
    apply (Net.pattern K δ).paid.of_le
    intro a
    have q : ∀ᶠ i in γ, pulse K a i *
        W.score.q (A.inc i.pt) (pulse K a i) (f (a / i.jump) 1 - r)
        ≤ pulse K a i * δ := by
      rcases (K.nonneg a).eq_or_lt with e|e
      · simp [pulse, ← e]
      · exact (near a e).mono fun i hi => mul_le_mul_of_nonneg_left hi (pulse_nonneg ..)
    filter_upwards [q] with i hi
    let z := f (a / i.jump) 1 - r
    have hz : W.score.Strict z := (sf ..).sub hr
    have k := hp.reads a i
    simp only [target, pose, still]
    rw [(p.T a i).toll_fat _ _ _ (hp.mark_le hle hh.le ..),
        show f (a / i.jump) 1 = z + r from (sub_add_cancel ..).symm,
        k.view_add hz hr, (k.fn hr).toll_plus (k.fn hz), hp.grade B K fit.le hz]
    exact hi
  rw [← hp.scale]
  apply ((hp.good hr).barrier R (p.tab B X) (p.tab (B + K) Y)).trans
  linear_combination hR.low + mul_le_mul_of_nonneg_left toll p.σ.nonneg

theorem gap_end (hR : p.Hit R H f ε) (hh : Fits H P) :
    gap (p.note H Y) (p.U.ran (p.σ.sp R)) ≤ v * ε := by
  have sub : p.σ.sp (p.S.mulVal R) ≤ p.U.ran (p.σ.sp R) :=
    (p.σ.sp_pre_le ..).trans (p.U.mulVal_le_ran _)
  apply (gap_anti_right sub _).trans
  apply (p.σ.gap_sp_le (p.tab H Y) _).trans
  rw [hp.scale]
  apply mul_le_mul_of_nonneg_left _ hp.pos.le
  apply hR.near.mulVal.gap_of_ge (hp.tab_rel hh Y)
  intro a
  filter_upwards with i
  rw [target, (p.T a i).mulVal_fat]
  exact le_sup_right

theorem gap_gone (hR : p.Hit R H f ε) (hh : Fits H P)
    (sf : ∀ x y, W.Strict (f x y)) (hB : B.IsProfile) (hle : B ≤ H)
    (g : W.score.Gone γ f B) :
    gap (p.U.ran (p.σ.sp R)) (p.note B Y) ≤ v * ε := by
  have fit : Fits B P := ⟨hB, hle.trans hh.le⟩
  have sub : p.U.ran (p.σ.sp R) ≤ p.σ.sp (p.S.ran R) := p.σ.le_sp_map ..
  apply (gap_mono_left sub _).trans
  apply (p.σ.gap_sp_le _ (p.tab B Y)).trans
  rw [hp.scale]
  apply mul_le_mul_of_nonneg_left _ hp.pos.le
  rw [← add_zero ε]
  apply hR.near.ran.gap_bound (hp.tab_rel fit Y)
  apply Net.paid
  apply Net.of_zero_limit
  intro a
  have tend : Filter.Tendsto (fun i : G.Far =>
      B a * W.score.q (A.inc i.pt) (pulse B a i) (f (a / i.jump) 1)) γ (nhds 0) := by
    rcases (B.nonneg a).eq_or_lt with e|e
    · simp [← e]
    · simpa only [mul_zero] using (g a e).const_mul (B a)
  apply tend.congr'
  filter_upwards with i
  symm
  rw [target, (p.T a i).ran_fat, gap_eq, sup_assoc,
      sup_eq_right.mpr (hp.mark_le hle hh.le Y a i), ← gap_eq,
      pose, hp.gap_ran (sf ..) fit.le]
  simp only [pulse]
  rw [mul_assoc, mul_div_cancel_left₀ _ (i.duration_pos a).ne']

end Payload.Valid

/-- Propagation for reachable operators. -/
theorem Stock.relay [W.Laws] [Pattern.CylRules G.K]
    (stock : Stock D j γ)
    (r : ∀ χ v, 0 < v → Reach D j γ χ v f)
    (sf : ∀ x y, W.Strict (f x y)) :
    W.score.Relay γ f := by
  intro B K hB hK hn g m hm δ _ near χ v hv guard
  apply le_of_forall_pos_le_add
  intro t ht
  have mass := hK.cutoff.mass_pos hn
  obtain ⟨ε, he, eh⟩ := Reach.small 3 (mul_pos mass ht)
  let H := B + K
  have hH : H.IsProfile := hB.add hK
  have leB : B ≤ H := le_add_of_nonneg_right (Pattern.zero_le K)
  have leK : K ≤ H := le_add_of_nonneg_left (Pattern.zero_le B)
  obtain ⟨P, hpP, fit, rP⟩ :=
    (bulk_prof.and ((bulk_fits hH).and (r χ v hv hH he))).exists
  obtain ⟨p, hp⟩ := stock P hpP χ v hv
  obtain ⟨R, hR⟩ := rP hp
  have fb : Fits B P := ⟨hB, leB.trans fit.le⟩
  have fk : Fits K P := ⟨hK, leK.trans fit.le⟩
  have c := hp.cross hR fit sf hm Pattern.isProfile_zero hK (by rwa [zero_add]) near
  rw [hp.note_zero, p.U.image_top, zero_add] at c
  have shift : p.note B Y ≤ p.note K Y := by
    rcases guard with h|⟨_, b, bv⟩
    · exact hp.note_le fk fb h Y
    · exact hp.erosion fk fb b bv Y
  let range := p.U.ran (p.σ.sp R)
  have d : gap (range ⊔ p.note K Y) (p.note K Y) ≤ v * ε := by
    rw [gap_eq, sup_assoc, sup_idem, ← gap_eq]
    exact (gap_anti_right shift _).trans (hp.gap_gone hR fit sf hB leB g)
  apply le_of_mul_le_mul_left _ (mul_pos hv mass)
  rw [← hp.output fk hm]
  apply (gap_triangle _ (range ⊔ p.note K Y) _).trans
  apply (add_le_add c d).trans
  linear_combination mul_le_mul_of_nonneg_left eh hv.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Berth
