module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Dense

import OAI.NumberTheory.Langlands.Profile.Mass
/-!
# Local overlap formulas: API
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open FundamentalCurve.Contact Arith _root_.MeasureTheory Function
open scoped ENNReal

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (l : T.Label G)

namespace Arith.Place.Eval

variable [SecondCountableTopology G] {v : Place R}
  [RankQuotients.{0}] [EvalRank] [ChamberGrade] (e : v.Eval) (s : Specialization v) [s.Good]
  {l} (hr : l.RankedPackets)

include hr

omit [SecondCountableTopology G] in
theorem tapeOverlap_base :
    OverlapBase T.mult (e.tapeOverlap s l) where
  nonneg _ _ _ _ := e.overlap_nonneg ..
  bound hw ht A B := by
    unfold tapeOverlap
    refine (e.overlap_le ..).trans ?_
    rw [max_eq_left ht, hr.codim _ hw]
    gcongr
    · exact hr.pos.le
    · exact min_le_right ..
  mono hw _ _ _ _ _ h h' := e.overlap_anti _ _ _ (hr.anti _ hw h) (hr.anti _ hw h')
  mono_time _ _ _ := (e.mono_overlap ..).monotoneOn _
  continuous hw _ :=
    (e.continuous_overlap ..).comp ((hr.continuous _ hw).prodMap (hr.continuous _ hw))
  continuous_time _ _ _ := (e.continuous_duration_overlap ..).continuousOn

variable {e s} {μ : Measure (TimeGroup G)}
  (h : OverlapLaw μ T.mult (e.tapeOverlap s l)) {A B E U : Profile G} {w t a b : ℝ}

include h

set_option backward.isDefEq.respectTransparency.types false in
/-- Erosion, throughout the window. -/
theorem erode (her : Erodes A U E) (hA : A.mass ≤ w) (hE : E.mass ≤ w)
    (ht : ENNReal.ofReal (width a b) ≤ U.fee μ) :
    e.atSp s a b (A := T.T w) (l.kernel w E) ≤ e.atSp s a b (l.kernel w A) := by
  rw [← specCut, ← specCut, ← overlap_full_iff, hr.codim w (A.mass_nonneg.trans hA),
    min_eq_right hA]
  exact h.erode her hA hE (le_max_right ..) ht

set_option backward.isDefEq.respectTransparency.types false in
omit hr [EvalRank] in
/-- Through the cap. On any window, sum contains the initial segment
leaving a final window of duration at most the fee. -/
theorem mark_le_packet_sup (hd : Disjoint (support A) (support B)) (hcap : Caps A B U)
    (hw : A.mass + B.mass ≤ w)
    (ht : 0 ≤ t) (hf : U.fee μ ≤ ENNReal.ofReal t) :
    e.mark a b t (T.T w) ≤ e.atSp s a b (l.kernel w A) ⊔ e.atSp s a b (l.kernel w B) := by
  rcases le_total (width a b) t with hh|hh
  · rw [mark_eq_bot _ _ _ hh, PP.Mark.bot_apply]
    exact bot_le
  rw [← specCut, ← specCut, ← overlap_prefix_eq_iff _ _ _ _ _ _ _ _ hh]
  apply (ENNReal.ofReal_eq_ofReal_iff (e.overlap_nonneg ..) (e.overlap_nonneg ..)).mp
  exact (h.at_cap hd hcap hw ht hf).trans
    (h.at_cap hd hcap hw (ht.trans hh) (hf.trans (ENNReal.ofReal_le_ofReal hh))).symm

/-- If the full first packet is seen up to t, its entire duration is paid by any cap. -/
theorem le_fee_of_full (hd : Disjoint (support A) (support B)) (hcap : Caps A B U)
    (hw : A.mass + B.mass ≤ w) (ha : 0 < A.mass)
    (ht : 0 ≤ t) (hfull : e.tapeOverlap s l w t A B = t * (T.mult * A.mass)) :
    ENNReal.ofReal t ≤ U.fee μ := by
  by_contra! hh
  set u := (U.fee μ).toReal
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  have heu : ENNReal.ofReal u = U.fee μ := ENNReal.ofReal_toReal (ne_top_of_lt hh)
  have he : e.tapeOverlap s l w t A B = e.tapeOverlap s l w u A B :=
    (ENNReal.ofReal_eq_ofReal_iff (e.overlap_nonneg ..) (e.overlap_nonneg ..)).mp
      ((h.at_cap hd hcap hw ht hh.le).trans (h.at_cap hd hcap hw hu heu.ge).symm)
  have h0 : 0 ≤ w := (add_nonneg ha.le B.mass_nonneg).trans hw
  have hl := (e.tapeOverlap_base s hr).bound h0 hu A B
  rw [← he, hfull, mul_le_mul_iff_left₀ (mul_pos hr.pos ha)] at hl
  exact hh.not_ge ((ENNReal.ofReal_le_ofReal hl).trans heu.le)

end Arith.Place.Eval

open Set

omit [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private theorem staircase {D : Type} [Lattice D] [BoundedOrder D] [IsModularLattice D]
    {x z : D} {t δ : ℝ} (p y : ℝ → D) (ht : 0 ≤ t) (hδ : 0 < δ)
    (p0 : p 0 = ⊤) (pt : p t = ⊥) (hp : Antitone p) (hy : MonotoneOn y (Icc 0 t))
    (hl : ∀ u ∈ Icc 0 t, y u ⊓ p u ≤ x)
    (hr : ∀ u ∈ Icc 0 t, z ≤ y u ⊔ p (min t (u + δ))) :
    z ≤ x := by
  let good (u : ℝ) := z ≤ (x ⊓ y u) ⊔ p u
  have step (u) (hu : u ∈ Icc 0 t) (h : good u) : good (min t (u + δ)) := by
    set v := min t (u + δ)
    have huv : u ≤ v := le_min hu.2 (le_add_of_nonneg_right hδ.le)
    have hv : v ∈ Icc 0 t := ⟨hu.1.trans huv, min_le_left ..⟩
    have hy' := hy hu hv huv
    refine (le_inf h (hr u hu)).trans ?_
    rw [sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_left),
      ← inf_sup_assoc_of_le _ (hp huv), ← sup_assoc]
    refine sup_le_sup_right ?_ _
    rw [inf_comm (p u)]
    exact sup_le (inf_le_inf_left _ hy') (le_inf (hl u hu) (inf_le_left.trans hy'))
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  have hg (m : ℕ) : good (min t (m * δ)) := by
    induction m with
    | zero => simp [good, ht, p0]
    | succ m ih =>
      simpa only [← min_add_add_right, ← min_assoc, min_eq_left
        (le_add_of_nonneg_right hδ.le), Nat.cast_succ, add_one_mul]
        using step (min t (m * δ)) ⟨le_min ht (by positivity), min_le_left ..⟩ ih
  have := hg n
  unfold good at this
  rw [min_eq_left ((div_lt_iff₀ hδ).mp hn).le, pt, sup_bot_eq] at this
  exact this.trans inf_le_left

namespace Arith.Place.Eval

variable [RankQuotients.{0}] [ChamberGrade] [EvalRank] {v : Place R}
  (e : v.Eval) (s : Specialization v) [s.Good]

set_option backward.isDefEq.respectTransparency.types false in
/-- A staircase of full overlaps at left (shorter durations)
and right (longer durations) implies a full overlap of the two endpoints. -/
theorem tape_staircase {l : T.Label G} (hr : l.RankedPackets)
    {w t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (A : Profile G) (B : ℝ → Profile G)
    (C : Profile G)
    (ha : A.mass ≤ w)
    (hb : ∀ u ∈ Icc 0 t, (B u).mass ≤ w)
    (hm : AntitoneOn B (Icc 0 t))
    (h₁ : ∀ u ∈ Icc 0 t, e.tapeOverlap s l w (t-u) A (B u) =
      (t-u) * (T.mult * A.mass))
    (h₂ : ∀ u ∈ Icc 0 t, e.tapeOverlap s l w (min t (u+δ)) (B u) C =
      min t (u+δ) * (T.mult * (B u).mass)) :
    e.tapeOverlap s l w t A C = t * (T.mult * A.mass) := by
  have hw := A.mass_nonneg.trans ha
  have ht' : width (-t) 0 = t := by simp [width, ht]
  have hfull := e.overlap_full_iff s (-t) 0 (T.T w) (l.kernel w A) (l.kernel w C)
  rw [ht', hr.codim w hw, min_eq_right ha] at hfull
  apply hfull.mpr
  refine staircase (fun u => e.mark (-t) 0 u (T.T w))
    (fun u => e.specCut s (-t) 0 (T.T w) (l.kernel w (B u))) ht hδ
    (by rw [mark_zero, PP.Mark.top_apply]) (by rw [mark_eq_bot _ _ _ ht'.le, PP.Mark.bot_apply])
    (fun _ _ h => e.antitone_mark _ _ h _) ?_ ?_ ?_
  · intro u hu z hz huz
    exact e.specCut_mono _ _ _ _ (hr.anti _ hw (hm hu hz huz))
  · intro u hu
    apply (e.overlap_suffix_full_iff _ _ _ _ _ _ _ hu.1 (hu.2.trans ht'.ge)).mp
    rw [ht', hr.codim w hw, min_eq_right ha]
    exact h₁ u hu
  · intro u hu
    apply (e.overlap_prefix_full_iff _ _ _ _ _ _ _ (le_min ht (add_nonneg hu.1 hδ.le))
      ((min_le_left ..).trans ht'.ge)).mp
    rw [hr.codim w hw, min_eq_right (hb u hu)]
    exact h₂ u hu

end Arith.Place.Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections
