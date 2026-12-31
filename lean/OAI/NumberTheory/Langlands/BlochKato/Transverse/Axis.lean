module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Budget
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Product

/-!
# Lane projection

In a full-phase workspace, mask an axial step to a patch by inserting
a model. Product localization gives a pointwise bound by gauge gain.
Transports through pushes.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

open Gauge

variable {M N : F.Model} {i : Bool} {p : Nat.Primes}

local notation "ν" => legMeasure G p
local notation "μ" => phaseMeasure G p

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma eye_embed (i) :
    MeasurableEmbedding (fun z : PhasePair G p => (eye i z, eye (!i) z)) := by
  cases i
  · exact MeasurableEmbedding.id
  · exact (MeasurableEquiv.prodComm ..).measurableEmbedding

lemma eye_pres (i) :
    MeasurePreserving (fun z => (eye i z, eye (!i) z)) ν ((μ).prod μ) := by
  cases i
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_swap

lemma off_lane (B : Surface G) (i p q t) :
    B.strip (!i) p (B.lane i q t) = 0 :=
  B.strip_lane_ne _ _ (.inl (by simp)) _

namespace Scan

variable [F.Sound] [BasicAPI]
variable {j : PhasePair G p → Gap F} {J : Gap F}

/-- An axial step is invisible off its phase support. -/
lemma lane_zero (s : Scan J j) {q t} (h : Step (B.lane i q t) M N) :
    ∀ᵐ z ∂ν, B.strip i p (B.lane i q t) (eye i z) = 0 → j z N.val M.val = 0 := by
  filter_upwards [s.off i ((B.prime q).nonneg (lane_pos h))] with z hz e
  rw [B.strip_eq, B.lane_eq,B.side_axis,ite_eq_left rfl] at e
  refine (j z).zero_trans (hz e _) ((j z).zero ?_)
  have k : twist ((-(B.ax i (B.prime q t))).val) N ≤ M := le_twist_iff.mp h.bound
  simpa only [Model.le_def,F.basic.twist_pr,neg_neg] using k

lemma toll_vanish (s : Scan J j) {q t} (h : Step (B.lane i q t) M N) :
    ∀ᵐ z ∂ν, B.strip i p (B.lane i q t) (eye i z) = 0 → toll j i M N z = 0 := by
  filter_upwards [s.lane_zero h] with z hz e
  exact (j z).zero_trans (hz e) ((j z).zero le_sup_left)

lemma toll_far (s : Scan J j) {q t} (h : Step (B.lane i q t) M N) (hne : p ≠ q) :
    ∀ᵐ z ∂ν, toll j i M N z = 0 := by
  filter_upwards [s.toll_vanish h] with z hz
  exact hz (by rw [B.strip_lane_ne _ _ (.inr hne)]; rfl)

variable [AxisAPI]

omit [BasicAPI] in
private lemma finite_mask (hm : M.FiniteChi) (hn : N.FiniteChi) (i p t) :
    (N ⊓ twist (B.lane i p t) M).FiniteChi := by
  have k := F.ax.chi_super N (twist (B.ax i (B.prime p t)).val M)
  rw [F.ax.chi_twist_pr] at k
  exact (EReal.add_ne_bot_iff.mp ((bot_lt_iff_ne_bot.mpr
    (EReal.add_ne_bot_iff.mpr ⟨hn,EReal.add_ne_bot_iff.mpr ⟨hm,by simp⟩⟩)).trans_le k).ne').2

variable [RRAPI]

lemma axis_toll (s : Scan J j) (full : B.m p = (inferInstance : MeasurableSpace (Phase G p)))
    {sym g} (k : AxisFits (F := F) sym i p g)
    {t} (h : Step (B.lane i p t) M N) (hm : M.FiniteChi) (hn : N.FiniteChi) :
    ∀ᵐ z ∂ν, toll j i M N z ≤ e+ (delta g M N (eye i z)) := by
  refine localized (eye_embed i) (eye_pres i) (s.toll_meas ..)
    (k.delta_int M N).aemeasurable.ennreal_ofReal (k.delta_int M N).lintegral_lt_top ?_
  intro a ha ε _
  have ht := lane_pos h
  obtain ⟨c,hc,b⟩ := t.bounded
  have ha' : MeasurableSet[B.m p] a := by rwa [full]
  let u := t ⊓ Mask.patch ha' c
  have hu : 0 ≤ u := le_inf ht ((Mask.patch ha').nonneg hc)
  have hu' := sub_nonneg.mpr (show u ≤ t from inf_le_left)
  have mask (z) : u z = a.indicator t z := by
    by_cases e : z ∈ a
    · simpa [u,e] using min_eq_left ((le_abs_self (t z)).trans (b z))
    simpa [u,e] using! ht z
  let P := N ⊓ twist (B.lane i p u) M
  have pair : Step (B.lane i p u) M P ∧ Step (B.lane i p (t-u)) P N :=
    Step.split (by simpa) ((B.lane i p).nonneg hu) ((B.lane i p).nonneg hu')
  refine ⟨0,fun w => e+ (delta g M P w),toll j i M P,aemeasurable_const,by simp,?_,?_,?_⟩
  · filter_upwards [s.toll_vanish pair.2] with z hz hz'
    have van := hz (by simp [mask,hz'])
    rw [Pi.zero_apply,← van]
    exact rate_trans _ _ _ pair.1.le pair.2.le
  · filter_upwards [k.delta_le pair.1.bound] with z hz
    rw [Pi.zero_apply,add_zero]
    by_cases e : z ∈ a
    · rw [Set.indicator_of_mem e]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub ((k.reads z).mono pair.2.le) le_rfl)
    rw [Set.indicator_of_notMem e]
    rw [← B.strip_eq, B.strip_lane, mask, Set.indicator_of_notMem e] at hz
    exact (ENNReal.ofReal_of_nonpos hz).le
  · intro Q hq
    rw [← ofReal_integral_eq_lintegral_ofReal (k.delta_int M P)
      (.of_forall (k.delta_nn pair.1.le)), k.bill pair.1.near]
    exact s.budget full pair.1 hm (finite_mask hm hn _ _ _) (off_lane ..) hq

end Scan

namespace Deck

variable {c : Corners F} {R : Radar F} [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]

lemma axis_toll (k : Deck c R) (hp : p ∈ B.good)
    {t} (h : Hop (B.lane i p t) M N) :
    ∀ᵐ z ∂ν, toll (R.j p) i M N z ≤ e+ (delta (R.axis i p) M N (eye i z)) := by
  let w : Corner F p := c.atPrime ⟨p,hp⟩
  obtain ⟨_,_,s,eq⟩ := k.survey.corner ⟨p,hp⟩
  obtain ⟨g,hg,a⟩ := k.cal.corner i ⟨p,hp⟩
  have h' := h.toStep.push w
  rw [B.push_lane] at h'
  have hm := h.left.adm.finite
  have hn := h.right.adm.finite
  filter_upwards [toll_corner w (k.scan hp) s eq h.toStep hm hn (off_lane ..),
    s.axis_toll (B.corner_m p) hg h' (w.inc.finite_push hm) (w.inc.finite_push hn)]
    with z e b
  rw [e, delta, a, a]
  exact b

end Deck

end OAI.NumberTheory.Langlands.BlochKato.Transverse
