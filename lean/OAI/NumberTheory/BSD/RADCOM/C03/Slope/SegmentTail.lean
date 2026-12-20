module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.SlopeTail

/-! Tails and canonical splits. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Set OAI.NumberTheory.HeckeWeil.AR
open scoped Segment DistRank

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
variable [MetricSpace L] [DistRank L] [IicComplete L]
variable {D : Deg L ℝ} {a b x u : L} {s t : ℝ}

namespace Segment

open Filter

omit [OrderBot L] [LenZero L] in
lemma complete_icc (a b : L) : IsComplete (Icc a b) := by
  intro f hf le
  obtain ⟨x,_,hx⟩ := IicComplete.complete b f hf (le.trans (principal_mono.mpr Icc_subset_Iic_self))
  have := hf.1
  exact ⟨x, isClosed_Icc.mem_of_tendsto (tendsto_id'.mpr hx) (le_principal_iff.mp le), hx⟩

omit [OrderBot L] [LenZero L] in
lemma iicComplete_icc (a b : L) : IicComplete (Icc a b) :=
  have := (complete_icc a b).completeSpace_coe
  ⟨fun _ => isClosed_Iic.isComplete⟩

variable (h : D.Segment a b)
include h

lemma hi_interval [Nonempty (Icc a b)] (t) :
    ((D.interval a b).hi t : L) = (D.onSeg a b).hi t := by
  have := h.fact
  have := iicComplete_icc a b
  refine (h.closedLaw.le_hi ((h.opt_interval _).mp (h.full.hi_opt t))).antisymm ?_
  have o := h.closedLaw.hi_opt t
  exact h.full.le_hi ((h.opt_interval ⟨_,o.1.2⟩).mpr o)

lemma lo_interval [Nonempty (Icc a b)] (t) :
    ((D.interval a b).lo t : L) = (D.onSeg a b).lo t := by
  have := h.fact
  have := iicComplete_icc a b
  apply Eq.symm
  refine (h.closedLaw.lo_le ((h.opt_interval _).mp (h.full.lo_opt t))).antisymm ?_
  have o := h.closedLaw.lo_opt t
  exact h.full.lo_le ((h.opt_interval ⟨_,o.1.2⟩).mpr o)

lemma Ici (t) : (D.seg a b).μ.real (Ici t) = len ((D.onSeg a b).hi t) - len a := by
  have := h.fact
  have := iicComplete_icc a b
  rw [seg, h.full.Ici, len_icc, h.hi_interval]

lemma Ioi (t) : (D.seg a b).μ.real (Ioi t) = len ((D.onSeg a b).lo t) - len a := by
  have := h.fact
  have := iicComplete_icc a b
  rw [seg, h.full.Ioi, len_icc, h.lo_interval]

end Segment

lemma _root_.OAI.NumberTheory.BSD.RADCOM.SLaw.unique_split {a b c d : SLaw} (e : a + b = c + d)
    (al : a.Lower t) (bu : b.Upper t) (cl : c.Lower t) (du : d.Upper t)
    (m : a.mass = c.mass) : a = c ∧ b = d := by
  have f (s) (ge : t ≤ s) : a.call s = c.call s := by
    simpa [(bu.mono ge).call, (du.mono ge).call] using congrArg (·.call s) e
  have p : a.moment = c.moment := by
    have x := al.put
    have y := cl.put
    rw [a.put_eq, f t le_rfl, m] at x
    rw [c.put_eq] at y
    linarith
  have ac : a = c := SLaw.call_ext fun s => by
    rcases le_total t s with g|g
    · exact f s g
    · have q := (al.mono g).put.trans (cl.mono g).put.symm
      rwa [a.put_eq, c.put_eq, p, m, sub_left_inj] at q
  rw [ac] at e
  exact ⟨ac, SLaw.call_ext fun s => by simpa using congrArg (·.call s) e⟩

open MeasureTheory
lemma _root_.OAI.NumberTheory.BSD.RADCOM.SLaw.lower_restrict_Ioi (a : SLaw) (t) : (a.restrict (Ioi t)).Lower t :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ h => le_of_lt h

lemma _root_.OAI.NumberTheory.BSD.RADCOM.SLaw.upper_restrict_Iio (a : SLaw) (t) : (a.restrict (Iio t)).Upper t :=
  (ae_restrict_mem measurableSet_Iio).mono fun _ h => le_of_lt h

lemma Segment.split_hi (h : D.Segment a b) (t) :
    D.seg a ((D.onSeg a b).hi t) = (D.seg a b).restrict (Set.Ici t) ∧
    D.seg ((D.onSeg a b).hi t) b = (D.seg a b).restrict (Iio t) := by
  have o := h.closedLaw.hi_opt t
  have l := h.pre o.1
  have r := h.post o.1
  obtain ⟨hl,hr⟩ := (l.opt_iff r).mp o
  refine SLaw.unique_split ?_ hl hr (SLaw.lower_restrict_Ici ..)
    (SLaw.upper_restrict_Iio ..) ?_
  · rw [← l.add r o, ← compl_Ici, SLaw.restrict_add_compl _ measurableSet_Ici]
  · rw [l.mass, SLaw.mass_restrict, h.Ici]

lemma FullOn.split_hi (h : D.FullOn u) (t) :
    D.seg ⊥ (D.hi t) = D.slope.restrict (Set.Ici t) ∧
    D.seg (D.hi t) u = D.slope.restrict (Iio t) := by
  rw [← h.seg, ← h.onSeg.hi]
  exact h.whole.split_hi t

lemma Segment.split_lo (h : D.Segment a b) (t) :
    D.seg a ((D.onSeg a b).lo t) = (D.seg a b).restrict (Set.Ioi t) ∧
    D.seg ((D.onSeg a b).lo t) b = (D.seg a b).restrict (Iic t) := by
  have o := h.closedLaw.lo_opt t
  have l := h.pre o.1
  have r := h.post o.1
  obtain ⟨hl,hr⟩ := (l.opt_iff r).mp o
  refine SLaw.unique_split ?_ hl hr (SLaw.lower_restrict_Ioi ..)
    (SLaw.upper_restrict_Iic ..) ?_
  · rw [← l.add r o, ← compl_Ioi, SLaw.restrict_add_compl _ measurableSet_Ioi]
  · rw [l.mass, SLaw.mass_restrict, h.Ioi]

lemma FullOn.split_lo (h : D.FullOn u) (t) :
    D.seg ⊥ (D.lo t) = D.slope.restrict (Set.Ioi t) ∧
    D.seg (D.lo t) u = D.slope.restrict (Iic t) := by
  rw [← h.seg, ← h.onSeg.lo]
  exact h.whole.split_lo t

omit [IicComplete L] in
lemma FullOn.split_mid (h : D.FullOn u) (ob : D.Opt s b) (oa : D.Opt t a) (ab : a ≤ b)
    {A B : Set ℝ} (ea : D.seg ⊥ a = D.slope.restrict A)
    (eb : D.seg ⊥ b = D.slope.restrict B) (m : MeasurableSet A) (sub : A ⊆ B) :
    D.seg a b = D.slope.restrict (B \ A) := by
  have e := (h.left oa.1).add_of_opt (h.segment oa.1 ob.1 ab) oa
  rw [ea, eb] at e
  have f : D.slope.restrict A + D.slope.restrict (B \ A) = D.slope.restrict B := by
    apply SLaw.ext
    simp only [SLaw.μ_add, SLaw.μ_restrict]
    have w := Measure.restrict_add_restrict_compl (μ := D.slope.μ.restrict B) m
    rwa [Measure.restrict_restrict m, Measure.restrict_restrict m.compl,
      inter_eq_self_of_subset_left sub, inter_comm _ B, ← sdiff_eq] at w
  refine SLaw.call_ext fun r => ?_
  simpa using congrArg (·.call r) (e.symm.trans f.symm)

namespace FullOn
variable (h : D.FullOn u)
include h

lemma split_Ico (st : s ≤ t) :
    D.seg (D.hi t) (D.hi s) = D.slope.restrict (Ico s t) := by
  rw [← Ici_sdiff_Ici]
  exact h.split_mid (h.hi_opt _) (h.hi_opt _) (h.antitone_hi st)
    (h.split_hi _).1 (h.split_hi _).1 measurableSet_Ici (Ici_subset_Ici.mpr st)

lemma split_Ioo (st : s < t) :
    D.seg (D.hi t) (D.lo s) = D.slope.restrict (Ioo s t) := by
  rw [← Ioi_sdiff_Ici]
  exact h.split_mid (h.lo_opt _) (h.hi_opt _) (h.lo_hi st)
    (h.split_hi _).1 (h.split_lo _).1 measurableSet_Ici (fun _ k => st.trans_le k)

lemma split_Icc (st : s ≤ t) :
    D.seg (D.lo t) (D.hi s) = D.slope.restrict (Icc s t) := by
  rw [← Ici_sdiff_Ioi]
  exact h.split_mid (h.hi_opt _) (h.lo_opt _) ((h.antitone_lo st).trans (h.lo_le_hi _))
    (h.split_lo _).1 (h.split_hi _).1 measurableSet_Ioi (fun _ k => st.trans (le_of_lt k))

lemma split_Ioc (st : s ≤ t) :
    D.seg (D.lo t) (D.lo s) = D.slope.restrict (Ioc s t) := by
  rw [← Ioi_sdiff_Ioi]
  exact h.split_mid (h.lo_opt _) (h.lo_opt _) (h.antitone_lo st)
    (h.split_lo _).1 (h.split_lo _).1 measurableSet_Ioi (Ioi_subset_Ioi st)

end FullOn
end OAI.NumberTheory.BSD.RADCOM.Deg
