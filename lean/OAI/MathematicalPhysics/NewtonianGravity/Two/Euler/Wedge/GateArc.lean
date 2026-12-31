module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Alternatives

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

open Set Filter Real
open scoped Topology

variable {m : Wedge} {D M F : Wall} {z : State} {s t q v u x y : ℝ}

/-! ## Basic gate operations -/

lemma Valid.direct_at (hz : m.Valid z) (D : Wall) (t : ℝ) :
    m.Direct D (m.flow z t) 0 ↔ m.Direct D z t := by
  rw [hz.direct_flow, add_zero]

lemma Valid.direct_before (hz : m.Valid z) (hst : s ≤ t)
    (hc : ∀ x ∈ Ioc s t, ¬ m.Contact D.other (m.flow z x)) :
    m.Direct D z s ↔ m.Direct D z t := by
  refine ⟨fun h => h.mono hst, fun h => tailSpec.direct hz h.escape (fun x hx => ?_)⟩
  rcases le_or_gt x t with hxt | hxt
  · exact hc x ⟨hx, hxt⟩
  · exact h.clear x hxt

lemma Mark.pos (ht : m.Mark D D z t) : 0 < t :=
  ht.nonneg.lt_of_ne (fun he => ht.zero_iff.mp he.symm rfl)

lemma Mark.unique (hs : m.Mark D M z s) (ht : m.Mark D M z t) :
    s = t := by
  by_cases h : M = D
  · subst M
    rcases lt_trichotomy s t with h | h | h
    · exact absurd (ht.gap s ⟨hs.pos, h⟩) hs.contact.not_interior
    · exact h
    · exact absurd (hs.gap t ⟨ht.pos, h⟩) ht.contact.not_interior
  · exact (hs.zero_iff.mpr h).trans (ht.zero_iff.mpr h).symm

lemma Mark.half_iff (ht : m.Mark D M (m.launch M q v) t) :
    m.HalfGate D M q v ↔ m.Direct D (m.launch M q v) t := by
  refine ⟨?_, fun hd => ⟨t, ht, hd⟩⟩
  rintro ⟨s, hs, hd⟩
  rwa [ht.unique hs]

lemma mark_zero (m : Wedge) (D : Wall) (q v : ℝ) :
    m.Mark D D.other (m.launch D.other q v) 0 :=
  ⟨le_rfl, iff_of_true rfl (by cases D <;> decide),
    by rw [flow_zero]; exact m.contact_launch ..,
    fun s hs => absurd hs.1 hs.2.asymm⟩

lemma Exits.no_other (he : m.Exits D z) (hm : m.Pos) (ht : 0 ≤ t) :
    ¬ m.Contact D.other (m.flow z t) :=
  fun hc => (hc.not_other_side hm).asymm (he.side ht)

lemma Exits.direct (he : m.Exits D z) (hz : m.Valid z) :
    m.Direct D z 0 :=
  tailSpec.direct hz he.hyper.escape (fun _ ht => he.no_other hz.pos ht.le)

lemma Climbs.interior (hc : m.Climbs D z) (ht : 0 < t) :
    m.Interior (m.flow z t) :=
  (hc.inbound ht).interior

lemma Climbs.direct (hc : m.Climbs D z) (hz : m.Valid z) (F : Wall) :
    m.Direct F z 0 :=
  tailSpec.direct hz (hc.toEuler.escape hz F) (fun _ ht => (hc.interior ht).not_contact _)

/-- Ends at E+, finally receding from D. -/
structure SaddleEnd (m : Wedge) (D : Wall) (z : State) : Prop where
  toEuler : m.ToEuler z 1
  sign : ∀ᶠ t in atTop, 0 < D.sgn * m.w (m.flow z t)

lemma Climbs.saddle (hc : m.Climbs D z) (hm : m.Pos) : m.SaddleEnd D z := by
  refine ⟨hc.toEuler, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h := (hc.inbound ht).heading_w hm
  rwa [w_rev, mul_neg, neg_lt_zero] at h

lemma SaddleEnd.of_flow (he : m.SaddleEnd D (m.flow z s)) (hz : m.Valid z) :
    m.SaddleEnd D z := by
  have h := he.toEuler.flow (hz.flow s) (-s)
  rw [hz.flow_neg] at h
  refine ⟨h, ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right _ (-s) tendsto_id).eventually he.sign]
    with t ht
  rw [hz.flow_sub s]
  exact ht

/-! ## Map to next contact -/

@[expose] def Next (m : Wedge) (D : Wall) (x y : ℝ) : Prop :=
  ∃ u, m.Leg D (-u) (-x) ∧ m.Leg D.other u y

lemma Next.realize (h : m.Next D x y) (hm : m.Pos) :
    ∃ t, m.Mark D D (m.launch D 0 x) t ∧
      m.flow (m.launch D 0 x) t = m.launch D.other 0 y := by
  obtain ⟨u, ho, hi⟩ := h
  obtain ⟨s, hs, hes, h1⟩ := ho.outbound hm hi.mem.2
  have hu := neg_lt.mp ho.mem.2
  obtain ⟨t, ht, het, h2⟩ := (hi.reaches hm hu).after (hm.valid_launch ..) hes
  refine ⟨t, ⟨(hs.trans ht).le, iff_of_false (hs.trans ht).ne' (not_not.mpr rfl),
    by rw [het]; exact m.contact_launch .., ?_⟩, het⟩
  intro r hr
  rcases lt_trichotomy r s with h | rfl | h
  · exact (h1 r ⟨hr.1, h⟩).interior
  · rw [hes]; exact hm.interior_cross ..
  · exact (h2 r ⟨h, hr.2⟩).interior

lemma Next.hyper (h : m.Next D x y) (hm : m.Pos) (hh : m.Hyper F (m.launch D.other 0 y)) :
    m.Hyper F (m.launch D 0 x) := by
  obtain ⟨t, _, he⟩ := h.realize hm
  rw [← (hm.valid_launch D 0 x).hyper_flow F t, he]
  exact hh

lemma Next.saddle (h : m.Next D x y) (hm : m.Pos)
    (hh : m.SaddleEnd F (m.launch D.other 0 y)) : m.SaddleEnd F (m.launch D 0 x) := by
  obtain ⟨t, _, he⟩ := h.realize hm
  rw [← he] at hh
  exact hh.of_flow (hm.valid_launch ..)

lemma Next.half_iff (h : m.Next D x y) (hm : m.Pos) :
    m.HalfGate D D 0 x ↔ m.HalfGate D D.other 0 y := by
  obtain ⟨t, ht, he⟩ := h.realize hm
  rw [ht.half_iff, (m.mark_zero D 0 y).half_iff, ← he,
    (hm.valid_launch D 0 x).direct_at]

variable (e : EjectionSpec)
include e

lemma Pos.next (hm : m.Pos) (hx : x ∈ Ico (m.tip D) (-m.tip D)) :
    ∃ y, m.Next D x y := by
  have hx' : x ∈ Ico (-1) (-m.tip D) := ⟨(hm.lt_tip e D).le.trans hx.1, hx.2⟩
  exact ⟨_, _, hm.leg_outp e (Ico_subset_Icc_self hx'),
    hm.leg_finite D.other (hm.outp_mem e hx')⟩

lemma Next.lt_iff (h : m.Next D x y) (hm : m.Pos) (h' : m.Next D u v) :
    x < u ↔ y < v := by
  obtain ⟨_, ho, hi⟩ := h
  obtain ⟨_, ho', hi'⟩ := h'
  rw [← neg_lt_neg_iff, ho'.lt_iff e hm ho, neg_lt_neg_iff, hi.lt_iff e hm hi']

lemma Next.le_iff (h : m.Next D x y) (hm : m.Pos) (h' : m.Next D u v) :
    x ≤ u ↔ y ≤ v := by
  rw [← not_lt, h'.lt_iff e hm h, not_lt]

lemma Next.ge_tip (h : m.Next D x y) (hm : m.Pos) : m.tip D.other ≤ y := by
  obtain ⟨_, _, hi⟩ := h
  exact hi.tip_le e hm

lemma Pos.direct_self (hm : m.Pos) (hx : m.tip D ≤ x) :
    m.Direct D (m.launch D 0 x) 0 ↔ -m.tip D ≤ x := by
  constructor
  · intro hd
    by_contra! hl
    obtain ⟨_, h⟩ := hm.next e ⟨hx, hl⟩
    obtain ⟨t, ht, _⟩ := h.realize hm
    exact hd.clear t ht.pos ht.contact
  · intro h
    rcases h.eq_or_lt with he | hl
    · rw [← he]
      exact (hm.climbs_tip e D).direct (hm.valid_launch ..) D
    · exact (hm.exits e hl).direct (hm.valid_launch ..)

lemma Next.marked_iff (h : m.Next D.other x y) (hm : m.Pos) :
    m.HalfGate D D.other 0 x ↔ -m.tip D ≤ y := by
  have hz := hm.valid_launch D.other 0 x
  have hy := h.ge_tip e hm
  obtain ⟨t, ht, he⟩ := h.realize hm
  rw [Wall.other_other] at hy he
  have hc (s) (hs : s ∈ Ioc 0 t) : ¬ m.Contact D.other (m.flow (m.launch D.other 0 x) s) := by
    rcases hs.2.lt_or_eq with h | rfl
    · exact (ht.gap s ⟨hs.1, h⟩).not_contact _
    · rw [he]
      exact (m.contact_launch D 0 y).not_other hm
  rw [(m.mark_zero D 0 x).half_iff, hz.direct_before ht.nonneg hc,
    ← hz.direct_at, he, hm.direct_self e hy]

/-! ## The one-mark window -/

/-- Window of forward velocities. -/
structure Window (m : Wedge) (D M : Wall) (L R : ℝ) : Prop where
  lt : L < R
  lower : m.tip M ≤ L
  upper : R ≤ -m.tip M
  half {v : ℝ} (hv : m.tip M ≤ v) : m.HalfGate D M 0 v ↔ v ∈ Icc L R
  left : m.SaddleEnd D (m.launch M 0 L)
  right : m.SaddleEnd D.other (m.launch M 0 R)
  hyper {v : ℝ} (hv : v ∈ Ioo L R) : m.Hyper D (m.launch M 0 v)

lemma Pos.lower_one (hm : m.Pos) (D : Wall) :
    -m.inp D.other (m.first D) ∈ Ioo (m.tip D.other) (-m.tip D.other) := by
  have hu := hm.first_mem e D
  have h := hm.leg_finite D.other hu
  exact ⟨lt_neg.mp ((h.threshold_lt e hm).mpr (hm.second_start e D)),
    neg_lt_neg ((hm.leg_tip e D.other).lt_right hm h hu.1)⟩

lemma Pos.next_lower_one (hm : m.Pos) (D : Wall) :
    m.Next D.other (-m.inp D.other (m.first D)) (-m.tip D) := by
  refine ⟨-m.first D, ?_, ?_⟩
  · rw [neg_neg, neg_neg]
    exact hm.leg_finite D.other (hm.first_mem e D)
  · rw [Wall.other_other]
    exact hm.leg_threshold e D

lemma Pos.window_one (hm : m.Pos) (D : Wall) :
    m.Window D D.other (-m.inp D.other (m.first D)) (-m.tip D.other) := by
  have hl := hm.lower_one e D
  have hn := hm.next_lower_one e D
  have hr := hm.climbs_tip e D.other
  refine ⟨hl.2, hl.1.le, le_rfl, ?_, hn.saddle hm ?_, hr.saddle hm, ?_⟩
  · intro v hv
    rcases lt_trichotomy v (-m.tip D.other) with h | rfl | h
    · obtain ⟨_, hv⟩ := hm.next e ⟨hv, h⟩
      rw [hv.marked_iff e hm, ← hn.le_iff e hm hv]
      exact ⟨fun hb => ⟨hb, h.le⟩, fun hb => hb.1⟩
    · rw [(m.mark_zero D _ _).half_iff]
      exact iff_of_true (hr.direct (hm.valid_launch ..) D) ⟨hl.2.le, le_rfl⟩
    · exact iff_of_false (fun hg => tailSpec.not_hyper_other
        (hm.valid_launch ..) hg.escape (hm.exits e h).hyper)
        (fun hb => h.not_ge hb.2)
  · rw [Wall.other_other]
    exact (hm.climbs_tip e D).saddle hm
  · intro v hv
    obtain ⟨_, hn'⟩ := hm.next e ⟨(hl.1.trans hv.1).le, hv.2⟩
    apply hn'.hyper hm
    rw [Wall.other_other]
    exact (hm.exits e ((hn.lt_iff e hm hn').mp hv.1)).hyper

lemma Pos.not_direct_other_tip (hm : m.Pos) (D : Wall) :
    ¬ m.Direct D (m.launch D.other 0 (m.tip D.other)) 0 := by
  rw [← (m.mark_zero D _ _).half_iff, (hm.window_one e D).half le_rfl]
  exact fun h => (hm.lower_one e D).1.not_ge h.1

/-! ## The two-mark window -/

lemma HalfGate.lt (hg : m.HalfGate D D 0 x) (hm : m.Pos) :
    x < -m.tip D := by
  obtain ⟨t, ht, _⟩ := hg
  rcases lt_trichotomy x (-m.tip D) with h | rfl | h
  · exact h
  · exact absurd ((hm.climbs_tip e D).interior ht.pos) ht.contact.not_interior
  · exact absurd ht.contact ((hm.exits e h).no_other hm ht.nonneg)

lemma Pos.window_two (hm : m.Pos) (hs : m.second D ≤ -m.first D) :
    m.Window D D (-m.inp D (m.second D)) (-m.inp D (m.first D.other)) := by
  have hl := hm.leg_finite D (hm.second_mem e D)
  have hu : m.first D.other < m.second D := by
    simpa only [Wall.other_other] using hm.cross_sum e D.other
  have hr := hm.leg_finite D (hm.first_mem e D.other)
  have hn : m.Next D (-m.inp D (m.second D)) (-m.inp D.other (m.first D)) := by
    refine ⟨-m.second D, ?_, ((hm.passage_second e D).legs e hm).2⟩
    rwa [neg_neg, neg_neg]
  have hn' := hm.next_lower_one e D.other
  have hb := hm.lower_one e D.other
  rw [Wall.other_other] at hn' hb
  have hw := hm.window_one e D
  have hlower := le_neg.mp ((hl.threshold_le e hm).mpr hs)
  refine ⟨neg_lt_neg (hr.lt_right hm hl hu), hlower, hb.2.le, ?_,
    hn.saddle hm hw.left, hn'.saddle hm hw.right, ?_⟩
  · intro v hv
    by_cases h : v < -m.tip D
    · obtain ⟨_, hn''⟩ := hm.next e ⟨hv, h⟩
      rw [hn''.half_iff hm, hw.half (hn''.ge_tip e hm), mem_Icc, mem_Icc,
        hn.le_iff e hm hn'', hn''.le_iff e hm hn']
    · exact iff_of_false (fun hg => h (hg.lt e hm))
        (fun hmem => h (hmem.2.trans_lt hb.2))
  · intro v hv
    obtain ⟨_, hn''⟩ := hm.next e ⟨hlower.trans hv.1.le, hv.2.trans hb.2⟩
    exact hn''.hyper hm (hw.hyper ⟨(hn.lt_iff e hm hn'').mp hv.1,
      (hn''.lt_iff e hm hn').mp hv.2⟩)

/-! ## Selecting a window -/

private lemma Pos.angle_test (hm : m.Pos) (hs : m.second D ≤ -m.first D)
    (ha : π < 5 * m.theta D + 2 * m.theta D.other) :
    0 < m.inp D (m.second D) := by
  have h := hm.leg_finite D (hm.second_mem e D)
  have hv : m.inp D (m.second D) ≤ 1 :=
    ((h.threshold_le e hm).mpr hs).trans (neg_lt.mp (hm.lt_tip e D)).le
  apply (advance_mono.lt_iff_lt ⟨by est, by est⟩
    ⟨h.mem.1.trans (h.lt hm).le, hv⟩).mp
  have h0 : advance 0 = π / 2 := by rw [advance, neg_zero, arccos_zero]
  est [h0, ha, (hm.first_bounds e D).1, (hm.passage_second e D).advance_gt hm,
    h.advance_gt hm hv]

private lemma Pos.window_positive (hm : m.Pos) (hs : 0 < m.secondSum)
    (hx : m.ExitTest D) :
    ∃ M L R, m.Window D M L R ∧ L < 0 ∧ 0 < R ∧ L ≠ -R := by
  by_cases h : 0 < m.first D + m.second D
  · obtain ⟨hi, ho⟩ := (hm.passage_second e D).legs e hm
    have hlo := ho.lt_right hm hi (by est [h])
    exact ⟨_, _, _, hm.window_one e D, by est [hlo],
      neg_pos.mpr (hm.tip_neg e _), by rw [neg_neg]; exact (hm.lower_one e D).1.ne'⟩
  · have h' := (hx.resolve_left h).1
    have hp := hm.passage_second e D.other
    rw [Wall.other_other] at hp
    obtain ⟨hi, ho⟩ := hp.legs e hm
    have hr := hi.lt_right hm ho (by est [h'])
    have hl := ho.lt_right hm (hm.leg_finite D (hm.second_mem e D))
      (by est [hs, m.secondSum_eq D])
    have hth : m.second D ≤ -m.first D := by est [h]
    exact ⟨_, _, _, hm.window_two e hth, by est [hr, hl], by est [hr], by est [hl]⟩

private lemma Pos.window_nonpos (hm : m.Pos) (hs : m.secondSum ≤ 0)
    (ha : π < 5 * m.theta D + 2 * m.theta D.other) :
    ∃ L R, m.Window D D L R ∧ L < 0 ∧ 0 < R ∧ (L = -R ↔ m.secondSum = 0) := by
  have hp := hm.passage_second e D.other
  rw [Wall.other_other] at hp
  have hr := (hp.legs e hm).2
  have hl := hm.leg_finite D (hm.second_mem e D)
  have hth := (hm.second_lt e hs D).le
  have hv := hm.angle_test e hth ha
  have hw := (hl.le_iff e hm hr).mpr (by est [hs, m.secondSum_eq D])
  refine ⟨_, _, hm.window_two e hth, neg_lt_zero.mpr hv, hv.trans_le hw, ?_⟩
  rw [m.secondSum_eq D, neg_inj]
  constructor
  · intro he
    have hk := (hr.le_iff e hm hl).mp he.ge
    est [hk, hs, m.secondSum_eq D]
  · exact fun he => hw.antisymm ((hr.le_iff e hm hl).mpr (by est [he]))

lemma Ordered.window (hm : m.Ordered) (mass : Checks.Mass.Spec) (delay : DelaySpec) :
    ∃ D M L R, m.Window D M L R ∧ L < 0 ∧ 0 < R ∧ (L = -R ↔ m.Exceptional) := by
  simp_rw [hm.exceptional_iff e mass delay]
  rcases le_or_gt m.secondSum 0 with hs | hs
  · exact ⟨.A, .A, hm.pos.window_nonpos e hs (hm.alternative_angle e mass delay hs)⟩
  · obtain ⟨_, hx⟩ := hm.exit_test e mass delay hs
    obtain ⟨_, _, _, hw, hl, hr, hn⟩ := hm.pos.window_positive e hs hx
    exact ⟨_, _, _, _, hw, hl, hr, iff_of_false hn hs.ne'⟩

/-! ## The arc -/

variable {L R : ℝ}

lemma Window.gate_iff (hw : m.Window D M L R) (hm : m.Pos) :
    m.Gate D M 0 v ↔ v ∈ Icc L R ∧ -v ∈ Icc L R := by
  constructor
  · have h {v} (hg : m.Gate D M 0 v) : v ∈ Icc L R := by
      apply (hw.half _).mp hg.forward
      by_contra! hn
      have ht := (hw.half (by est [hn, hm.tip_neg e M])).mp hg.backward
      est [ht.2, hn, hw.upper]
    exact fun hg => ⟨h hg, h hg.neg⟩
  · exact fun ⟨hp, hn⟩ => ⟨(hw.half (hw.lower.trans hp.1)).mpr hp,
      (hw.half (hw.lower.trans hn.1)).mpr hn⟩

lemma Window.approach (hw : m.Window D M L R) (hm : m.Pos) (delay : DelaySpec)
    (hl : L < 0) (hr : 0 < R) (h : v = L ∨ v = R) :
    ∃ d, m.Approach D (m.launch M 0 v) d := by
  rcases h with rfl | rfl
  · refine hw.left.toEuler.approach e (hm.running_launch M _) delay
      ((hm.lt_tip e M).trans_le hw.lower) ?_
    filter_upwards [hw.left.sign] with t ht
    rw [v_launch, mul_assoc]
    exact mul_neg_of_neg_of_pos hl ht
  · refine hw.right.toEuler.approach e (hm.running_launch M _) delay ?_ ?_
    · rw [v_launch]
      est [hr]
    · filter_upwards [hw.right.sign] with t ht
      rw [Wall.sgn_other, neg_mul, neg_pos] at ht
      rw [v_launch, mul_assoc]
      exact mul_neg_of_pos_of_neg hr ht

lemma Window.double (hw : m.Window D M L R) (hm : m.Pos)
    (hl : L < 0) (hr : 0 < R) (hg : m.Gate D M 0 v)
    (hf : ¬ m.Hyper D (m.launch M 0 v)) (hb : ¬ m.Hyper D (m.launch M 0 (-v))) :
    L = -R ∧ (v = R ∨ v = -R) := by
  have h {x} (hx : x ∈ Icc L R) (hn : ¬ m.Hyper D (m.launch M 0 x)) :
      x = L ∨ x = R := by
    by_contra! h
    exact hn (hw.hyper ⟨hx.1.lt_of_ne (Ne.symm h.1), hx.2.lt_of_ne h.2⟩)
  obtain ⟨hp, hn⟩ := (hw.gate_iff e hm).mp hg
  rcases h hp hf with hp | hp <;> rcases h hn hb with hn | hn
  · exfalso; est [hp, hn, hl]
  · exact ⟨by est [hp, hn], .inr (by est [hn])⟩
  · exact ⟨by est [hp, hn], .inl hp⟩
  · exfalso; est [hp, hn, hr]

theorem Ordered.arc (hm : m.Ordered) (mass : Checks.Mass.Spec) (delay : DelaySpec) :
    ∃ D M x d, m.GateArc D M x d := by
  obtain ⟨D, M, L, R, hw, hl, hr, hex⟩ := hm.window e mass delay
  obtain ⟨x, hx, hxa, hxb, hxo, hxe⟩ : ∃ x, (x = L ∨ x = R) ∧
      |x| ≤ -L ∧ |x| ≤ R ∧ (L ≠ -R → -x ∈ Ioo L R) ∧ (L = -R → x = R) := by
    rcases le_or_gt R (-L) with h | h
    · exact ⟨R, .inr rfl, by est [hr, h], by est [hr],
        fun hn => ⟨by est [hn, h], by est [hr]⟩, fun _ => rfl⟩
    · exact ⟨L, .inl rfl, by est [hl], by est [hl, h],
        fun _ => ⟨by est [hl], h⟩, fun he => by est [he, h]⟩
  obtain ⟨d, hd⟩ := hw.approach e hm.pos delay hl hr hx
  refine ⟨D, M, x, d, ?_, ?_, ?_, hd, ?_, ?_, ?_⟩
  · rcases hx with rfl | rfl
    · exact hl.ne
    · exact hr.ne'
  · intro v hv
    have ha := abs_le.mp (hv.trans hxa)
    have hb := abs_le.mp (hv.trans hxb)
    exact (hw.gate_iff e hm.pos).mpr ⟨⟨by est [ha.1], hb.2⟩,
      ⟨le_neg.mp ha.2, neg_le.mp hb.1⟩⟩
  · intro v hv
    have ha := abs_lt.mp (hv.trans_le hxa)
    have hb := abs_lt.mp (hv.trans_le hxb)
    exact hw.hyper ⟨by est [ha.1], hb.2⟩
  · exact fun hn => hw.hyper (hxo (mt hex.mp hn))
  · intro he
    have hsym := hex.mpr he
    have hx := hxe hsym
    obtain ⟨d', hd'⟩ := hw.approach e hm.pos delay hl hr (.inl (show -x = L by est [hx, hsym]))
    refine ⟨hx.symm ▸ hr, d', hd', ?_⟩
    rw [← rev_launch] at hd'
    exact hm.approach_sum e ((hm.exceptional_iff e mass delay).mp he) delay
      (hm.pos.running_launch M x) hd hd'
  · intro v hg hf hb
    obtain ⟨hs, hv⟩ := hw.double e hm.pos hl hr hg hf hb
    rw [hxe hs]
    exact ⟨hex.mp hs, hv⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
