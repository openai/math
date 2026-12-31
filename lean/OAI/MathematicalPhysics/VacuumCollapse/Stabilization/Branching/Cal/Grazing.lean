module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Flight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Linkage through the sheet

A graze after `k` echoes means the two labels match via a step between
sections with one displaced by `k` echoes. Around two beams, any such
link (even between mere angles close to these labels) forces `k` bounded:
otherwise it would take an angle away from both poles to another such
angle across infinite time. Then it passes to the limit.
-/

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching.Ultra.Extensions
open SmoothBranching
open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar Set Filter SmoothBranching.Ultra Smoke
open scoped Topology

variable [SiteCore] [HeaderFace] [RayAPI] {φ : Farm} {r : ℝ}

namespace Header

variable {s : Shell} (h : Header φ r s)
include h

lemma turn_comp (t : ℝ) (x : V 3) (u v : ℝ) :
    turn s u (turn s t x u) v = turn s t x v :=
  h.raw_fi.step_comp ..

lemma turn_shift (t : ℝ) (x : V 3) (u : ℝ) (k : ℤ) :
    turn s (t + k * s.P) x (u + k * s.P) = turn s t x u := by
  unfold turn
  rw [← h.raw_fi.shift_step, h.echo_sheet, h.echo_fi]

variable [HeaderPast]

private lemma trace_label (t₀ : ℝ) (e : Phase) (t u : ℝ) :
    turn s t (s.sheet.labelAt s.i t₀ e t) u = s.sheet.labelAt s.i t₀ e u := by
  simp only [labelAt, h.step_eq]
  exact h.turn_comp ..

lemma timing (a b : V 4 × V 3) (k : ℤ) (t : ℝ) :
    Grazes s a b k ↔
      s.sheet.labelAt s.i (a.1 0) (sp a.1, a.2) t =
      s.sheet.labelAt s.i (b.1 0) (sp b.1, b.2) (t + k * s.P) := by
  let P := fun t =>
    s.sheet.labelAt s.i (a.1 0) (sp a.1, a.2) t =
      s.sheet.labelAt s.i (b.1 0) (sp b.1, b.2) (t + k * s.P)
  have he (t u : ℝ) (hp : P t) : P u := by
    unfold P at *
    rw [← h.trace_label _ _ t u, hp, ← h.turn_shift _ _ _ k, h.trace_label]
  simpa only [Grazes, P, zero_add] using (⟨he 0 t, he t 0⟩ : P 0 ↔ P t)

variable [BeamAPI] [LabelAPI] {z w : V 4} {p q : V 3}

omit [RayAPI] [HeaderPast] in
lemma astral_unit (hp : Sight φ s z p) : rad (astral s z p) = 1 := by
  have v := h.beams.visionI hp
  rw [astral, ← v.label]
  exact (h.setting.labeling h.gentle).label_unit v.approaches

lemma linkage (hp : Sight φ s z p) (hq : Sight φ s w q) (k : ℤ) :
    Grazes s (z, p) (w, q) k ↔
      turn s (w 0) (astral s w q) (z 0 + k * s.P) = astral s z p := by
  rw [h.timing _ _ _ (z 0)]
  simp only [labelAt, h.step_eq, (h.beams.visionI hp).label, (h.beams.visionI hq).label]
  rw [h.raw_fi.step_self, ← astral, angle_eq (h.astral_unit hp)]
  exact eq_comm

end Header

variable {s : Hy Shell} {c ci : Hy Corr} {s₀ : Shell}
    {z₀ w₀ : V 4} {p₀ q₀ : V 3} {z w : Hy (V 4)} {p q : Hy (V 3)} {k : Hy ℤ}

namespace HeaderLimit

variable (h : HeaderLimit φ r s c ci s₀)
include h

lemma near_turn {t u : Hy ℝ} {t₀ u₀} (ht : Near (𝓝 t₀) t) (hp : Near (𝓝 p₀) p)
    (hr : rad p₀ = 1) (hu : Near (𝓝 u₀) u) :
    Near (𝓝 (turn s₀ t₀ p₀ u₀)) (turn s t p u) := by
  obtain ⟨_, -, hw⟩ := h.tracking.zero.window
  have hm := TracksWindow.mk hw (h.header.mono (·.raw_fi)) h.tracking.zero.tracks
  simpa [turn] using hm.stepTracks.near_step hr ht hp hu

omit [RayAPI] [HeaderFace]

lemma stationary {t : Hy ℝ} {t₀ u₀} (ht : Near (𝓝 t₀) t)
    (hu : Near (𝓝 u₀) (t + k * s.P)) : ∃ m : ℤ, Ev (k = m) := by
  have hn : Near (𝓝 ((u₀ - t₀) / s₀.P)) (Int.cast k) :=
    ((hu.tendsto.sub ht.tendsto).div_const s₀.P).congr' (h.echo_eq.mono fun e => by
      rw [e, add_sub_cancel_left, mul_div_cancel_right₀ _ h.seed.P_pos.ne'])
  obtain ⟨a, ha⟩ := exists_int_lt ((u₀ - t₀) / s₀.P)
  obtain ⟨b, hb⟩ := exists_int_gt ((u₀ - t₀) / s₀.P)
  have he : Ev (k ∈ Icc a b) :=
    ((hn.ev (le_mem_nhds ha)).and (hn.ev (ge_mem_nhds hb))).mono
      fun hh => ⟨Int.cast_le.mp hh.1, Int.cast_le.mp hh.2⟩
  obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_near he
  exact ⟨m, hm.ev (p := (· = m)) (by simp)⟩

lemma echo_const {m : ℤ} (hk : Ev (k = m)) : Ev (k * s.P = m * s₀.P) :=
  (hk.and h.echo_eq).mono fun he => by rw [he.1, he.2]

end HeaderLimit

omit [SiteCore] [HeaderFace] [RayAPI] in
private lemma middling {t : Hy ℝ} (ha : ¬ Near atBot t) (hb : ¬ Near atTop t) :
    ∃ t₀, Near (𝓝 t₀) t := by
  rw [Near, tendsto_atBot, not_forall] at ha
  rw [Near, tendsto_atTop, not_forall] at hb
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have he : Ev (t ∈ Icc a b) :=
    ((ev_not.mpr ha).and (ev_not.mpr hb)).mono fun h =>
      ⟨le_of_not_ge h.1, le_of_not_ge h.2⟩
  obtain ⟨t₀, -, ht⟩ := isCompact_Icc.exists_near he
  exact ⟨t₀, ht⟩

variable [BeamAPI] [LabelAPI] [HeaderPast]

namespace Flight

variable (f : Flight φ r s c ci s₀ z p z₀ p₀)
    (g : Flight φ r s c ci s₀ w q w₀ q₀)
include f g

lemma linked {x y : Hy (V 3)}
    (hx : Near (𝓝 (astral s₀ z₀ p₀)) x) (hy : Near (𝓝 (astral s₀ w₀ q₀)) y)
    (hr : Ev (rad y = 1))
    (hl : Ev (turn s (w 0) y (z 0 + k * s.P) = x)) :
    ∃ m : ℤ, Ev (k = m) ∧ Grazes s₀ (z₀, p₀) (w₀, q₀) m := by
  obtain ⟨u, hu⟩ : ∃ u, Near (𝓝 u) (z 0 + k * s.P - w 0) := by
    apply middling
    · intro hb
      have hn := f.tracking.backward hb hr (g.away_sink hy)
      apply f.away_src hx
      exact hn.tendsto.congr' ((f.header.and hl).mono fun ⟨m, e⟩ => by
        unfold turn at e
        rw [e, m.periodic_src.int_mul])
    · intro ht
      have hn := f.tracking.forward ht hr (g.away_src hy)
      apply f.away_sink hx
      exact hn.tendsto.congr' ((f.header.and hl).mono fun ⟨m, e⟩ => by
        unfold turn at e
        rw [e, m.periodic_sink.int_mul])
  obtain ⟨m, hm⟩ := f.stationary (time f.vertex) (u₀ := u + w₀ 0) (k := k)
    (by simpa [Near] using hu.tendsto.add (time g.vertex).tendsto)
  refine ⟨m, hm, (f.seed.linkage f.base g.base _).mpr ?_⟩
  have he : Near (𝓝 (m * s₀.P)) (k * s.P) :=
    tendsto_const_nhds.congr' ((f.echo_const hm).mono Eq.symm)
  exact tendsto_nhds_unique_of_eventuallyEq
    (f.near_turn (time g.vertex) hy (g.seed.astral_unit g.base)
      ((time f.vertex).tendsto.add he.tendsto)).tendsto hx.tendsto hl

variable [GentleTransferAPI]

lemma grazes (hg : Ev (Grazes s (z, p) (w, q) k)) :
    ∃ m : ℤ, Ev (k = m) ∧ Grazes s₀ (z₀, p₀) (w₀, q₀) m :=
  f.linked g f.tail.label g.tail.label
    ((g.header.and g.visible).mono fun m => m.1.astral_unit m.2)
    (((g.header.and hg).and (f.visible.and g.visible)).mono
      fun ⟨⟨m, hg⟩, hp, hq⟩ => (m.linkage hp hq _).mp hg)

end Flight

variable [GentleTransferAPI] [HeaderWeak]

lemma Header.star_field (h : Header φ r s₀) : Grazing φ s₀ where
  iff := h.timing
  self {a} {k} hb hg := by
    have all (n : ℕ) : Grazes s₀ a a (k * n) := by
      induction n with
      | zero => simpa using Grazes.refl s₀ a
      | succ n ih =>
        rw [Nat.cast_succ, mul_add, mul_one, Grazes, Int.cast_add, add_mul]
        exact Eq.trans ih ((h.timing ..).mp hg)
    obtain ⟨n, hn⟩ := exists_near (atTop : Filter ℕ)
    have f := (h.strongLimit h.coated.strong_const).flight hb tendsto_const_nhds
      tendsto_const_nhds (ev_const.mpr hb.sight)
    obtain ⟨m, hm, _⟩ := f.grazes f (k := k * n) (.of_forall (all n))
    by_contra hk
    have he : Ev (n ≤ m.natAbs) := hm.mono fun eq => by
      rw [← eq, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hk)
    exact ev_not.mp ((near_atTop.mp hn (m.natAbs + 1)).mono (Nat.not_le.mpr ·)) he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
