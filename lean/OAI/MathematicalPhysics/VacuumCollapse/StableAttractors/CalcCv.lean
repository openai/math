module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Limits along the ultrafilter

`Cv x a` is an abbrev, so dot notation can use `Filter.Tendsto` operations;
as they need not return `Cv` syntactically, write e.g.
`Cv.mem_closed (h.fst_nhds.mul h.snd_nhds) ...`. `Ev` is definitionally
an eventual predicate; e.g., if `h : Cv x a` and `h' : Cv y b` for
`a < b` in `ℝ`, then `h.eventually_lt h' hab` gives `Ev (x < y)`.

-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {α β : Type*}

/-- A hyper point following an ordinary filter. `Cv` is this with
the target filter equal to the neighborhoods of an ordinary point. -/
abbrev Follows (x : ℋ α) (l : Filter α) : Prop := Tendsto @x curU l

theorem Follows.ev {l : Filter α} {x : ℋ α} (h : Follows x l) {p : α → Prop}
    (h' : ∀ᶠ y in l, p y) : Ev (p x) := h.eventually h'

theorem follows_n : Follows Cur.n atTop := tendsto_atTop.2 Ev.le_n

theorem exists_follows {l : Filter α} [l.IsCountablyGenerated] {p : α → Prop}
    (h : ∃ᶠ y in l, p y) : ∃ x : ℋ α, Follows x l ∧ Ev (p x) := by
  obtain ⟨s, hs, hp⟩ := exists_seq_forall_of_frequently h
  exact ⟨s Cur.n, hs.comp follows_n, Ev.all (hp Cur.n)⟩

theorem eventually_of_follows {l : Filter α} [l.IsCountablyGenerated] {p : α → Prop}
    (h : ∀ x : ℋ α, Follows x l → Ev (p x)) : ∀ᶠ y in l, p y := by
  by_contra! h'
  obtain ⟨x, hx, he⟩ := exists_follows h'
  exact Ev.not_iff.mp he (h x hx)

theorem tendsto_of_follows {l : Filter α} [l.IsCountablyGenerated] {r : Filter β} {f : α → β}
    (h : ∀ x : ℋ α, Follows x l → Follows (f x) r) : Tendsto f l r :=
  tendsto_def.mpr fun _ hs => eventually_of_follows fun _ hx => (h _ hx).ev hs

/-- Obtain uniform constants (or other monotone parameters) by
testing hyper points. -/
theorem uniform_of_follows [Preorder β]
    [IsCountablyGenerated (atTop : Filter β)] [NeBot (atTop : Filter β)]
    {l : Filter α} [l.IsCountablyGenerated] {p : β → α → Prop}
    (hp : Monotone p) (h : ∀ x : ℋ α, Follows x l → ∃ b : β, Ev (p b x)) :
    ∃ b, ∀ᶠ x in l, p b x := by
  have : ∀ᶠ z : β × α in atTop ×ˢ l, p z.1 z.2 := by
    apply eventually_of_follows
    intro z hz
    obtain ⟨b, hb⟩ := h _ hz.snd
    evt [hb, hz.fst.eventually (eventually_ge_atTop b)] with hb hb'
    exact hp hb' _ hb
  exact this.curry.exists

section Cv

variable [TopologicalSpace α] [TopologicalSpace β] {x y : ℋ α} {a : α}

theorem Cv.ev (h : Cv x a) {p : α → Prop} (hp : ∀ᶠ z in 𝓝 a, p z) : Ev (p x) :=
  h.eventually hp

theorem Cv.congr_ev (h : Cv x a) (he : Ev (x = y)) : Cv y a :=
  h.congr' he

theorem Cv.post (h : Cv x a) {f : α → β} (hf : ContinuousAt f a) : Cv (f x) (f a) :=
  hf.tendsto.comp h

theorem Cv.mem_closed (h : Cv x a) {s : Set α} (hs : IsClosed s)
    (hx : Ev (x ∈ s)) : a ∈ s :=
  hs.mem_of_tendsto h hx

theorem cv_const : Cv a a := tendsto_const_nhds

theorem exists_cv_mem {s : Set α} (hs : IsCompact s) (hx : Ev (x ∈ s)) :
    ∃ a ∈ s, Cv x a :=
  hs.ultrafilter_le_nhds' (curU.map @x) hx

theorem exists_cv [CompactSpace α] (x : ℋ α) : ∃ a, Cv x a :=
  ⟨_, (curU.map @x).le_nhds_lim⟩

end Cv

section Dom

variable {E : Type*} [SeminormedAddCommGroup E] {x : ℋ E}

theorem Gauge.Dom.exists_cv [ProperSpace E] (h : ordinary.Dom x 1) :
    ∃ a, Cv x a := by
  obtain ⟨c, hc⟩ := h
  have hx : Ev (x ∈ Metric.closedBall (0 : E) (c * |(1 : ℝ)|)) := by
    evt [hc]
    exact mem_closedBall_zero_iff.mpr hc
  obtain ⟨a, -, ha⟩ := exists_cv_mem (isCompact_closedBall ..) hx
  exact ⟨a, ha⟩

theorem Cv.dom {a : E} (h : Cv x a) : ordinary.Dom x 1 := by
  obtain ⟨c, hc⟩ := exists_gt ‖a‖
  refine ⟨c, h.norm.eventually (ge_mem_nhds ?_)⟩
  simpa only [abs_one, mul_one] using hc

theorem Gauge.Dom.cv_zero {y : ℋ ℝ} (h : ordinary.Dom x y)
    (hy : Cv y 0) : Cv x 0 := by
  obtain ⟨c, hc⟩ := h
  have hy' : Cv (c * |y|) 0 := by simpa only [abs_zero, mul_zero] using hy.abs.const_mul c
  exact squeeze_zero_norm' hc hy'

theorem cv_zero_iff : Cv x 0 ↔ ¬ordinary.Dom (1 : ℋ ℝ) ‖x‖ := by
  constructor
  · intro h hd
    have hx : Cv ‖x‖ 0 := by simpa only [norm_zero] using h.norm
    exact one_ne_zero (tendsto_nhds_unique cv_const (hd.cv_zero hx))
  · intro h
    rw [Cv, Metric.tendsto_nhds]
    intro ε hε
    change Ev (dist x 0 < ε)
    by_contra h'
    apply h
    refine ⟨ε⁻¹, ?_⟩
    evt [Ev.not_iff.mpr h'] with hx
    rw [norm_one, abs_norm, le_inv_mul_iff₀ hε, mul_one]
    exact le_of_not_gt (by rwa [← dist_zero_right])

end Dom

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
