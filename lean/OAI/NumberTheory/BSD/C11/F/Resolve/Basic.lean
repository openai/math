module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.Call
public import OAI.NumberTheory.BSD.Prob.Degree.Splits
public import OAI.NumberTheory.BSD.Prob.Label.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Basic calculus of score resolutions: splitting, calls on events,
strict and weak optimizer cuts without closedness. Also a constructor:
`Degree.EventDensity` records regularity and degree on events; to show
`Degree.Resolved` one then needs only call upper bounds.
-/

set_option autoImplicit false

public section

open Set Filter MeasureTheory OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

variable {α : Type*} [MeasurableSpace α]

section
variable {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}

lemma integrableCall (h : Integrable g μ) (t : ℝ) :
    Integrable (fun a => max (g a - t) 0) μ :=
  (h.sub (integrable_const t)).sup (integrable_const 0)

lemma integrablePut (h : Integrable g μ) (t : ℝ) :
    Integrable (fun a => max (t - g a) 0) μ :=
  ((integrable_const t).sub h).sup (integrable_const 0)
end

namespace Degree

variable {L : Type*} [RankLat L]

/-- An integrable density of event degrees. -/
structure EventDensity (D : Degree L) (x : Label L α) (g : α → ℝ) : Prop where
  integrable : Integrable g x.mass
  reg (s : Set α) : D.reg (x.ev s)
  d {s : Set α} (hs : MeasurableSet s) : D.d (x.ev s) = ∫ a in s, g a ∂x.mass

variable {D : Degree L} {x : Label L α} {g : α → ℝ}

lemma Resolved.density (h : D.Resolved x g) : D.EventDensity x g :=
  ⟨h.integrable, h.reg, h.d⟩

lemma EventDensity.of_meas (hi : Integrable g x.mass)
    (hr : ∀ s, MeasurableSet s → D.reg (x.ev s))
    (hd : ∀ s, MeasurableSet s → D.d (x.ev s) = ∫ a in s, g a ∂x.mass) :
    D.EventDensity x g :=
  ⟨hi, fun s => by
    rw [← x.ev_toMeasurable]
    exact hr _ (measurableSet_toMeasurable ..), fun hs => hd _ hs⟩

namespace EventDensity
variable (h : D.EventDensity x g)
include h

lemma d_ev (s : Set α) : D.d (x.ev s) = ∫ a in s, g a ∂x.mass := by
  rw [← x.ev_toMeasurable, h.d (measurableSet_toMeasurable ..),
    Measure.restrict_toMeasurable (measure_ne_top _ _)]

lemma d_top : D.d ⊤ = ∫ a, g a ∂x.mass := by simpa using h.d_ev univ

lemma splits : x.All D.Splits := by
  apply Label.all_of_meas
  intro s hs
  rw [splits_iff, x.yes_cell, x.no_cell hs]
  refine ⟨h.reg _, h.reg _, ?_⟩
  rw [h.d_ev, h.d_ev, h.d_top, integral_add_compl hs h.integrable]

lemma value (s : Set α) (t : ℝ) :
    D.d (x.ev s) - t * len (x.ev s) = ∫ a in s, g a - t ∂x.mass := by
  rw [h.d_ev, x.len_ev, integral_sub h.integrable.integrableOn (integrable_const t),
    setIntegral_const, smul_eq_mul, mul_comm]

private lemma value_threshold (s : Set α) {t : ℝ} {u : Set α}
    (hu : NullMeasurableSet u x.mass) (lt : ∀ a, t < g a → a ∈ u)
    (le : ∀ a ∈ u, t ≤ g a) :
    D.d (x.ev (s ∩ u)) - t * len (x.ev (s ∩ u)) =
      ∫ a in s, max (g a - t) 0 ∂x.mass := by
  have hu' : NullMeasurableSet u (x.mass.restrict s) :=
    hu.mono Measure.restrict_le_self
  rw [h.value, inter_comm, ← Measure.restrict_restrict₀ hu', ← integral_indicator₀ hu']
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a ∈ u
  · rw [indicator_of_mem ha, max_eq_left (sub_nonneg.mpr (le a ha))]
  · rw [indicator_of_notMem ha,
      max_eq_right (sub_nonpos.mpr (not_lt.mp (mt (lt a) ha)))]

lemma value_lt (s : Set α) (t : ℝ) :
    D.d (x.ev (s ∩ {a | t < g a})) - t * len (x.ev (s ∩ {a | t < g a})) =
      ∫ a in s, max (g a - t) 0 ∂x.mass :=
  h.value_threshold _ (nullMeasurableSet_lt aemeasurable_const h.integrable.aemeasurable)
    (fun _ => id) (fun a ha => le_of_lt (show t < g a from ha))

lemma value_le (s : Set α) (t : ℝ) :
    D.d (x.ev (s ∩ {a | t ≤ g a})) - t * len (x.ev (s ∩ {a | t ≤ g a})) =
      ∫ a in s, max (g a - t) 0 ∂x.mass :=
  h.value_threshold _ (nullMeasurableSet_le aemeasurable_const h.integrable.aemeasurable)
    (fun _ => le_of_lt) (fun _ => id)

lemma le_callOn (s : Set α) (t : ℝ) :
    (∫ a in s, max (g a - t) 0 ∂x.mass) ≤ D.callOn (x.ev s) t := by
  rw [← h.value_lt]
  exact D.le_callOn (h.reg _) (x.ev_mono inter_subset_left) _

lemma le_call (t : ℝ) :
    (∫ a, max (g a - t) 0 ∂x.mass) ≤ D.call t := by simpa using h.le_callOn univ t

/-- For resolution, call upper bounds suffice. -/
lemma resolved (hc : ∀ t, D.call t ≤ ∫ a, max (g a - t) 0 ∂x.mass) :
    D.Resolved x g :=
  ⟨h.integrable, h.reg, h.d, fun t => le_antisymm (hc t) (h.le_call t)⟩

end EventDensity

namespace Resolved
variable (h : D.Resolved x g)
include h

lemma congr {g' : α → ℝ} (he : g =ᵐ[x.mass] g') : D.Resolved x g' where
  integrable := h.integrable.congr he
  reg := h.reg
  d hs := (h.d hs).trans (integral_congr_ae (ae_restrict_of_ae he))
  call t := (h.call t).trans (integral_congr_ae (by
    filter_upwards [he] with a ha; rw [ha]))

lemma splits : x.All D.Splits := h.density.splits

lemma d_ev (s : Set α) : D.d (x.ev s) = ∫ a in s, g a ∂x.mass := h.density.d_ev s
lemma d_top : D.d ⊤ = ∫ a, g a ∂x.mass := h.density.d_top

lemma callOn (s : Set α) (t : ℝ) :
    D.callOn (x.ev s) t = ∫ a in s, max (g a - t) 0 ∂x.mass := by
  wlog hs : MeasurableSet s generalizing s
  · rw [← x.ev_toMeasurable s, this _ (measurableSet_toMeasurable ..),
      Measure.restrict_toMeasurable (measure_ne_top _ _)]
  apply le_antisymm _ (h.density.le_callOn _ _)
  have hc := (h.splits s).call_eq t
  rw [x.yes_cell, x.no_cell hs, h.call,
    ← integral_add_compl hs (integrableCall h.integrable t)] at hc
  linarith only [hc, h.density.le_callOn sᶜ t]

lemma putOn (s : Set α) (t : ℝ) :
    D.putOn (x.ev s) t = ∫ a in s, max (t - g a) 0 ∂x.mass := by
  rw [putOn_eq, sub_add, h.density.value, h.callOn,
    ← integral_sub (integrableCall h.integrable t).integrableOn
      (h.integrable.sub' (integrable_const t)).integrableOn]
  apply integral_congr_ae
  filter_upwards with a
  rw [← max_sub_sub_right, sub_self, zero_sub, neg_sub, max_comm]

lemma put (t : ℝ) : D.put t = ∫ a, max (t - g a) 0 ∂x.mass := by
  simpa using h.putOn univ t

/-! ## Optimizers and prefixes -/

lemma optOn_lt (s : Set α) (t : ℝ) :
    D.OptOn (x.ev s) t (x.ev (s ∩ {a | t < g a})) :=
  D.optOn_iff.mpr ⟨h.reg _, x.ev_mono inter_subset_left,
    (h.density.value_lt _ _).trans (h.callOn _ _).symm⟩

lemma optOn_le (s : Set α) (t : ℝ) :
    D.OptOn (x.ev s) t (x.ev (s ∩ {a | t ≤ g a})) :=
  D.optOn_iff.mpr ⟨h.reg _, x.ev_mono inter_subset_left,
    (h.density.value_le _ _).trans (h.callOn _ _).symm⟩

lemma opt_lt (t : ℝ) : D.Opt t (x.ev {a | t < g a}) := by simpa using h.optOn_lt univ t
lemma opt_le (t : ℝ) : D.Opt t (x.ev {a | t ≤ g a}) := by simpa using h.optOn_le univ t

lemma strictOn (s : Set α) (t : ℝ) :
    D.strictOn (x.ev s) t = x.ev (s ∩ {a | t < g a}) := by
  refine le_antisymm (h.optOn_lt s t).strictOn_le (le_sInf fun y (hy : D.OptOn _ _ _) => ?_)
  have he : {a | t < g a} = ⋃ q : {q : ℚ | t < q}, {a | q.val < g a} := by
    ext a; simp only [mem_iUnion, mem_ofPred]
    exact ⟨fun ha => let ⟨q,hq,k⟩ := exists_rat_btwn ha; ⟨⟨q,hq⟩,k⟩,
      fun ⟨q,hq⟩ => lt_trans q.property hq⟩
  rw [he, inter_iUnion, x.ev_iUnion]
  exact iSup_le fun q => (h.optOn_lt _ _).le hy q.property

lemma weakOn (s : Set α) (t : ℝ) :
    D.weakOn (x.ev s) t = x.ev (s ∩ {a | t ≤ g a}) := by
  refine le_antisymm (sSup_le fun y (hy : D.OptOn _ _ _) => ?_) (h.optOn_le s t).le_weakOn
  rw [x.ev_inter' (nullMeasurableSet_le aemeasurable_const h.integrable.aemeasurable)]
  apply le_inf hy.hi
  have he : {a | t ≤ g a} = ⋂ q : {q : ℚ | (q : ℝ) < t}, {a | q.val ≤ g a} := by
    ext a; simp only [mem_ofPred, mem_iInter]
    rw [← not_iff_not]; push Not
    constructor
    · exact fun ha => let ⟨q,k,hq⟩ := exists_rat_btwn ha; ⟨⟨q,hq⟩,k⟩
    · rintro ⟨q,hq⟩; exact hq.trans q.property
  rw [he, x.ev_iInter']
  · exact le_iInf fun q =>
      (hy.le (h.optOn_le s q.val) q.property).trans (x.ev_mono inter_subset_right)
  · exact fun _ => nullMeasurableSet_le aemeasurable_const h.integrable.aemeasurable

lemma strict (t : ℝ) : D.strict t = x.ev {a | t < g a} := by simpa using h.strictOn univ t
lemma weak (t : ℝ) : D.weak t = x.ev {a | t ≤ g a} := by simpa using h.weakOn univ t

end Resolved
end Degree
end OAI.NumberTheory.BSD
