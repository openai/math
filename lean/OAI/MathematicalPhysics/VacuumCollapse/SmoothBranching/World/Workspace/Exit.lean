module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre.Pre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing

/-!
# The Cauchy property of pre, and escapes

Path part of An1.1 and Ii3.1 in the common sharp-cut workspace.
We use `Past` up through Σ, then chambers I and E, then `Upper`
(including Scri). Given the sweep hypotheses in the two end pieces,
the strict one-way crossings, and the temporal chamber coordinates,
there is only the tip alternative besides regular arrivals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace

set_option autoImplicit false
public section

open Filter Set
open scoped Topology

variable [Lor.PathTheory] [Lor.LimitAPI] {w : Workspace}

/-! ## Future endpoints -/

theorem Frame.exit (hw : w.Frame)
    {s : Set ℝ} (hs : s.OrdConnected) (hne : s.Nonempty)
    {p : ℝ → w.N} (hc : w.h.CausalOn p s) (hm : MapsTo p s w.W) :
    (∃ x ∈ w.W, Tendsto p (upperEnd s) (𝓝 x)) ∨ w.Tip p (upperEnd s) := by
  refine or_iff_not_imp_left.mpr ?_
  intro h
  push Not at h
  -- Assuming no limit, we cannot visit a compact set frequently.
  have escapes {K : Set w.N} (hK : IsCompact K) (hKW : K ⊆ w.W) :
      ∀ᶠ t in upperEnd s, p t ∉ K := by
    refine not_frequently.mp fun hfreq => ?_
    obtain ⟨x, hx, hlim⟩ := hw.strong.tendsto_upper hc hs hm hK hKW hfreq
    exact h x (hKW hx) hlim
  have later {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :=
    hc.causal_of_le hm hab (hs.out ha hb)
  -- Cannot stay forever through Σ; cannot touch Upper (else the whole
  -- tail lies there).
  have leave : ∃ a ∈ s, p a ∉ w.Past := by
    by_contra! ha
    have hpast : MapsTo p s w.Past := fun t => ha t
    obtain ⟨a, ha⟩ := hne
    obtain ⟨f, hf, _⟩ := hc.reparam_ray hs hpast ha (fun x hx => h x hx.1)
    exact hw.past_noRay _ hf
  have low {a} (ha : a ∈ s) : p a ∉ w.Upper := by
    intro hx
    obtain ⟨f, hf, h0, _⟩ := hc.reparam_ray hs hm ha h
    apply hw.upper_noRay (p ∘ f)
    refine hf.mono w.upper_W (fun t ht => ?_)
    exact hw.upper (hf.causal le_rfl ht) (show p (f 0) ∈ w.Upper from h0.symm ▸ hx)
  -- Cannot touch E either: the increasing chamber time is bounded above by the fold time.
  have : (upperEnd s).NeBot := upperEnd_neBot hne
  have before {a} (ha : a ∈ s) : p a ∉ w.E := by
    intro hx
    have miss := escapes
      (hw.ebox.isCompact (K := Icc (w.t (p a)) 0) isCompact_Icc)
      (fun _ h => hw.e_W h.1)
    obtain ⟨b, ⟨hb, hab⟩, hm'⟩ := (((upperEnd_mem s).and (upperEnd_ge ha)).and miss).exists
    have hxy := later ha hb hab
    have hy := hw.future_E hxy hx (le_of_not_ge (fun h => low hb ⟨hm hb, h⟩))
    have hle := (hw.convex_E.causal hxy hx hy).temporal_le hw.temporal_t
    exact hm' ⟨hy, hle, hw.t_nonpos hy⟩
  -- Thus the tail in I, escaping to the tip.
  have tail : ∀ᶠ t in upperEnd s, p t ∈ w.I := by
    obtain ⟨a, ha, hx⟩ := leave
    filter_upwards [upperEnd_mem s, upperEnd_ge ha] with b hb hab
    rcases hw.cover (hm hb) with h | h | h | h
    · exact (hx (hw.past (later ha hb hab) h)).elim
    · exact h
    · exact (before hb h).elim
    · exact (low hb h).elim
  refine ⟨tail, tendsto_atTop.mpr (fun A => ?_)⟩
  have miss := escapes
    (hw.ibox.isCompact (K := Icc 0 A) isCompact_Icc)
    (fun _ h => hw.i_W h.1)
  filter_upwards [tail, miss] with b hb hm'
  exact le_of_not_ge fun h => hm' ⟨hb, hw.τ_nonneg hb, h⟩

namespace Pre

variable {B : Set w.N}

theorem exit_of_frame (hb : w.Pre B) (hw : w.Frame)
    {s : Set ℝ} (hs : s.OrdConnected) (hne : s.Nonempty)
    {p : ℝ → w.N} (hc : w.h.CausalOn p s) (hm : MapsTo p s B) :
    (∃ x ∈ w.D, Tendsto p (upperEnd s) (𝓝 x)) ∨ w.Tip p (upperEnd s) := by
  refine (hw.exit hs hne hc (hm.mono_right (hb.subset.trans hw.DW))).imp_left ?_
  rintro ⟨x, -, hlim⟩
  have := upperEnd_neBot hne
  exact ⟨x, hb.closure_subset (isClosed_closure.mem_of_tendsto hlim
    ((upperEnd_mem s).mono (fun _ ht => subset_closure (hm ht)))), hlim⟩

theorem exit (hb : w.Pre B) (hw : w.Good)
    {s : Set ℝ} (hs : s.OrdConnected) (hne : s.Nonempty)
    {p : ℝ → w.N} (hc : w.h.CausalOn p s) (hm : MapsTo p s B) :
    (∃ x ∈ w.D, Tendsto p (upperEnd s) (𝓝 x)) ∨ w.Tip p (upperEnd s) :=
  hb.exit_of_frame hw.toFrame hs hne hc hm

/-! ## Past paths and the Cauchy property -/

section

variable (hb : w.Pre B) (hw : w.Frame)
variable {M : Set w.N} (hMB : M ⊆ B) (hM : w.h.PastSet w.W M)
variable (hU : ∀ γ, w.h.reverse.Ray w.Upper γ → γ 0 ∉ M)

include hb hw hMB hM hU

theorem reaches_past_of_frame
    {p : ℝ → w.N} (hp : w.h.Line M p) :
    ∃ t, p t ∈ w.Past := by
  have sub : M ⊆ w.W := hMB.trans (hb.subset.trans hw.DW)
  have hm (t) : p t ∈ w.W := sub (hp.mem t)
  have causal {a b : ℝ} (hab : a ≤ b) := (hp.causal hab).mono sub
  -- Any regular limiting point at the lower end would be in M,
  -- since M is a past set.
  have no (x : w.N) (hx : x ∈ w.W) (hlim : Tendsto p atBot (𝓝 x)) : False := by
    have h := hp.causalOn.causal_lower ordConnected_univ (fun t _ => hm t)
      (mem_univ 0) (by rwa [lowerEnd_univ]) hx
    exact hp.past x (hM h (hp.mem 0)) hlim
  have escapes {K : Set w.N} (hK : IsCompact K) (hKW : K ⊆ w.W) :
      ∀ᶠ t in atBot, p t ∉ K := by
    refine not_frequently.mp fun hfreq => ?_
    obtain ⟨x, hx, hlim⟩ := hw.strong.tendsto_lower hp.causalOn ordConnected_univ
      (fun t _ => hm t) hK hKW (by rwa [lowerEnd_univ])
    rw [lowerEnd_univ] at hlim
    exact no x (hKW hx) hlim
  -- Must come from below Upper.
  have low : ∃ t, p t ∉ w.Upper := by
    by_contra! h
    apply hU (fun t => p (-t)) _ (hp.mem (-0))
    refine ⟨hp.reverse.ray.causalOn, fun _ _ => h _, ?_⟩
    intro x hx hlim
    rw [← Function.comp_def, ← tendsto_map'_iff, map_neg_atTop] at hlim
    exact no x hx.1 hlim
  -- Must come from before E, using the finite-past property.
  have low' : ∃ a, p a ∉ w.Upper ∧ p a ∉ w.E := by
    obtain ⟨b, hb'⟩ := low
    by_cases hy : p b ∈ w.E
    · obtain ⟨T, hT⟩ := hb.finite_E _ ⟨hMB (hp.mem b), hy⟩
      have miss := escapes
        (hw.ebox.isCompact (K := Icc T 0) isCompact_Icc)
        (fun _ h => hw.e_W h.1)
      obtain ⟨a, hab, ha⟩ := ((eventually_le_atBot b).and miss).exists
      refine ⟨a, fun hx => hb' (hw.upper (causal hab) hx), fun hx => ha ?_⟩
      exact ⟨hx, hT _ (hw.convex_E.causal (causal hab) hx hy), hw.t_nonpos hx⟩
    · exact ⟨_, hb', hy⟩
  -- Backwards through I we must reach Past, by chamber time.
  obtain ⟨b, hb', hb''⟩ := low'
  rcases hw.cover (hm b) with hy | hy | hy | hy
  · exact ⟨_, hy⟩
  · have miss := escapes
      (hw.ibox.isCompact (K := Icc 0 (w.τ (p b))) isCompact_Icc)
      (fun _ h => hw.i_W h.1)
    obtain ⟨a, hab, ha⟩ := ((eventually_le_atBot b).and miss).exists
    refine ⟨a, hm a, le_of_not_ge (fun h => ha ?_)⟩
    have hx := hw.past_I (causal hab) hy h
    have hle := (hw.convex_I.causal (causal hab) hx hy).temporal_le hw.temporal_τ
    exact ⟨hx, hw.τ_nonneg hx, hle⟩
  · exact (hb'' hy).elim
  · exact (hb' hy).elim

theorem cauchy_of_past (hsub : w.Past ⊆ M) : w.h.Cauchy M (range w.σ) := by
  have sub : M ⊆ w.W := hMB.trans (hb.subset.trans hw.DW)
  refine ⟨?_, ?_, ?_⟩
  · rw [hw.range_σ]
    exact fun _ hx => hsub ⟨hx.1, hx.2.le⟩
  · rw [hw.range_σ]
    intro a ha b hb x hax hxb
    have hx := hw.start_cut.past_nonpos (hxb.mono sub) hb.2.le
    exact hw.start_cut.eq (hax.mono sub) ha.2.ge hx
  · intro p hp
    obtain ⟨a, ha⟩ := hb.reaches_past_of_frame hw hMB hM hU hp
    have : ∃ t, p t ∉ w.Past := by
      by_contra! h
      exact hw.past_noRay _ (hp.ray.mono hsub (fun _ _ => h _))
    obtain ⟨b, hb'⟩ := this
    have hm (t) : p t ∈ w.W := sub (hp.mem t)
    have h : Continuous (w.start ∘ p) := hw.start_cut.continuousOn.comp_continuous hp.continuous hm
    obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value
      (mem_univ a) (mem_univ b) h.continuousOn
      (show (0 : ℝ) ∈ _ from ⟨ha.2, le_of_not_ge (fun h => hb' ⟨hm b, h⟩)⟩)
    rw [hw.range_σ]
    exact ⟨t, hm t, ht⟩

end

theorem reaches_past (hb : w.Pre B) (hw : w.Good)
    {p : ℝ → w.N} (hp : w.h.Line (B ∩ w.P) p) :
    ∃ t, p t ∈ w.Past :=
  hb.reaches_past_of_frame hw.toFrame inter_subset_left (hb.pastSet_M hw)
    (fun _ h h0 => hw.upper_reverse _ h h0.2) hp

/-- Cauchy for physical pre. -/
theorem cauchy (hb : w.Pre B) (hw : w.Good) : w.h.Cauchy (B ∩ w.P) (range w.σ) :=
  hb.cauchy_of_past hw.toFrame inter_subset_left (hb.pastSet_M hw)
    (fun _ h h0 => hw.upper_reverse _ h h0.2) (hb.past_M hw)

/-- Cauchy up to the conformal wall, assuming the stronger upper sweep. -/
theorem cauchy_of_frame (hb : w.Pre B) (hw : w.Frame)
    (hU : ∀ γ, ¬ w.h.reverse.Ray w.Upper γ) :
    w.h.Cauchy B (range w.σ) :=
  hb.cauchy_of_past hw Subset.rfl hb.pastSet (fun _ h _ => hU _ h) hb.past_subset

end Pre

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace
