module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalPassage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI

/-!
# Domains, horizons and reception from signals

A development on an open past set M in P is given. We identify the domain
and horizon when escaping flashes illuminate the relative frontier, then
show that observers crossing there receive light from late flashes.

See "Which region is determined by the data?" and "Observers and the sky". Variant of domain identification:
rather than using explicit past generators to avoid the initial slice, we
use past compactness on the domain and illumination from an escaping family.
This works in both the cylindrical and the creased setting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
public section

open Set Filter
open scoped Topology

variable {N : Mfd 4} {g : Lor N} {M P A H B K : Set N} {σ : V 3 → N}
  {a : ℝ} {γ : ℝ → Tangent N}

lemma depend_mono [LimitAPI] (ho : IsOpen M) (h : M ⊆ P) :
    g.depend M A ⊆ g.depend P A := by
  intro x hx
  refine ⟨h hx.1, ?_⟩
  rintro p hp ⟨t, rfl⟩
  obtain ⟨f, hf, h0, -⟩ := hp.restrict_line h (fun _ hx => mem_nhdsWithin_of_mem_nhds
    (ho.mem_nhds hx)) hx.1
  obtain ⟨u, hu⟩ := hx.2 _ hf ⟨0, congrArg p h0⟩
  exact ⟨_, hu⟩

lemma Cauchy.subset_depend [LimitAPI] (hc : g.Cauchy M A) (ho : IsOpen M) (h : M ⊆ P) :
    M ⊆ g.depend P A :=
  fun _ hx => depend_mono ho h ⟨hx, fun _ hp _ => hc.meets hp⟩

lemma futureDepend_subset [LimitAPI] : g.futureDepend P A ⊆ g.depend P A := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rintro p hp ⟨t, rfl⟩
  obtain ⟨s, -, hs⟩ := hx.2 _ (hp.shift t).reverse.ray (by simp)
  exact ⟨_, hs⟩

lemma Acausal.futureDepend_eq [LimitAPI] (ha : g.Acausal P A)
    (hg : g.GoodOn P) (ho : IsOpen P) :
    g.futureDepend P A = g.depend P A ∩ g.future P A := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := hg.exists_line ho hx.1
    obtain ⟨t, ht, ha⟩ := hx.2 _ hp.reverse.ray (by simp)
    exact ⟨futureDepend_subset hx, _, ha, hp.causal (neg_nonpos.mpr ht)⟩
  · rintro ⟨hx, a, haA, hax⟩
    refine ⟨hx.1, ?_⟩
    rintro p hp rfl
    obtain ⟨q, hq, he⟩ := hg.exists_ray ho hx.1
    obtain ⟨r, hr, h₁, h₂⟩ := hq.glue hp he
    have hr0 := (h₁ self_mem_Ici).trans he
    obtain ⟨t, ht⟩ := hx.2 r hr ⟨_, hr0⟩
    rcases le_total t 0 with ht' | ht'
    · exact ⟨-t, neg_nonneg.mpr ht', (show r t = p (-t) from h₂ ht') ▸ ht⟩
    · have := ha haA ht hax (hr0 ▸ hr.causal ht')
      exact ⟨0, le_rfl, this ▸ haA⟩

/-- If the full domain is open and past, its whole relative frontier is the
future Cauchy horizon (for an acausal initial slice). -/
theorem Acausal.horizon_eq [PathTheory] [LimitAPI] (ha : g.Acausal P A)
    (hg : g.GoodOn P) (ho : IsOpen P)
    (hd : IsOpen (g.depend P A)) (hpast : g.PastSet P (g.depend P A)) :
    g.horizon P A = P ∩ frontier (g.depend P A) := by
  let D := g.depend P A
  have subset : A ∩ P ⊆ D := by
    rintro x ⟨hx, hp⟩
    refine ⟨hp, ?_⟩
    rintro p _ ⟨t, rfl⟩
    exact ⟨t, hx⟩
  have pst : g.chronPast P (D ∩ g.future P A) = D := by
    apply Set.Subset.antisymm
    · exact fun x ⟨_, hy, h⟩ => hpast (h.causal hg) hy.1
    intro x hx
    obtain ⟨p, hp, rfl, ht⟩ := hg.exists_timelike_line ho hx.1
    obtain ⟨t, ha⟩ := hx.2 p hp (mem_range_self 0)
    -- Find s in D to the future of x, also after meeting A.
    have h : ∃ s, 0 < s ∧ t ≤ s ∧ p s ∈ D := by
      rcases lt_or_ge 0 t with ht | ht
      · exact ⟨t, ht, le_rfl, subset ⟨ha, hp.mem t⟩⟩
      have ev : ∀ᶠ s in 𝓝[>] 0, p s ∈ D :=
        nhdsWithin_le_nhds (hp.continuous.continuousAt (hd.mem_nhds hx))
      obtain ⟨s, hs, hs'⟩ := (ev.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
      exact ⟨s, hs', ht.trans (le_of_lt hs'), hs⟩
    obtain ⟨s, hs, hts, hsD⟩ := h
    exact ⟨p s, ⟨hsD, _, ha, hp.causal hts⟩,
      ht.chron_of_lt (fun _ _ => hp.mem _) hs (subset_univ _)⟩
  rw [horizon, ha.futureDepend_eq hg ho, pst, hd.frontier_eq]
  apply Set.Subset.antisymm
  · exact fun x ⟨⟨hx, hxcl⟩, hnd⟩ => ⟨hx, closure_mono inter_subset_left hxcl, hnd⟩
  rintro x ⟨hx, hxcl, hnd⟩
  refine ⟨⟨hx, ?_⟩, hnd⟩
  obtain ⟨p, hp, rfl, ht⟩ := hg.exists_timelike_line ho hx
  have before {s} (hs : s < 0) : p s ∈ D := by
    have hc := ht.chron_of_lt (fun _ _ => hp.mem _) hs (subset_univ _)
    obtain ⟨_, hD, h⟩ := ((mem_closure_iff_frequently.mp hxcl).and_eventually
      (hc.eventually_right hg ho)).exists
    exact hpast (h.causal hg) hD
  obtain ⟨t, ha⟩ := (before neg_one_lt_zero).2 p hp (mem_range_self _)
  have ht : t < 0 :=
    lt_of_not_ge fun h => hnd (hpast (hp.causal h) (subset ⟨ha, hp.mem t⟩))
  refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ))
    ((hp.continuous.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact ⟨before hs.2, _, ha, hp.causal hs.1.le⟩

open scoped ContDiff
variable {k : ℕ∞ω}

lemma passage_of_depend [PathTheory] [LimitAPI]
    (vac : g.Vacuum k P) (strong : g.StronglyCausal P) (om : IsOpen M)
    (sub : M ⊆ P) (past : g.PastSet P M) (fr : P ∩ frontier M = H)
    (obs : g.ObserverExit P M H σ)
    (ac : g.Acausal P (range σ)) (dep : g.depend P (range σ) = M) :
    g.Passage k M σ P H := by
  subst M
  refine ⟨vac, strong, sub, past, fr, ?_, obs, ac, rfl,
    (ac.horizon_eq vac.toGoodOn vac.isOpen om past).trans fr⟩
  obtain ⟨_, _, hc⟩ := obs.typical.nonempty
  exact ⟨_, hc.atH⟩

/-! ## Restriction to smooth panels -/

variable {H' : Set N}

/-- Panels include all nearby frontier points. -/
lemma Panels.eventually (pan : g.Panels M H') (om : IsOpen M) {x} (hx : x ∈ H') :
    ∀ᶠ y in 𝓝 x, y ∈ frontier M → y ∈ H' := by
  obtain ⟨f, U, ho, hu, cd, e⟩ := pan x hx
  filter_upwards [ho.mem_nhds hu] with y hy hfr
  rw [om.frontier_eq] at hfr
  apply (e y hy).2.1.mpr
  refine le_antisymm ?_ (le_of_not_gt fun h => hfr.2 ((e y hy).1.mpr h))
  by_contra! hf
  have cont : ContinuousAt f y := cd.continuousOn.continuousAt (ho.mem_nhds hy)
  have pos : ∀ᶠ z in 𝓝 y, z ∈ U ∧ 0 < f z :=
    inter_mem (ho.mem_nhds hy) (cont (Ioi_mem_nhds hf))
  obtain ⟨z, hz, hu, hp⟩ := ((mem_closure_iff_frequently.mp hfr.1).and_eventually pos).exists
  exact hp.not_gt ((e z hu).1.mp hz)

/-- Take a smaller smooth extension through the retained panels, using that
the discarded part of the horizon is null. -/
theorem Passage.smooth_wide [PathTheory] [LimitAPI] [ObserverAPI]
    (p : g.Passage k M σ P H) (vac : g.Vacuum ∞ M) (ca : g.Cauchy M (range σ))
    (ctx : g.ObserverCtx P M σ) (sub : H' ⊆ H) (pan : g.Panels M H')
    (sm : ∀ x ∈ H', ∃ U : Set N, x ∈ U ∧ g.Regular ∞ U)
    (null : N.Null 3 (H \ H')) :
    ∃ S ⊆ P, g.Passage ∞ M σ S H' ∧ S ∩ H = H' ∧
      ∀ K, IsPreconnected K → (K ∩ H').Nonempty → K ⊆ P → K ∩ H ⊆ H' →
        (∀ x ∈ K, ∃ U : Set N, x ∈ U ∧ g.Regular ∞ U) → K ⊆ S := by
  have hf := p.frontier_eq
  subst H

  -- Open smooth locus away from discarded points
  let W := {x ∈ P | (x ∈ frontier M → x ∈ H') ∧ ∃ U : Set N, x ∈ U ∧ g.Regular ∞ U}
  have o : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, fr, U, hu, hr⟩
    have ev : ∀ᶠ y in 𝓝 x, y ∈ frontier M → y ∈ H' := by
      by_cases h : x ∈ frontier M
      · exact pan.eventually vac.isOpen (fr h)
      exact (isClosed_frontier.isOpen_compl.eventually_mem h).mono fun _ hy hy' => (hy hy').elim
    filter_upwards [p.vacuum.isOpen.mem_nhds hx, ev, hr.isOpen.mem_nhds hu] with y hy h hyu
    exact ⟨hy, h, U, hyu, hr⟩
  have inc : M ∪ H' ⊆ W :=
    union_subset (fun _ hx => ⟨p.subset hx, by
      rw [vac.isOpen.frontier_eq]; exact fun h => (h.2 hx).elim, M, hx, vac.toRegular⟩)
      (fun _ hx => ⟨(sub hx).1, fun _ => hx, sm _ hx⟩)
  -- Component containing M
  obtain ⟨x, hx⟩ := vac.nonempty
  let S := connectedComponentIn W x
  have con : IsPreconnected (M ∪ H') :=
    vac.connected.isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (fun _ hy => (sub hy).2.1))
  have ⟨ms, hs⟩ := union_subset_iff.mp (con.subset_connectedComponentIn (Or.inl hx) inc)
  have os : IsOpen S := o.connectedComponentIn
  have sw : S ⊆ W := connectedComponentIn_subset _ _
  have sp : S ⊆ P := fun _ hy => (sw hy).1
  have fr : S ∩ frontier M = H' :=
    Subset.antisymm (fun _ hy => (sw hy.1).2.1 hy.2) (fun _ hy => ⟨hs hy, (sub hy).2⟩)
  have retain : S ∩ (P ∩ frontier M) = H' := by
    rw [← inter_assoc, inter_eq_left.mpr sp, fr]

  -- Restrict
  have smooth : g.Vacuum ∞ S :=
    { toRegular := regular_of_locally vac.reg₂ os fun _ hy => (sw hy).2.2
      ricci := fun _ hy => p.vacuum.ricci _ (sp hy)
      connected := ⟨⟨x, ms hx⟩, isPreconnected_connectedComponentIn⟩ }
  have obs := p.observers.restrict ctx p.past os ms sp sub hs (fun _ hy => by
    rw [← retain]
    exact inter_mem (nhdsWithin_le_nhds (os.mem_nhds (hs hy))) self_mem_nhdsWithin) null
  have dep : g.depend S (range σ) = M :=
    Subset.antisymm ((depend_mono os sp).trans p.depend_eq.subset)
      (ca.subset_depend vac.isOpen ms)
  refine ⟨S, sp, passage_of_depend smooth (p.strong.mono sp) vac.isOpen ms
    (p.past.mono sp) fr obs (p.acausal.mono sp) dep, retain, ?_⟩
  rintro K hK ⟨y, hy, hy'⟩ kp kf km
  rw [show S = connectedComponentIn W y from connectedComponentIn_eq (hs hy')]
  exact hK.subset_connectedComponentIn hy fun _ hz =>
    ⟨kp hz, fun h => kf ⟨hz, kp hz, h⟩, km _ hz⟩

theorem Passage.smooth [PathTheory] [LimitAPI] [ObserverAPI]
    (p : g.Passage k M σ P H) (vac : g.Vacuum ∞ M) (ca : g.Cauchy M (range σ))
    (ctx : g.ObserverCtx P M σ) (sub : H' ⊆ H) (pan : g.Panels M H')
    (sm : ∀ x ∈ H', ∃ U : Set N, x ∈ U ∧ g.Regular ∞ U)
    (null : N.Null 3 (H \ H')) :
    ∃ S ⊆ P, g.Passage ∞ M σ S H' ∧ S ∩ H = H' := by
  obtain ⟨S, sp, pass, retain, -⟩ := p.smooth_wide vac ca ctx sub pan sm null
  exact ⟨S, sp, pass, retain⟩

/-! ## Signals -/

/-- Development on an open past set. -/
structure PastDev (g : Lor N) (P M A : Set N) : Prop where
  good : g.GoodOn P
  op : IsOpen P
  om : IsOpen M
  sub : M ⊆ P
  past : g.PastSet P M
  cauchy : g.Cauchy M A

lemma PastDev.acausal (d : g.PastDev P M A) : g.Acausal P A :=
  fun _ hx _ hy _ h k => d.cauchy.acausal hx hy
    (d.past.causal h (d.past k (d.cauchy.subset hy)))
    (d.past.causal k (d.cauchy.subset hy))

section
variable [PathTheory] [LimitAPI]

/-- A late signal cannot reach a fixed compact within the domain:
the truncated past of the compact is itself compact. -/
lemma Signal.late_not_causal (s : g.Signal M σ P H B a γ)
    (d : g.PastDev P M (range σ)) (hc : IsCompact K) (hk : K ⊆ g.depend P (range σ)) :
    ∀ᶠ t in 𝓝[<] 0, ∀ y ∈ K, ¬ g.Causal P (γ t).base y := by
  have edge : g.past P (range σ) ⊆ range σ ∪ g.chronPast P (range σ) := by
    rintro x ⟨y, hy, h⟩
    have mem : x ∈ g.past M (range σ) :=
      ⟨y, hy, d.past.causal h (d.cauchy.subset hy)⟩
    rw [d.cauchy.past_eq_union (d.good.mono d.sub) d.om] at mem
    rcases mem with m | ⟨_, hz, h⟩
    · exact .inl m
    · exact .inr ⟨_, hz, h.mono d.sub⟩
  have cap := d.acausal.isCompact_pastDiff d.good d.op edge hc (fun _ h => (hk h).1)
    (fun _ hp h => (hk h).2 _ hp (mem_range_self _))
  filter_upwards [s.escape _ cap (fun _ h => .inl (past_subset h.1)), s.late] with t h ht
  obtain ⟨_, hx, hc⟩ := ht
  intro y hy hxy
  exact h ⟨⟨_, hy, hxy⟩, d.acausal.not_mem_chronPast d.good
    ⟨_, hx, (hc.mono d.sub).causal d.good⟩⟩

/-- If the signals reach the relative frontier, the domain is exactly M. -/
theorem Signal.depend_eq (s : g.Signal M σ P H B a γ)
    (d : g.PastDev P M (range σ)) (fr : P ∩ frontier M = H) (ha : a < 0) :
    g.depend P (range σ) = M := by
  subst H
  refine Subset.antisymm ?_ (d.cauchy.subset_depend d.om d.sub)
  intro x hx
  by_contra hnm
  obtain ⟨p, hp, rfl⟩ := d.good.exists_line d.op hx.1
  obtain ⟨u, hu⟩ := hx.2 p hp (mem_range_self _)
  have hm := d.cauchy.subset hu
  rcases le_total 0 u with h | h
  · exact hnm (d.past (hp.causal h) hm)
  obtain ⟨y, hy, -, hc⟩ := (hp.causal h).exit d.om hm hnm
  have late := s.late_not_causal d isCompact_singleton (singleton_subset_iff.mpr hx)
  obtain ⟨t, hn, ht⟩ := (late.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha))).exists
  exact hn _ rfl (((s.reach t ht y ⟨hc.left_mem, hy⟩).causal d.good).trans hc)

end

/-! ## Reception -/

variable [PathTheory] [NormalAPI] {T : ℝ}

/-- If a continuous receiver can be reached but not at its initial point,
and never meets the emission point, first reception is by light. -/
lemma GH.first_light (gh : g.GH M) (r : g.Regular 2 M) {x : N} {y : ℝ → N}
    (yc : ContinuousOn y (Ico 0 T)) (ym : MapsTo y (Ico 0 T) M)
    (reached : ∃ v ∈ Ico 0 T, g.Causal M x (y v))
    (initial : ¬ g.Causal M x (y 0)) (avoid : x ∉ y '' Ico 0 T) :
    ∃ u, IsLeast {v ∈ Ico 0 T | g.Causal M x (y v)} u ∧ g.Light M x (y u) := by
  let V := {v ∈ Ico 0 T | g.Causal M x (y v)}
  have ne : V.Nonempty := reached
  have lb : ∀ v ∈ V, 0 ≤ v := fun _ h => h.1.1
  have bd : BddBelow V := ⟨0, fun _ h => lb _ h⟩
  let u := sInf V
  obtain ⟨v, hv⟩ := reached
  have hu : u ∈ Ico 0 T :=
    ⟨le_csInf ne lb, lt_of_le_of_lt (csInf_le bd hv) hv.1.2⟩
  have : (𝓝[V] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure ne bd)
  have lim : Tendsto y (𝓝[V] u) (𝓝 (y u)) := (yc u hu).mono fun _ h => h.1
  have hc := gh.causal_of_tendsto hv.2.left_mem (ym hu) tendsto_const_nhds lim
    (eventually_mem_nhdsWithin.mono fun _ h => h.2)
  refine ⟨u, ⟨⟨hu, hc⟩, fun _ h => csInf_le bd h⟩, ?_⟩
  have nchron : ¬ g.Chron M x (y u) := by
    intro h
    have pos : 0 < u := lt_of_le_of_ne hu.1 fun he => initial (he.symm ▸ hc)
    have tend := (yc.continuousAt (Ico_mem_nhds pos hu.2)).tendsto.mono_left
      (show 𝓝[<] u ≤ _ from nhdsWithin_le_nhds)
    obtain ⟨t, hc, ht⟩ := ((tend.eventually (h.eventually_right r.toGoodOn r.isOpen)).and
      (eventually_mem_set.mpr (Ico_mem_nhdsLT pos))).exists
    exact (not_le_of_gt ht.2) (csInf_le bd ⟨⟨ht.1, ht.2.trans hu.2⟩, hc.causal r.toGoodOn⟩)
  obtain ⟨_, hne, hv, hnull, hl, he⟩ := r.exists_null hc nchron fun he => avoid ⟨u, hu, he.symm⟩
  exact ⟨_, 1, rfl, hne, hv, hnull, zero_lt_one, hl, he⟩

variable [LimitAPI]

/-- Observers crossing through H receive light from late flashes. -/
theorem Signal.receives [GeoCore] [ObserverAPI] (s : g.Signal M σ P H B a γ)
    (d : g.PastDev P M (range σ)) (ha : a < 0) (ctx : g.ObserverCtx P M σ)
    {l : Initial} (cross : g.Cross P M H σ l T) :
    g.Receives M σ γ l T := by
  let y := g.pos M (g.launch σ l)
  let z := g.pos P (g.launch σ l)
  have zl : Icc 0 T ⊆ g.life P (g.launch σ l) :=
    fun _ hu => cross.lives.of_mem (by rwa [uIcc_of_le cross.pos.le])
  have zm : MapsTo z (Icc 0 T) P := mapsTo_pos.mono_left zl
  have zc : ContinuousOn z (Icc 0 T) :=
    fun _ hu => (Lives.cdAt_path (zl hu) (k := 1) ctx.regular le_rfl
      (by decide)).continuousAt.continuousWithinAt
  have yl (v) (hv : v ∈ Ico 0 T) := (cross.lives_iff ctx hv.1).mpr hv.2
  have ym : MapsTo y (Ico 0 T) M := fun _ hu => mapsTo_pos (yl _ hu)
  have eq : EqOn z y (Ico 0 T) := fun _ hu => (yl _ hu).pos_mono ctx.regular d.sub
  have yc := (zc.mono Ico_subset_Icc_self).congr eq.symm
  have tend : Tendsto y (𝓝[<] T) (𝓝 (z T)) := by
    have ev := Ico_mem_nhdsLT cross.pos
    refine Tendsto.congr' (eq.eventuallyEq_of_mem ev)
      ((zc T (right_mem_Icc.mpr cross.pos.le)).tendsto.mono_left (nhdsWithin_le_of_mem ?_))
    exact mem_of_superset ev Ico_subset_Icc_self

  refine ⟨yl, fun v hv => ?_⟩
  have sub := (Icc_subset_Ico_iff hv.1).mpr ⟨le_rfl, hv.2⟩
  have late := s.late_not_causal d (isCompact_Icc.image_of_continuousOn (yc.mono sub))
    ((ym.mono_left sub).image_subset.trans (d.cauchy.subset_depend d.om d.sub))
  have escape := s.escape _ (isCompact_Icc.image_of_continuousOn zc)
    (zm.image_subset.trans subset_union_left)
  filter_upwards [Ioo_mem_nhdsLT ha, late, escape] with t ht n e

  have gh := d.cauchy.gh (d.good.mono d.sub) d.om
  have rc : ∃ u ∈ Ico 0 T, g.Causal M (γ t).base (y u) := by
    have h := s.reach t ht (z T) cross.atH
    obtain ⟨u, h, hu⟩ := ((tend.eventually (h.eventually_right d.good d.op)).and
      (eventually_mem_set.mpr (Ico_mem_nhdsLT cross.pos))).exists
    exact ⟨u, hu, d.past.causal (h.causal d.good) (ym hu)⟩
  have early {u} (hu : u ∈ Icc 0 v) (hc : g.Causal M (γ t).base (y u)) : False :=
    n _ ⟨u, hu, rfl⟩ (hc.mono d.sub)
  have avoid : (γ t).base ∉ y '' Ico 0 T :=
    fun ⟨u, hu, h⟩ => e ⟨u, Ico_subset_Icc_self hu, (eq hu).trans h⟩
  obtain ⟨u, least, light⟩ := gh.first_light (ctx.regular.mono d.om d.sub) yc ym rc
    (early ⟨le_rfl, hv.1⟩) avoid
  exact ⟨u, lt_of_not_ge (fun h => early ⟨least.1.1.1, h⟩ least.1.2), least, light⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
