module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryBuilderMoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.Thread.BoundaryFlowThread
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryRim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame

/-!
# Threading compact regions; recentering

We fit a single threading chart around the needed compact set,
by enlarging the latter using past/future shadows. This also lets
us reason about spanning slices as graphs against a temporal
flow, without needing a global flow. In particular, in a
reflecting Cauchy development, **any** spanning slice is Cauchy.
Cf. ADf3 through ADm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.Thread

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {M : Mfd 4} {g : Lor M} {W : Wall M} {U S E A C K : Set M}
  {B : Set (V 3)} {σ : V 3 → M} {τ : M → ℝ} {x : M}

/-! ## Half-strips -/

/-- A future compact set with bottom E. -/
structure Half (W : Wall M) (U E A : Set M) : Prop where
  compact : IsCompact A
  base : E ⊆ A
  sub : A ⊆ W.h.future U E
  down : ∀ x ∈ A \ E, W.Down A x

lemma Half.subset (a : Half W U E A) : A ⊆ U := a.sub.trans Lor.future_subset

lemma exists_half (wu : W.Open U) (gh : W.h.GH U)
    (op : ∀ x ∈ W.h.future U S \ S, W.h.future U S ∈ 𝓝[U] x)
    (hk : IsCompact K) (ku : K ⊆ U) (hc : IsCompact E)
    (es : E ⊆ S) (su : S ⊆ U) (cov : W.h.past U K ∩ S ⊆ E) :
    ∃ A, Half W U E A ∧ K ∩ W.h.future U S ⊆ A := by
  have eu := es.trans su
  have sub : W.h.future U S ∩ W.h.past U K ⊆ W.h.future U E := by
    rintro x ⟨⟨z, hz, h⟩, h'⟩
    exact ⟨z, cov ⟨h.mem_past h', hz⟩, h⟩
  refine ⟨(W.h.future U E ∩ W.h.past U K) ∪ E,
    ⟨(gh.diamond hc eu hk ku).union hc, subset_union_right,
      union_subset inter_subset_left (Lor.subset_future eu), ?_⟩, ?_⟩
  · rintro x ⟨hx, hn⟩
    obtain ⟨hf, hp⟩ := hx.resolve_right hn
    have hu := Lor.future_subset hf
    refine ⟨_, nhdsWithin_le_of_mem (wu.mem x hu) (op x
      ⟨Lor.future_mono es hf, fun h => hn (cov ⟨hp, h⟩)⟩), ?_⟩
    intro y hy
    have hp' := (hy.mono Lor.future_subset).mem_past hp
    exact .inl ⟨sub ⟨hy.left_mem, hp'⟩, hp'⟩
  · rintro x ⟨hx, hf⟩
    have hp := Lor.subset_past (g := W.h) ku hx
    exact .inl ⟨sub ⟨hf, hp⟩, hp⟩

/-! ## Clocks across a strip -/

lemma clock_side [Lor.PathTheory] (gh : g.GH U) (gd : g.GoodOn U)
    (hc : IsCompact E) (hs : E ⊆ U) (ha : g.Acausal U E)
    (zero : ∀ x ∈ E, τ x = 0)
    (hx : x ∈ E) (ht : g.TemporalAt τ x) :
    ∀ᶠ y in 𝓝 x, y ∈ g.future U E \ E → 0 < τ y := by
  obtain ⟨D, hd, h⟩ := gh.strong (hs hx) _
    (eventually_nhdsWithin_iff.mp (ht.eventually gd (hs hx)))
  have he : ∀ᶠ y in 𝓝 x, y ∉ g.future U (E \ interior D) := by
    refine not_frequently.mp fun hf => ?_
    obtain ⟨z, ⟨hz, hn⟩, h⟩ := gh.relClosed_future (hc.diff isOpen_interior)
      (sdiff_subset.trans hs) ⟨hs hx, mem_closure_iff_frequently.mpr hf⟩
    exact hn ((ha.eq hz hx h).symm ▸ mem_interior_iff_mem_nhds.mpr hd)
  filter_upwards [he, hd] with y hy hy' ⟨⟨z, hz, c⟩, hn⟩
  have hz' : z ∈ D :=
    interior_subset (by_contra fun hi => hy ⟨z, ⟨hz, hi⟩, c⟩)
  have c' : g.Causal {p ∈ U | g.TemporalAt τ p} z y :=
    c.restrict fun _ l r => ⟨l.right_mem, h hz' hy' l r l.right_mem⟩
  rw [← zero z hz]
  exact c'.temporal_lt (gd.mono fun _ hp => hp.1) (fun _ hp => hp.2)
    (fun he => hn (he ▸ hz))

lemma glue_two {t : M → ℝ} (ha : IsClosed A) (hc : IsClosed C)
    (he : ∀ x ∈ A ∩ C, τ =ᶠ[𝓝 x] t) :
    ∃ f, (∀ x ∈ A, f =ᶠ[𝓝 x] τ) ∧ ∀ x ∈ C, f =ᶠ[𝓝 x] t := by
  classical
  have hs : A ⊆ Cᶜ ∪ interior {x | τ x = t x} := fun _ hx =>
    or_iff_not_imp_left.mpr fun hy =>
      mem_interior_iff_mem_nhds.mpr (he _ ⟨hx, not_not.mp hy⟩)
  obtain ⟨D, ho, hs, hd⟩ :=
    normal_exists_closure_subset ha (hc.isOpen_compl.union isOpen_interior) hs
  refine ⟨fun x => if x ∈ D then τ x else t x,
    fun _ hx => (ho.eventually_mem (hs hx)).mono fun _ h => ite_eq_left h, fun x hx => ?_⟩
  by_cases h : x ∈ closure D
  · have he : τ =ᶠ[𝓝 x] t :=
      mem_interior_iff_mem_nhds.mp ((hd h).resolve_left (not_not.mpr hx))
    filter_upwards [he] with y hy
    simp [hy]
  · exact (not_frequently.mp (mt mem_closure_iff_frequently.mpr h)).mono fun _ h => ite_eq_right h

lemma cdNeg (hc : CdNear M line ∞ τ E) : CdNear M line ∞ (-τ) E := by
  obtain ⟨_, ho, hs, hd⟩ := hc
  exact ⟨_, ho, hs, hd.neg⟩

lemma Half.past [Lor.PathTheory] (c : Half W.reverse U E C) :
    C ⊆ W.h.past U E := by rw [← Lor.reverse_future]; exact c.sub

section
variable [Lor.PathTheory] [Lor.LimitAPI] [Lor.TemporalAPI]

lemma Half.clock (a : Half W U E A)
    (gh : W.h.GH U) (wall : W.Basic ∞ U)
    (hc : IsCompact E) (ha : W.h.Acausal U E)
    (ht : W.h.TemporalOn τ E) (cd : CdNear M line ∞ τ E) (zero : ∀ x ∈ E, τ x = 0) :
    ∃ f, W.h.TemporalOn f A ∧ CdNear M line ∞ f A ∧
      (∀ x ∈ E, f =ᶠ[𝓝 x] τ) ∧ ∀ x ∈ A \ E, 0 < f x := by
  obtain ⟨O, hs, reg⟩ := wall.regularNear
  have eu := a.base.trans a.subset
  have h := (wall.goodOn.mono (union_subset a.subset eu)).temporal_start
    a.compact hc (fun _ => (gh.strong.mono a.subset).not_ray a.compact)
    (by decide) le_rfl ⟨O, reg.isOpen, a.subset.trans hs, reg.reg⟩ ht cd zero
    (fun x hx => (clock_side gh wall.goodOn hc eu ha zero hx (ht x hx)).mono
      fun _ h hy => h ⟨a.sub hy.1, hy.2⟩)
  rwa [union_eq_self_of_subset_right a.base] at h

lemma clock (gh : W.h.GH U) (wall : W.Basic ∞ U)
    (hc : IsCompact E) (ha : W.h.Acausal U E)
    (a : Half W U E A) (c : Half W.reverse U E C)
    (ht : W.h.TemporalOn τ E) (cd : CdNear M line ∞ τ E) (zero : ∀ x ∈ E, τ x = 0) :
    ∃ f, W.h.TemporalOn f (A ∪ C) ∧ CdNear M line ∞ f (A ∪ C) ∧
      (∀ x ∈ E, f =ᶠ[𝓝 x] τ) ∧ (∀ x ∈ A \ E, 0 < f x) ∧ ∀ x ∈ C \ E, f x < 0 := by
  obtain ⟨u, t, d, e, pos⟩ := a.clock gh wall hc ha ht cd zero
  obtain ⟨v, t', d', e', pos'⟩ := c.clock gh.reverse wall.reverse hc ha.reverse ht.reverse
    (cdNeg cd) (fun x hx => by rw [Pi.neg_apply, zero x hx, neg_zero])
  have he : ∀ x ∈ A ∩ C, u =ᶠ[𝓝 x] -v := by
    intro x hx
    have hx := ha.mem_of_future_of_past (a.sub hx.1) (c.past hx.2)
    refine (e x hx).trans ?_
    simpa only [neg_neg] using (e' x hx).symm.neg
  obtain ⟨f, hu, hv⟩ := glue_two a.compact.isClosed c.compact.isClosed he
  have t'' : W.h.TemporalOn (-v) C := by rw [← W.h.reverse_reverse]; exact t'.reverse
  exact ⟨f, (fun x hx => hx.elim
      (fun h => temporal_congr (t x h) (hu x h))
      (fun h => temporal_congr (t'' x h) (hv x h))),
    cdNear_iff.mpr (fun _ hx =>
      hx.elim (d.congr hu).eventually ((cdNeg d').congr hv).eventually),
    fun x hx => (hu x (a.base hx)).trans (e x hx),
    fun x hx => by rw [(hu x hx.1).self_of_nhds]; exact pos x hx,
    fun x hx => by rw [(hv x hx.1).self_of_nhds]; exact neg_neg_of_pos (pos' x hx)⟩

lemma plate [ClockAPI] (gh : W.h.GH U) (wall : W.Dirichlet ∞ U)
    (bc : IsCompact B) (cd : CdNear (flat 3) M ∞ σ B) (inj : InjOn σ B)
    (space : ∀ z ∈ B, (W.h.first (flat 3) σ z).PosDef)
    (ha : W.h.Acausal U S) (es : σ '' B ⊆ S)
    (a : Half W U (σ '' B) A) (c : Half W.reverse U (σ '' B) C) :
    ∃ τ, Plate W ∞ U (A ∪ C) B σ τ ∧
      (∀ x ∈ A ∪ C, 0 ≤ τ x ↔ x ∈ W.h.future U S) ∧
      ∀ x ∈ A ∪ C, τ x ≤ 0 ↔ x ∈ W.h.past U S := by
  have eu := a.base.trans a.subset
  obtain ⟨O, hs, reg⟩ := wall.regularNear
  obtain ⟨t, ht, d, h⟩ := reg.collar_clock (by decide) le_rfl bc cd
    (mapsTo_iff_image_subset.mpr (eu.trans hs)) inj space
  have hz : ∀ x ∈ σ '' B, t x = 0 := by rintro _ ⟨z, hz, rfl⟩; exact (h z hz).self_of_nhds
  obtain ⟨f, ft, fd, fe, pos, neg⟩ := clock gh wall.toBasic
    (bc.image_of_continuousOn cd.continuousOn)
    (fun _ hx _ hy => ha (es hx) (es hy)) a c ht d hz
  have fz x (hx : x ∈ σ '' B) : f x = 0 := (fe x hx).self_of_nhds.trans (hz x hx)
  have ge x (hx : x ∈ A ∪ C) (hl : 0 ≤ f x) : x ∈ A := by
    by_cases he : x ∈ σ '' B
    · exact a.base he
    · exact hx.resolve_right fun hc => (neg x ⟨hc, he⟩).not_ge hl
  have le x (hx : x ∈ A ∪ C) (hl : f x ≤ 0) : x ∈ C := by
    by_cases he : x ∈ σ '' B
    · exact c.base he
    · exact hx.resolve_left fun ha => (pos x ⟨ha, he⟩).not_ge hl
  refine ⟨f, ⟨by decide, wall, a.compact.union c.compact, union_subset a.subset c.subset,
    bc, cd, space, inj, mapsTo_iff_image_subset.mpr (a.base.trans subset_union_left),
    fd, ft, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    filter_upwards [h z hz, (cd.cdAt hz).continuousAt (fe _ (mem_image_of_mem σ hz))]
      with y hy he using he.trans hy
  · intro x hx he
    exact by_contra fun hn => (pos x ⟨ge x hx he.ge, hn⟩).ne' he
  · intro x hx hl
    exact (a.down _ ⟨ge x hx hl.le, fun he => hl.ne' (fz x he)⟩).mono subset_union_left
  · intro x hx hl
    exact (c.down _ ⟨le x hx hl.le, fun he => hl.ne (fz x he)⟩).mono subset_union_right
  · intro x hx
    refine ⟨fun hl => Lor.future_mono es (a.sub (ge x hx hl)), ?_⟩
    rintro ⟨y, hy, h⟩
    by_contra! hl
    obtain ⟨z, hz, h'⟩ := c.past (le x hx hl.le)
    exact hl.ne (fz _ ((ha.reverse (es hz) hy h'.reverse h.reverse) ▸ hz))
  · intro x hx
    refine ⟨fun hl => Lor.past_mono es (c.past (le x hx hl)), ?_⟩
    rintro ⟨y, hy, h⟩
    by_contra! hl
    obtain ⟨z, hz, h'⟩ := a.sub (ge x hx hl.le)
    exact hl.ne' (fz _ ((ha (es hz) hy h' h) ▸ hz))

end

/-! ## The bulk case -/

lemma empty_wall (reg : g.Regular ∞ U) :
    ∃ W : Wall M, W.h = g ∧ W.Dirichlet ∞ U := by
  exact ⟨⟨g, fun _ => 1, fun _ => Classical.ofNonempty⟩, rfl,
    ⟨by decide, le_rfl, ⟨fun _ _ => (zero_le_one' ℝ),
      fun _ hx => mem_nhdsWithin_of_mem_nhds (reg.isOpen.mem_nhds hx)⟩,
      ⟨U, Subset.rfl, reg⟩, cdNear_iff.mpr fun _ _ => Eventually.of_forall fun _ => cdAt_const,
      fun _ hx => (one_ne_zero hx.2).elim⟩,
    fun _ hx => (one_ne_zero hx.2).elim⟩

section
variable [Lor.PathTheory] [Lor.LimitAPI]

lemma bulk_op (reg : g.Regular ∞ U) (ca : g.Cauchy U S)
    (x) (hx : x ∈ g.future U S \ S) :
    g.future U S ∈ 𝓝[U] x := by
  rw [ca.future_eq_union reg.toGoodOn reg.isOpen] at hx ⊢
  exact mem_of_superset
    (mem_nhdsWithin_of_mem_nhds ((reg.isOpen_chronFuture reg.isOpen).mem_nhds
      (hx.1.resolve_left hx.2))) subset_union_right

variable [ClockAPI] [Lor.TemporalAPI]

lemma bulk {M : Mfd 4} {g : Lor M} {σ : V 3 → M} {U K : Set M}
      (reg : g.Regular ∞ U)
      (cd : Cd (flat 3) M ∞ σ)
      (emb : Topology.IsEmbedding σ)
      (space : ∀ z, (g.first (flat 3) σ z).PosDef)
      (cauchy : g.Cauchy U (range σ))
      (compact : IsCompact K)
      (sub : K ⊆ U) :
    ∃ e : OpenPartialHomeomorph M (V 4),
      K ⊆ e.source ∧ e.source ⊆ U ∧
      CdOn M (flat 4) ∞ e e.source ∧ CdOn (flat 4) M ∞ e.symm e.target ∧
      g.TemporalOn (fun x => e x 0) e.source ∧
      (∀ p ∈ e.target, g.time (e.symm p) (jac (flat 4) M e.symm p *ᵥ tx 1 0)) ∧
      (∀ z, σ z ∈ e.source → e (σ z) = tx 0 z) ∧
      (∀ x ∈ e.source, 0 ≤ e x 0 ↔ x ∈ g.future U (range σ)) ∧
      (∀ x ∈ e.source, e x 0 ≤ 0 ↔ x ∈ g.past U (range σ)) := by
  obtain ⟨W, rfl, wall⟩ := empty_wall reg
  have gd := reg.toGoodOn
  have ho := reg.isOpen
  have gh := cauchy.gh gd ho
  obtain ⟨L, lc, kl, lu⟩ := exists_compact_between compact ho sub
  let E := W.h.past U L ∩ range σ ∪ W.h.future U L ∩ range σ
  have es : E ⊆ range σ := union_subset inter_subset_right inter_subset_right
  let B := σ ⁻¹' E
  have be : σ '' B = E := image_preimage_eq_of_subset es
  have ec : IsCompact E := (cauchy.isCompact_past_inter gd ho lc lu).union
    (cauchy.isCompact_future_inter gd ho lc lu)
  have bc : IsCompact B := emb.isCompact_iff.mpr (be.symm ▸ ec)
  obtain ⟨A, a, ha⟩ := exists_half wall.isOpen gh (bulk_op reg cauchy) lc lu ec es
    cauchy.subset subset_union_left
  obtain ⟨C, c, hc⟩ := exists_half (W := W.reverse) wall.isOpen gh.reverse
    (bulk_op reg.reverse cauchy.reverse) lc lu ec es cauchy.subset (by
      change W.h.reverse.past U L ∩ range σ ⊆ E
      rw [Lor.reverse_past]; exact subset_union_right)
  have ls : L ⊆ A ∪ C := by
    intro x hx
    rcases cauchy.past_or_future gd ho (lu hx) with h|h
    · rw [← Lor.reverse_future] at h
      exact .inr (hc ⟨hx, h⟩)
    · exact .inl (ha ⟨hx, h⟩)
  obtain ⟨τ, d, hf, hp⟩ := plate gh wall bc
    (cdNear_iff.mpr fun _ _ => Eventually.of_forall cd)
    emb.injective.injOn (fun z _ => space z) cauchy.acausal
    (be.symm ▸ es) (be.symm ▸ a) (be.symm ▸ c)
  obtain ⟨_, e, h, -⟩ := d.cloth (P := fun _ => True) (fun _ _ => eventually_true _)
  refine ⟨e.restr L, ?_, fun _ hx => lu (interior_subset hx.2),
    h.chart.cdOn.mono (fun _ hx => hx.1), h.chart.symm_cdOn.mono (fun _ hx => hx.1),
    fun x hx => h.temporal x hx.1, fun _ hx => h.vertical_time hx.1,
    ?_, ?_, ?_⟩
  · exact fun _ hx => ⟨h.sub (ls (interior_subset (kl hx))), kl hx⟩
  · exact fun z hx => h.base_eq (show z ∈ B from
      .inl ⟨Lor.subset_past lu (interior_subset hx.2), mem_range_self _⟩)
  · intro x hx
    change 0 ≤ e x 0 ↔ _
    rw [h.time_eq x hx.1]
    exact hf x (ls (interior_subset hx.2))
  · intro x hx
    change e x 0 ≤ 0 ↔ _
    rw [h.time_eq x hx.1]
    exact hp x (ls (interior_subset hx.2))

end

/-! ## The one-sided weave -/

variable {k l : ℕ∞ω} {L : Loom M} {e : OpenPartialHomeomorph M (V 4)}

section
variable [CurvatureAPI]

lemma Plate.weave [Lor.PathCalc] (d : Plate W k U K B σ τ)
    (h : Cloth W k U K B σ τ L e) (b : Hem W k U σ L e)
    (wall : W.Local l U) (le : l + 1 ≤ k)
    (ang : Function.Injective (fun θ : sph 2 => (W.rim σ θ).2))
    (nn : ∀ x ∈ K, 0 ≤ τ x) :
    Weave (pulled W e) l (region e) (e '' K) B ∧ W.Copy (pulled W e) l K e := by
  have gd := b.pulled_good wall le ang
  have hs := subset_inter h.sub d.sub
  refine ⟨⟨(b.maps_back.mono_left hs).image_subset, region_open e, gd,
      fun p hp => h.pull_temporal p hp.1,
      fun _ hp => (Cone.pull_time ..).mpr (h.vertical_time hp.1), ?_, ?_⟩,
    _, _, wall.mono (.open_inter e.open_source (.refl _)),
    gd.toLocal, hs, b.inverse wall.toBasic le⟩
  · intro p hp
    refine ⟨?_, h.project hp, fun _ ht => h.spine _ hp _ (Icc_subset_uIcc ht)⟩
    obtain ⟨x, hx, rfl⟩ := hp
    rw [h.time_eq _ (h.sub hx)]
    exact nn x hx
  · intro p hp
    change (W.mark (e.symm p)).2 = (W.mark (e.symm (tx 0 (sp p)))).2
    rw [h.at_zero]
    exact h.marking (h.image_subset hp.1) hp.2

variable [Lor.PathTheory] [ClockAPI]

lemma weave {P : Piece} {k l : ℕ∞ω} {B σ}
      (low : 30 ≤ l)
      (high : l + 10 ≤ k)
      (ok : P.Ok k)
      (foot : P.Foot k B σ)
      (sub : B ⊆ disk)
      (width : ∀ θ : sph 2, B ∈ 𝓝[disk] θ.val)
      (face : ∀ z ∈ B, P.W.Ω (σ z) = 0 ↔ z ∉ interior disk)
      (ang : Function.Injective (fun θ : sph 2 => (P.W.mark (σ θ.val)).2)) :
    ∃ Q U g, Weave Q l U (g '' P.K) B ∧ P.W.Copy Q l P.K g ∧ EqOn (g ∘ σ) (tx 0) B := by
  obtain ⟨U, wall, hs⟩ := ok.around
  obtain ⟨τ, ht, cd, zero, pos⟩ := foot.start_clock ok
  have hz : ∀ x ∈ P.E, τ x = 0 := by
    rw [← foot.entry]
    rintro _ ⟨z, hz, rfl⟩
    exact (zero z hz).2.self_of_nhds
  have nn x (hx : x ∈ P.K) : 0 ≤ τ x :=
    Classical.byCases (fun h => (hz x h).ge) (fun h => (pos x ⟨hx, h⟩).le)
  have lo : 2 ≤ l := le_trans (by decide) low
  have hi : l+1+1 ≤ k := le_trans (by rw [add_assoc]; gcongr; decide) high
  have d : Plate P.W (l+1) U P.K B σ τ := by
    refine ⟨le_add_self, (wall.of_le ((lo.trans le_self_add).trans le_self_add) hi).toDirichlet,
      ok.compact, hs, foot.compact, foot.cd.of_le (le_trans le_self_add hi),
      foot.spacelike, foot.injOn, mapsTo_iff_image_subset.mpr (foot.entry.symm ▸ ok.entry),
      cd.of_le hi, ht, fun z hz => (zero z hz).2, ?_, fun x hx hl =>
        ok.down x ⟨hx, fun he => hl.ne' (hz x he)⟩, fun x hx hl => (hl.not_ge (nn x hx)).elim⟩
    intro x hx he
    rw [foot.entry]
    exact by_contra fun hn => (pos x ⟨hx, hn⟩).ne' he
  obtain ⟨_, _, h, b⟩ := d.hem (align_of_width foot.toSection sub width face)
  obtain ⟨w, g⟩ := d.weave h b (wall.of_le lo (le_trans le_self_add high)) le_rfl ang nn
  exact ⟨_, _, _, w, g, h.base_eq⟩

end

lemma margin (h : W.Dirichlet ∞ U) (hc : IsCompact K) (hs : K ⊆ U) :
    ∃ D, IsCompact D ∧ D ⊆ U ∧ ∀ x ∈ K, D ∈ 𝓝[U] x := by
  obtain ⟨O, ho, e⟩ := exists_env (k := ∞) (by decide) h
  obtain ⟨C, fc, kc, co⟩ := exists_compact_between hc e.reg.isOpen (hs.trans ho)
  refine ⟨{x ∈ C | 0 ≤ W.Ω x}, fc.of_isClosed_subset
      (fc.isClosed.isClosed_le continuousOn_const (fun _ hx =>
        (e.cont _ (co hx)).continuousWithinAt)) (fun _ hx => hx.1),
    (fun _ hx => (e.side _ (co hx.1)).mp hx.2), fun x hx => ?_⟩
  exact eventually_nhdsWithin_iff.mpr ((show ∀ᶠ y in 𝓝 x, y ∈ C from
    mem_interior_iff_mem_nhds.mp (kc hx)).mono fun _ hy hu => ⟨hy, h.nonneg hu⟩)

section
variable [CausalAPI]

lemma whole_op (h : W.Whole U σ) (x) (hx : x ∈ W.h.future U (σ '' disk) \ σ '' disk) :
    W.h.future U (σ '' disk) ∈ 𝓝[U] x := by
  rw [h.future_eq_union] at hx ⊢
  obtain ⟨z, hz, c⟩ := hx.1.resolve_left hx.2
  exact (h.eventually_chron_right (by decide) c).mono fun _ h => .inr ⟨z, hz, h⟩

lemma whole_half (h : W.Whole U σ) (hc : IsCompact K) (hs : K ⊆ U) :
    ∃ A, Half W U (σ '' disk) A ∧ K ∩ W.h.future U (σ '' disk) ⊆ A :=
  exists_half h.isOpen h.gh (whole_op h) hc hs
    (isCompact_disk.image_of_continuousOn h.span.cd.continuousOn)
    Subset.rfl h.cauchy.subset inter_subset_right

variable [Lor.PathTheory] [Lor.LimitAPI] [ClockAPI] [Lor.TemporalAPI]

lemma whole_plate (h : W.Whole U σ)
    (a : Half W U (σ '' disk) A) (c : Half W.reverse U (σ '' disk) C) :
    ∃ τ, Plate W ∞ U (A ∪ C) disk σ τ ∧
      (∀ x ∈ A ∪ C, 0 ≤ τ x ↔ x ∈ W.h.future U (σ '' disk)) ∧
      ∀ x ∈ A ∪ C, τ x ≤ 0 ↔ x ∈ W.h.past U (σ '' disk) :=
  plate h.gh h.toDirichlet isCompact_disk h.span.cd h.span.injOn h.span.spacelike
    h.cauchy.acausal Subset.rfl a c

variable [DownAPI] [CurvatureAPI]

lemma stadium {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} {K : Set M}
      (h : W.Whole U σ)
      (hc : IsCompact K)
      (hs : K ⊆ W.h.chronFuture U (σ '' disk)) :
    ∃ Q D L f, Weave Q ∞ D L disk ∧ sheet ⊆ L ∧ IsCompact L ∧
      (∀ p ∈ L, 0 < p 0 → Q.Down L p) ∧
      Q.Emb W ∞ D U f ∧ EqOn (f ∘ tx 0) σ disk ∧
      ∀ x ∈ K, ∃ p ∈ L, 0 < p 0 ∧ L ∈ 𝓝[tube] p ∧ f p = x := by
  have ku := hs.trans Lor.chronFuture_subset
  obtain ⟨D, dc, du, kd⟩ := margin h.toDirichlet hc ku
  obtain ⟨A, a, ha⟩ := whole_half h dc du
  have c : Half W.reverse U (σ '' disk) (σ '' disk) :=
    ⟨isCompact_disk.image_of_continuousOn h.span.cd.continuousOn, Subset.rfl,
      Lor.subset_future h.cauchy.subset, fun _ hx => (hx.2 hx.1).elim⟩
  obtain ⟨τ, d, hf, hp⟩ := whole_plate h a c
  rw [union_eq_self_of_subset_right a.base] at d hf hp
  obtain ⟨_, e, cloth, b⟩ := d.hem (fun _ => h.span.align_disk)
  obtain ⟨w, copy⟩ := d.weave cloth b h.toLocal le_rfl h.span.angle.1
    (fun x hx => (hf x hx).mpr (a.sub hx))
  refine ⟨_, _, _, _, w, cloth.foot.image_subset,
    a.compact.image_of_continuousOn (e.continuousOn.mono cloth.sub), ?_,
    b.emb h.toBasic le_rfl, (fun _ _ => b.at_zero), ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hl
    rw [cloth.time_eq _ (cloth.sub hx)] at hl
    exact (d.down x hx hl).copy copy hx
  · intro x hx
    have hn : x ∉ W.h.past U (σ '' disk) := by
      rw [h.past_eq_diff]; exact fun h => h.2 (hs hx)
    have hm := whole_op h x ⟨h.goodOn.chronFuture_subset_future (hs hx),
      fun he => hn (Lor.subset_past h.cauchy.subset he)⟩
    have hr : A ∈ 𝓝[U] x := mem_of_superset (inter_mem (kd x hx) hm) ha
    have hx' := mem_of_mem_nhdsWithin (ku hx) hr
    have he := cloth.sub hx'
    refine ⟨e x, mem_image_of_mem _ hx', ?_, ?_, e.left_inv he⟩
    · rwa [cloth.time_eq _ he, ← not_le, hp _ hx']
    · rw [← e.left_inv he] at hr
      have ht := e.map_source he
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [e.open_target.mem_nhds ht,
        (e.symm.continuousAt ht) (eventually_nhdsWithin_iff.mp hr)]
        with p ht ha hp using ⟨_, ha ((b.on_side ht).mpr hp), e.right_inv ht⟩

end

/-! ## Recentering: criterion

Suppose a compact set S admits, on arbitrary test compacta, a continuous
retraction sending each point to a causally comparable point of S. If
S admits a temporal clock along itself (zero on S), then S is Cauchy.
Here we assume GH.
-/

def Reaching (g : Lor M) (U S : Set M) : Prop :=
  ∀ K, IsCompact K → K ⊆ U →
    ∃ r : M → M, ContinuousOn r K ∧ MapsTo r K S ∧ EqOn r id (K ∩ S) ∧
      ∀ x ∈ K, g.Causal U (r x) x ∨ g.Causal U x (r x)

lemma Reaching.side (h : Reaching g U S) (hx : x ∈ U) :
    x ∈ g.future U S ∨ x ∈ g.past U S := by
  obtain ⟨_, -, hm, -, he⟩ := h _ isCompact_singleton (singleton_subset_iff.mpr hx)
  have hs := hm (mem_singleton x)
  exact (he x rfl).imp (fun c => ⟨_, hs, c⟩) (fun c => ⟨_, hs, c⟩)

-- A local-to-global principle for transitive relations.

lemma chain (R : unitInterval → unitInterval → Prop)
    (tr : ∀ a b c, R a b → R b c → R a c)
    (h : ∀ t, ∃ D ∈ 𝓝 t, ∀ a ∈ D, ∀ b ∈ D, a ≤ b → R a b) : R 0 1 := by
  choose D nh st using h
  obtain ⟨t, ht, mo, ⟨n, hn⟩, hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun a => interior (D a)) (fun _ => isOpen_interior)
    (fun a _ => mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr (nh a)⟩)
  rw [← hn n le_rfl]
  clear hn
  induction n with
  | zero =>
    have hm := mem_of_mem_nhds (nh 0)
    rw [ht]
    exact st 0 _ hm _ hm le_rfl
  | succ n ih =>
    obtain ⟨i, hi⟩ := hs n
    have le := mo n.le_succ
    exact tr _ _ _ ih (st i _ (interior_subset (hi ⟨le_rfl, le⟩))
      _ (interior_subset (hi ⟨le, le_rfl⟩)) le)

lemma Reaching.no_pair [Lor.PathTheory] (h : Reaching g U S)
    (gd : g.GoodOn U) (st : g.StronglyCausal U) (su : S ⊆ U)
    (ht : g.TemporalOn τ S) (hz : ∀ x ∈ S, τ x = 0)
    {y : M} (hx : x ∈ S) (hy : y ∈ S) (hc : g.Causal U x y) : x = y := by
  obtain ⟨p, hp, hm, rfl, rfl⟩ := hc
  obtain ⟨r, cont, mr, fixr, he⟩ := h _
    (isCompact_Icc.image_of_continuousOn hp.continuousOn) hm.image_subset
  -- On a link of the subdivision, we can't have opposite orientations
  -- with the arrows pointing in the order r(a) ≤ a ≤ b ≤ r(b),
  -- unless the endpoints coincide. This relation is transitive
  -- since either orientation holds at a junction.
  let R (x y : M) := g.Causal U (r x) x → g.Causal U y (r y) → x = y
  suffices q : R (p 0) (p 1) by
    apply q
    · rw [fixr ⟨mem_image_of_mem _ (by simp), hx⟩]
      exact .refl (su hx)
    · rw [fixr ⟨mem_image_of_mem _ (by simp), hy⟩]
      exact .refl (su hy)
  have hs (a : unitInterval) := mr (mem_image_of_mem p a.property)
  refine chain (fun a b => R (p a) (p b)) ?_ ?_
  · intro a b c hab hbc ha hc
    rcases he _ (mem_image_of_mem p b.property) with l|l
    · rw [hbc l hc] at hab
      exact hab ha hc
    · rw [← hab ha l] at hbc
      exact hbc ha hc
  · intro t
    have ct : Continuous (fun a : unitInterval => r (p a)) :=
      (cont.comp hp.continuousOn (mapsTo_image _ _)).domRestrict
    obtain ⟨D, nd, d⟩ := st (su (hs t)) _
      (eventually_nhdsWithin_iff.mp ((ht _ (hs t)).eventually gd (su (hs t))))
    refine ⟨_, ct.continuousAt nd, ?_⟩
    intro a ha b hb le l k
    have sub := Icc_subset_Icc a.property.1 b.property.2
    have u := (hp.mono sub).causal le (hm.mono_left sub)
    have v : g.Causal {x ∈ U | g.TemporalAt τ x} (r (p a)) (r (p b)) :=
      ((l.trans u).trans k).restrict
        (fun _ i j => ⟨i.right_mem, d ha hb i j i.right_mem⟩)
    have eq : r (p a) = r (p b) := by
      by_contra hn
      exact (v.temporal_lt (gd.mono fun _ h => h.1) (fun _ h => h.2) hn).ne
        ((hz _ (hs a)).trans (hz _ (hs b)).symm)
    exact st.antisymm u (k.trans (eq ▸ l))

lemma line_escape [Lor.LimitAPI] (gh : g.GH U) (sc : IsCompact S) (su : S ⊆ U)
    {p : ℝ → M} (hp : g.Line U p) : ∃ t, p t ∉ g.past U S := by
  by_contra! hb
  have hc := gh.diamond isCompact_singleton (singleton_subset_iff.mpr (hp.mem 0)) sc su
  have hs : g.future U {p 0} ∩ g.past U S ⊆ U :=
    inter_subset_left.trans Lor.future_subset
  exact (gh.strong.mono hs).not_ray hc
    (hp.ray.mono hs fun t ht => ⟨⟨p 0, rfl, hp.causal ht⟩, hb t⟩)

lemma Reaching.cauchy [Lor.PathTheory] [Lor.LimitAPI] (h : Reaching g U S)
    (gd : g.GoodOn U) (gh : g.GH U) (sc : IsCompact S) (su : S ⊆ U)
    (ht : g.TemporalOn τ S) (hz : ∀ x ∈ S, τ x = 0) :
    g.Cauchy U S := by
  have ha : g.Acausal U S := by
    intro x hx y hy z l r
    obtain rfl := h.no_pair gd gh.strong su ht hz hx hy (l.trans r)
    exact gh.strong.antisymm l r
  refine ⟨su, ha, ?_⟩
  intro p hp
  have hs : range p ⊆ closure (g.future U S) ∪ closure (g.past U S) := by
    rintro _ ⟨t, rfl⟩
    exact (h.side (hp.mem t)).imp (fun x => subset_closure x) (fun x => subset_closure x)
  obtain ⟨a, ha'⟩ := line_escape gh sc su hp
  obtain ⟨b, hb'⟩ := line_escape gh.reverse sc su hp.reverse
  rw [Lor.reverse_past] at hb'
  obtain ⟨_, ⟨t, rfl⟩, l, r⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_range hp.continuous) _ _
      isClosed_closure isClosed_closure hs
      ⟨_, mem_range_self a, subset_closure ((h.side (hp.mem a)).resolve_right ha')⟩
      ⟨_, mem_range_self (-b), subset_closure ((h.side (hp.mem (-b))).resolve_left hb')⟩
  exact ⟨t, ha.mem_of_future_of_past (gh.relClosed_future sc su ⟨hp.mem t, l⟩)
    (gh.relClosed_past sc su ⟨hp.mem t, r⟩)⟩

/-! ## Recentering: application -/

variable {ρ : V 3 → M}

lemma projection_det (b : Hem W ∞ U σ L e)
    (s : W.Span ρ) {z : V 3} (hz : z ∈ disk) (hx : ρ z ∈ e.source) :
    (jac (flat 3) (flat 3) (sp ∘ e ∘ ρ) z).det ≠ 0 := by
  have ht := b.vertical_time (e.map_source hx)
  rw [e.left_inv hx] at ht
  have hd := (b.reg.good _ (b.source hx)).prepend_det_ne (s.spacelike _ hz) ht
  have ch := b.chart.of_le b.low
  apply mulVec_surjective_iff_det_ne.mp
  intro v
  obtain ⟨r, w, h⟩ := prependCol_surjective hd
    (jac (flat 4) M e.symm (e (ρ z)) *ᵥ tx 0 v)
  refine ⟨w, ?_⟩
  rw [jac_comp (M := flat 3) z cd_sp.cdAt
      ((ch.cdAt hx).comp (M := flat 3) z (s.cdAt_one hz)),
    jac_comp (M := flat 3) z (ch.cdAt hx) (s.cdAt_one hz),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, eq_sub_iff_add_eq'.mpr h,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ch.jac_right_inv hx,
    Matrix.one_mulVec, Matrix.mulVec_mulVec, ch.jac_right_inv hx, Matrix.one_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul, jac_sp, jac_sp, sp_tx, sp_tx, smul_zero, sub_zero]

lemma projection (b : Hem W ∞ U σ L e)
    (s : W.Span ρ) (hm : MapsTo ρ disk e.source) :
    ∃ r, ContinuousOn r (e.source ∩ U) ∧ MapsTo r (e.source ∩ U) (ρ '' disk) ∧
      EqOn r id (ρ '' disk) ∧ ∀ x ∈ e.source ∩ U, sp (e (r x)) = sp (e x) := by
  have hc : CdNear (flat 3) (flat 3) ∞ (sp ∘ e ∘ ρ) disk := by
    refine cdNear_iff.mpr (fun z hz => ?_)
    filter_upwards [s.cd.eventually hz, (s.cd.cdAt hz).continuousAt
      (e.open_source.mem_nhds (hm hz))] with y hd hy
    exact cd_sp.cdAt.comp _ ((b.chart.cdAt hy).comp _ hd)
  have h z (hz : z ∈ disk) : ∀ᶠ w in 𝓝 z, w ∈ disk ↔ sp (e (ρ w)) ∈ disk := by
    filter_upwards [s.align_disk hz, (s.cd.cdAt hz).continuousAt
      (e.open_source.mem_nhds (hm hz))] with w ha hw
    have hu := b.on_side (e.map_source hw)
    rw [e.left_inv hw] at hu
    rw [← ha, b.side _ (b.source hw)]
    exact hu
  obtain ⟨p, pe, ps, im, -⟩ := disk_inverse (by decide) hc
    (fun _ hz => projection_det b s hz (hm hz)) h
  rw [← pe] at im
  have map : MapsTo (sp ∘ e) (e.source ∩ U) disk :=
    fun _ hx => (b.maps_back hx).2
  have sub : disk ⊆ p.target := by
    rw [← im]
    exact image_subset_iff.mpr (fun _ hz => p.map_source (ps hz))
  have pm : MapsTo p.symm disk disk := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := im.symm.subset hz
    exact (p.left_inv (ps hw)).symm ▸ hw
  refine ⟨ρ ∘ p.symm ∘ sp ∘ e,
    s.cd.continuousOn.comp (p.symm.continuousOn.comp
      (continuous_sp.comp_continuousOn (e.continuousOn.mono inter_subset_left))
      (map.mono_right sub)) (pm.comp map),
    (mapsTo_image _ _).comp (pm.comp map), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    change ρ (p.symm ((sp ∘ e ∘ ρ) z)) = ρ z
    rw [← pe, p.left_inv (ps hz)]
  · intro x hx
    change (sp ∘ e ∘ ρ) (p.symm _) = _
    rw [← pe, p.right_inv (sub (map hx))]
    rfl

lemma comparable [Lor.PathCalc] (b : Hem W ∞ U σ L e)
    {y : M} (hx : x ∈ e.source ∩ U) (hy : y ∈ e.source)
    (he : sp (e x) = sp (e y)) (le : e x 0 ≤ e y 0) :
    W.h.Causal U x y := by
  have hu := (b.mem (e.map_source hx.1)).mp ((e.left_inv hx.1).symm ▸ hx.2)
  have hl : L.ev.Lives 0 (σ (sp (e x))) (e y 0) :=
    he.symm ▸ b.live _ (e.map_source hy)
  have sub := (b.good.isPreconnected_life 0 (σ (sp (e x)))).ordConnected.out
    (b.live _ (e.map_source hx.1)) hl
  rw [← e.left_inv hx.1, ← e.left_inv hy, b.eq, Loom.shoot, Loom.shoot, ← he]
  exact (b.causal.mono sub).causal le (fun _ ht => (b.mem_iff (sub ht)).mpr hu)

variable [CausalAPI] [Lor.PathTheory] [Lor.LimitAPI] [ClockAPI] [Lor.TemporalAPI]

lemma thread (h : W.Whole U σ) (hc : IsCompact K) (hs : K ⊆ U) :
    ∃ L e, Hem W ∞ U σ L e ∧ K ⊆ e.source := by
  obtain ⟨A, a, ha⟩ := whole_half h hc hs
  obtain ⟨C, c, hc⟩ := whole_half h.reverse hc hs
  obtain ⟨_, d, -⟩ := whole_plate h a c
  obtain ⟨_, _, cloth, b⟩ := d.hem (fun _ => h.span.align_disk)
  refine ⟨_, _, b, fun x hx => cloth.sub ?_⟩
  rcases h.past_or_future (hs hx) with hp|hf
  · rw [← Lor.reverse_future] at hp
    exact .inr (hc ⟨hx, hp⟩)
  · exact .inl (ha ⟨hx, hf⟩)

lemma reaching (h : W.Whole U σ) (s : W.Span ρ) (su : ρ '' disk ⊆ U) :
    Reaching W.h U (ρ '' disk) := by
  intro K hc hs
  obtain ⟨_, e, b, sub⟩ := thread h (hc.union s.isCompact_image) (union_subset hs su)
  have ks : K ⊆ e.source ∩ U := subset_inter (subset_union_left.trans sub) hs
  have ss := subset_inter (subset_union_right.trans sub) su
  obtain ⟨r, cont, m, q, he⟩ := projection b s
    (mapsTo_iff_image_subset.mpr (subset_union_right.trans sub))
  refine ⟨r, cont.mono ks, m.mono_left ks, q.mono inter_subset_right, fun x hx => ?_⟩
  have h := ks hx
  have h' := ss (m h)
  exact (le_total _ _).imp (comparable b h' h.1 (he x h))
    (comparable b h h'.1 (he x h).symm)

lemma recentre (h : W.Whole U σ) (s : W.Span ρ) (hm : MapsTo ρ disk U) :
    W.Whole U ρ := by
  obtain ⟨t, ht, -⟩ := s.exists_clock
  refine ⟨h.toLocal, s, (reaching h s hm.image_subset).cauchy
    h.goodOn h.gh s.isCompact_image hm.image_subset (τ := t) ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (ht z hz).1
  · rintro _ ⟨z, hz, rfl⟩
    exact (ht z hz).2.self_of_nhds

public theorem makeFlowAPI [DownAPI] [CurvatureAPI] : FlowAPI :=
  ⟨weave, stadium, recentre, bulk⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wall.Thread.makeFlowAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.Thread
