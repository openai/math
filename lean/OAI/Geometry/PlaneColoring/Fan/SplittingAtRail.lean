module

public import OAI.Geometry.PlaneColoring.Fan.RailArrivals
public import OAI.Geometry.PlaneColoring.Fan.PatchRealization

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan

open Set Filter _root_.Topology
open scoped InnerProductSpace

/-! ## Entrapment by a closed subarc -/

section

variable {y : ℂ} {φ : ℝ} {t : Bool} {K U : Set ℂ}

/-- If K is confined to the circle locally on an arc, meets that arc but
misses both endpoints, the arc traps K. -/
lemma trapped (h : IsPreconnected K) (ho : IsOpen U)
    (hs : ∀ z ∈ U, z ∈ K → dist z y = 1)
    {a b c : ℝ} (sub : ∀ ε ∈ Icc a c, walk y φ t ε ∈ U)
    (ha : walk y φ t a ∉ K) (hc : walk y φ t c ∉ K)
    (hb : b ∈ Icc a c) (hk : walk y φ t b ∈ K) :
    K ⊆ walk y φ t '' Icc a c := by
  let A := walk y φ t '' Icc a c
  have closedA : IsClosed A := (isCompact_Icc.image (continuous_walk ..)).isClosed
  have cov : K ⊆ A ∪ closure (K \ A) := fun _ hz =>
    (em _).imp id (fun hn => subset_closure ⟨hz,hn⟩)
  intro z hz
  by_contra hn
  obtain ⟨_,hK,⟨d,hd,rfl⟩,hcl⟩ := isPreconnected_closed_iff.mp h _ _ closedA isClosed_closure cov
    ⟨_,hk,b,hb,rfl⟩ ⟨z,hz,subset_closure ⟨hz,hn⟩⟩
  have lo : a < d := hd.1.lt_of_ne (by rintro rfl; contradiction)
  have hi : d < c := hd.2.lt_of_ne (by rintro rfl; contradiction)
  have he : ∀ᶠ ε in 𝓝 d, walk y φ t ε ∈ A := by
    filter_upwards [Icc_mem_nhds lo hi] with ε hε
    exact ⟨_,hε,rfl⟩
  apply mem_closure_iff_frequently.mp hcl
  filter_upwards [walk_local he, ho.eventually_mem (sub d hd)] with z e hu hk
  exact hk.2 (e (hs z hu hk.1))

/-- Near an endpoint outside U belonging to K, confinement of K on a
punctured arc implies frequent membership is eventual membership. -/
lemma arc_tail (h : IsPreconnected K) (ho : IsOpen U)
    (hs : ∀ z ∈ U, z ∈ K → dist z y = 1) (hn : ¬ K ⊆ U)
    (sub : ∀ᶠ ε in 𝓝[>] 0, walk y φ t ε ∈ U)
    (hf : ∃ᶠ ε in 𝓝[>] 0, walk y φ t ε ∈ K) :
    ∀ᶠ ε in 𝓝[>] 0, walk y φ t ε ∈ K := by
  obtain ⟨d,hd,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp sub
  by_contra! he
  obtain ⟨c,hc,cp,cd⟩ := (he.and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT hd))).exists
  obtain ⟨b,hb,bp,bc⟩ := (hf.and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT cp))).exists
  obtain ⟨a,ha,ap,ab⟩ := (he.and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT bp))).exists
  have sub' (ε) (hε : ε ∈ Icc a c) : walk y φ t ε ∈ U :=
    hu ⟨ap.trans_le hε.1,hε.2.trans_lt cd⟩
  exact hn ((trapped h ho hs sub' ha hc ⟨ab.le,bc.le⟩ hb).trans
    (image_subset_iff.mpr sub'))

/-- A nontrivial connected subset of the circle meeting an open arc
meets its prescribed dense subset. -/
lemma arc_hits (h : IsPreconnected K) (hs : ∀ z ∈ K, dist z y = 1)
    (hp : K.Nontrivial) {I S : Set ℝ} (ho : IsOpen I)
    (hd : Dense S) {b} (hb : b ∈ I) (hk : walk y φ t b ∈ K) :
    ∃ ε ∈ I, ε ∈ S ∧ walk y φ t ε ∈ K := by
  obtain ⟨z,hz,ne⟩ := hp.exists_ne (walk y φ t b)
  have he := (ho.eventually_mem hb).and
    ((continuous_walk y φ t).continuousAt.eventually (eventually_ne_nhds ne.symm))
  obtain ⟨l,r,⟨lb,br⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨a,⟨la,ab⟩,ha⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr lb)
  obtain ⟨c,⟨bc,cr⟩,hc⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr br)
  by_contra! hn
  obtain ⟨d,hD,e⟩ := trapped h isOpen_univ (fun z _ => hs z)
    (fun _ _ => trivial) (hn a (sub ⟨la,ab.trans br⟩).1 ha)
    (hn c (sub ⟨lb.trans bc,cr⟩).1 hc) ⟨ab.le,bc.le⟩ hk hz
  exact (sub ⟨la.trans_le hD.1,hD.2.trans_lt cr⟩).2 e

end

/-! ## Splitting patch data at a rail -/

section

/-- Either the first split, or the resplit. -/
structure Split (x : ℂ) (θ : ℝ) (t : Bool) (l lo hi : Filter ℂ) : Prop where
  nice : Nice l
  small : l ≤ beam x (θ+3/2)
  large : Cut.half x θ (!t) true ≤ l
  neg : l ⊓ 𝓟 (Cut.side x θ t false) = lo
  pos : l ⊓ 𝓟 (Cut.side x θ t true) = hi

namespace Split

open Cut

lemma first (x θ t) :
    Split x θ t (beam x (θ+3/2)) (half x θ t false) (half x θ t true) :=
  ⟨nice_beam _ _,le_rfl,half_le ..,rfl,rfl⟩

lemma second (x θ t) :
    Split x θ t (half x θ (!t) true) (half x θ t false) (thin x θ) where
  nice := nice_half _ _ _ _
  small := half_le ..
  large := le_rfl
  neg := le_antisymm (inf_le_inf_right _ (half_le ..))
    (le_inf (half_near_le ..) inf_le_right)
  pos := (thin_eq x θ t).symm

variable {H : Cover} {x : ℂ} {θ : ℝ} {t : Bool} {l lo hi : Filter ℂ}
variable {a : Color} {p : Palette} {P : ℂ → Prop}

lemma lo_le (s : Split x θ t l lo hi) : lo ≤ l := s.neg ▸ inf_le_left
lemma hi_le (s : Split x θ t l lo hi) : hi ≤ l := s.pos ▸ inf_le_left

private lemma confinement (s : Split x θ t l lo hi)
    (n : ¬ ∃ᶠ z in lo, P z) (p : ¬ ∃ᶠ z in hi, P z) :
    ∃ U ∈ l, IsOpen U ∧ x ∉ U ∧
      ∀ z ∈ U, P z → dist z (center x θ t) = 1 := by
  rw [← s.neg,not_frequently,eventually_inf_principal] at n
  rw [← s.pos,not_frequently,eventually_inf_principal] at p
  have ne : ∀ᶠ z in l, z ≠ x := s.small (beam_le_nhdsNE _ _ self_mem_nhdsWithin)
  obtain ⟨U,hU,hsub,ho,-⟩ := s.nice _ (ne.and (n.and p))
  refine ⟨U,hU,ho,fun h => (hsub h).1 rfl, fun z hz pn => ?_⟩
  exact le_antisymm (not_lt.mp fun e => (hsub hz).2.2 e pn)
    (not_lt.mp fun e => (hsub hz).2.1 e pn)

lemma seen (s : Split x θ t l lo hi) :
    Seen H l a ↔ Seen H lo a ∨ Seen H hi a := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨U,hU,ho,-,hs⟩ := s.confinement hn.1 hn.2
    obtain ⟨_,hz,hu⟩ := (Frequently.and_eventually h (eventually_mem_set.mpr hU)).exists
    obtain ⟨y,hi,hy⟩ := ((H.frequently_interior hz).and_eventually (ho.eventually_mem hu)).exists
    have sub : U ∩ interior (H a) ⊆ Metric.sphere (center x θ t) 1 :=
      fun _ hw => hs _ hw.1 (interior_subset hw.2)
    have hm := interior_maximal sub (ho.inter isOpen_interior) (a := y) ⟨hy,hi⟩
    rw [interior_sphere _ one_ne_zero] at hm
    exact hm
  · exact fun h => h.elim (fun f => Frequently.filter_mono f s.lo_le)
      (fun f => Frequently.filter_mono f s.hi_le)

variable {y : ℂ} {φ : ℝ}

lemma tends (s : Split x θ t l lo hi) (h : Arrives y φ t x θ) :
    Tendsto (walk y φ t) (𝓝[>] 0) l :=
  h.tends_resplit.mono_right s.large

private lemma confined (s : Split x θ t l lo hi) (h : Arrives y φ t x θ)
    (f : ∃ᶠ z in l, P z)
    (n : ¬ ∃ᶠ z in lo, P z) (p : ¬ ∃ᶠ z in hi, P z) :
    ∃ U, IsOpen U ∧ x ∉ U ∧ (∀ z ∈ U, P z → dist z y = 1) ∧
      (∀ᶠ ε in 𝓝[>] 0, walk y φ t ε ∈ U) ∧
      (∃ᶠ ε in 𝓝[>] 0, P (walk y φ t ε)) := by
  obtain ⟨U,hU,ho,hx,hs⟩ := s.confinement n p
  rw [← h.2] at hs
  refine ⟨U,ho,hx,hs,s.tends h hU,?_⟩
  intro he
  apply f
  filter_upwards [hU,(h.eventually_beam (P := fun z => ¬ P z) he).filter_mono s.small] with z hz he hp
  exact he (hs _ hz hp) hp

lemma runs (s : Split x θ t l lo hi) (h : Arrives y φ t x θ) :
    Runs H x l a ↔ Runs H x lo a ∨ Runs H x hi a ∨ Rail.Core H y φ t a := by
  constructor
  · intro f
    by_cases n : Runs H x lo a
    · exact .inl n
    by_cases p : Runs H x hi a
    · exact .inr (.inl p)
    right; right
    obtain ⟨U,ho,hx,hs,he,hf⟩ := s.confined h f n p
    have xk : x ∈ connectedComponentIn (H a) x :=
      mem_connectedComponentIn (H.mem_M.mp (f.seen.mem (s.small.trans (beam_le_nhdsNE _ _))))
    apply Rail.core_iff.mpr
    exact (arc_tail isPreconnected_connectedComponentIn ho hs
      (fun sub => hx (sub xk)) he hf).mono fun _ hz => connectedComponentIn_subset _ _ hz
  · rintro (f|f|hc)
    · exact Frequently.filter_mono f s.lo_le
    · exact Frequently.filter_mono f s.hi_le
    · apply (s.tends h).frequently
      rw [← h.1]
      exact hc.component.frequently

lemma meets (s : Split x θ t l lo hi) (h : Arrives y φ t x θ) :
    Meets H l p ↔ Meets H lo p ∨ Meets H hi p ∨ Rail.E H y φ t p := by
  constructor
  · intro f
    by_cases n : Meets H lo p
    · exact .inl n
    by_cases pos : Meets H hi p
    · exact .inr (.inl pos)
    right; right
    obtain ⟨U,ho,-,hs,he,hf⟩ := s.confined h f n pos
    obtain ⟨d,hd,hsafe⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventual_cluster H y φ t)
    let I := Ioo 0 d
    obtain ⟨δ,hpair,hu,hδ⟩ := (hf.and_eventually (he.and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hd)))).exists
    obtain ⟨a,b,ne,rfl,edge⟩ := hpair

    have heach : ∀ᶠ z in 𝓝 (walk y φ t δ), dist z y = 1 → z ∈ walk y φ t '' I :=
      walk_local ((isOpen_Ioo.eventually_mem hδ).mono fun _ hz => ⟨_,hz,rfl⟩)
    obtain ⟨K,hK,hc,hnt,sub,Kab⟩ := edge.exists_continuum ((ho.eventually_mem hu).and heach)
    have ks (z) (hz : z ∈ K) : dist z y = 1 :=
      hs _ (sub hz).1 ⟨a,b,ne,rfl,H.edge_of_presubset ne hK hc hnt Kab hz⟩
    obtain ⟨z,hz⟩ := hnt.nonempty
    obtain ⟨_,hb,rfl⟩ := (sub hz).2 (ks _ hz)
    obtain ⟨ε,hε,hr,hk⟩ := arc_hits hc ks hnt isOpen_Ioo
      ((H.dense_regular y).preimage (isOpenMap_shift φ t)) hb hz
    refine ⟨f.card,_,hsafe hε _ (Cover.Regular.reading hr),?_⟩
    exact Finset.insert_subset (H.mem_M.mpr (Kab hk).1)
      (Finset.singleton_subset_iff.mpr (H.mem_M.mpr (Kab hk).2))
  · rintro (f|f|e)
    · exact Frequently.filter_mono f s.lo_le
    · exact Frequently.filter_mono f s.hi_le
    · apply (s.tends h).frequently
      obtain ⟨a,b,ne,rfl,he⟩ := Rail.E_iff.mp e
      exact (he.freq ne).mono fun _ hz => ⟨_,_,ne,rfl,hz⟩

end Split

/-- Global recovery for interface data. -/
lemma meets_of_edge {H : Cover} {x : ℂ} {p : Palette} (h : PairHas p (H.Edge x)) :
    ∃ θ, Meets H (beam x θ) p := by
  apply Cover.freq_beam_of_nhdsNE
  rw [frequently_nhdsWithin_iff]
  intro hn
  obtain ⟨a,b,ne,rfl,e⟩ := h
  obtain ⟨K,hK,hc,hnt,hs,Kab⟩ := e.exists_continuum hn
  obtain ⟨z,hz,ne'⟩ := hnt.exists_ne x
  exact hs hz ⟨⟨_,_,ne,rfl,H.edge_of_presubset ne hK hc hnt Kab hz⟩,ne'⟩

end

end OAI.Geometry.PlaneColoring.Fan
