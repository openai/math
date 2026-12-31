module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso

-- internal

/-!
# Mapping causal paths

Causal paths, timelike arcs, and their endpoint relations:
transport by a regular map preserving the cone.

* Causal paths push immediately by pulling temporal tests.
* Also lift paths under a map identifying cones, assuming
  a continuous lift of the path itself. Even at the boundary,
  a temporal test extends across the embedding at germ level:
  use a regular left inverse in coordinates.
* Transport timelike arcs by the chain rule. Velocity
  continuity also uses the left inverse in the lift direction.
* In particular: `ConeEmb` API; subspacetimes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {S T : ST} {f : S → T} {p q : S} {D : Set S} {E : Set T} {x : ℝ → S}
  {I : Set ℝ} {v : ℝ → X 4}

/-! ## Maps of cones and temporal tests -/

lemma IsoAt.coneIsoAt (hf : S.IsoAt T f p) (hs : S.Regular 1) (ht : T.Regular 1)
    (hp : p ∈ S.pts) : S.ConeIsoAt T f p := /-impl-/
  ⟨⟨hf.map.of_le (by decide), hf.det hs hp,
    fun {_} => (hf.future_iff hs ht hp).mpr⟩, fun {_} => (hf.future_iff hs ht hp).mp⟩

lemma IsoEmb.coneEmb (hf : S.IsoEmb T f) (hs : S.Regular 1) (ht : T.Regular 1) :
    S.ConeEmb T f := /-impl-/
  ⟨hf.emb.of_le (by decide), fun _ hp => (hf.isoAt hp).coneIsoAt hs ht hp⟩

-- begin internal
-- Subtract a small multiple of a preimage of a timelike vector.

private lemma time_map {g g' : Mat 4} {τ τ' : X 4} {v : X 4} {A : Mat 4}
    (ht : Oriented g' τ') (d : A.det ≠ 0)
    (m : ∀ v, StableAttractors.Future g τ v → StableAttractors.Future g' τ' (A.mv v))
    (hv : StableAttractors.Timelike g τ v) : StableAttractors.Timelike g' τ' (A.mv v) := by
  obtain ⟨w, e⟩ := Mat.mv_surjective d (-g'.inv.mv τ')
  have t : Tendsto (fun ε : ℝ => (g, τ, v - ε • w)) (𝓝[>] 0) (𝓝 (g, τ, v)) := by
    refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ?_)
    simpa using (tendsto_const_nhds (x := v)).sub
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (a := (0 : ℝ)) tendsto_id).smul_const w)
  obtain ⟨ε, i, h⟩ := (eventually_mem_nhdsWithin.and (t.eventually hv.eventually)).exists
  have k := m (v - ε • w) h.future
  rw [Mat.mv_sub, Mat.mv_smul, e] at k
  simpa using ht.timelike_add (ht.timelike_dual.smul i) k

-- end internal

lemma ConeMapAt.timelike (hf : S.ConeMapAt T f p) (_hs : S.Regular 1) (ht : T.Regular 1)
    (hp : p ∈ S.pts) {v : X 4} (hv : S.Timelike p v) :
    T.Timelike (f p) ((S.diff T.toAtlas f p).mv v) := /-impl-/
  time_map (ht.oriented _ (hf.map.mem_pts hp)) hf.det (fun _ h => hf.future h) hv

lemma ConeIsoAt.timelike_iff (hf : S.ConeIsoAt T f p) (hs : S.Regular 1) (ht : T.Regular 1)
    (hp : p ∈ S.pts) {v : X 4} :
    T.Timelike (f p) ((S.diff T.toAtlas f p).mv v) ↔ S.Timelike p v := /-impl-/ by
  refine ⟨fun h => ?_, hf.timelike hs ht hp⟩
  rw [← Mat.inv_mv_mv hf.det v]
  exact time_map (hs.oriented _ hp) (by rw [Mat.det_inv]; exact inv_ne_zero hf.det)
    (fun w hw => hf.of_future (by rw [Mat.mv_inv_mv hf.det]; exact hw)) h

lemma ConeMapAt.rev (hf : S.ConeMapAt T f p) : S.rev.ConeMapAt T.rev f p := /-impl-/ by
  refine ⟨hf.map, hf.det, fun v hv => future_rev.mpr ?_⟩
  rw [← Mat.mv_neg]
  exact hf.future (future_rev.mp hv)

lemma ConeIsoAt.rev (hf : S.ConeIsoAt T f p) : S.rev.ConeIsoAt T.rev f p := /-impl-/ by
  refine ⟨hf.toConeMapAt.rev, fun v hv => future_rev.mpr (hf.of_future ?_)⟩
  rw [Mat.mv_neg]
  exact future_rev.mp hv

lemma ConeEmb.rev (hf : S.ConeEmb T f) : S.rev.ConeEmb T.rev f := /-impl-/
  ⟨hf.emb, fun _ hp => (hf.cone _ hp).rev⟩

lemma ConeEmb.coneMapAt (hf : S.ConeEmb T f) (hp : p ∈ S.pts) : S.ConeMapAt T f p := /-impl-/
  (hf.cone _ hp).toConeMapAt

lemma TempoAt.comp {g : T → ℝ} (hg : T.TempoAt g (f p))
    (hs : S.Regular 1) (ht : T.Regular 1) (hp : p ∈ S.pts) (hf : S.ConeMapAt T f p) :
    S.TempoAt (g ∘ f) p := /-impl-/ by
  refine ⟨hg.reg.comp hf.map hs.good ht.good hp, fun v hv n => ?_⟩
  rw [hg.reg.deriv_comp hf.map hs.good ht.good hp]
  exact hg.pos _ (hf.future hv)
    (fun e => n (Mat.mv_injective hf.det (e.trans (Mat.mv_zero _).symm)))

/-- Extend a temporal germ across a cone isomorphism at the point. -/
lemma ConeIsoAt.tempoAt (hf : S.ConeIsoAt T f p) (hs : S.Regular 1) (ht : T.Regular 1)
    (hp : p ∈ S.pts) {g : S → ℝ} (hg : S.TempoAt g p) :
    ∃ u, T.TempoAt u (f p) ∧ u ∘ f =ᶠ[𝓝[S.pts] p] g := /-impl-/ by
  obtain ⟨c, hc, pc⟩ := hs.good.one.exists_chart hp
  obtain ⟨r, hr, eq⟩ := hf.map.left_chart hs.good ht.good hc pc (Mat.mv_injective hf.det)
  obtain ⟨k, e, hk⟩ := (hg.reg.in_chart hs.good hc pc).extension (hc.maps pc)
  have X : T.FuncAt 1 (k ∘ r) (f p) := by
    apply hr.post_local ht.good
    rw [show r (f p) = c.coord p from eq.self_of_nhdsWithin hp]
    exact hk.eventually (by simp)
  have E : (k ∘ r) ∘ f =ᶠ[𝓝[S.pts] p] g := by
    filter_upwards [eq, (hc.coord_tendsto pc).eventually e, hc.dom_mem pc] with q i j h
    change k ((r ∘ f) q) = _
    rw [i, j, Function.comp_apply, hc.left h]
  refine ⟨_, ⟨X, ?_⟩, E⟩
  intro w hw ne
  obtain ⟨v, rfl⟩ := Mat.mv_surjective hf.det w
  rw [← X.deriv_comp hf.map hs.good ht.good hp, Atlas.deriv_congr hs.good hp E]
  exact hg.pos _ (hf.of_future hw) (by rintro rfl; exact ne (Mat.mv_zero _))

/-! ## Mapping paths -/

lemma Causal.map (hx : S.Causal x I) (hs : S.Regular 1) (ht : T.Regular 1)
    (hf : ∀ t ∈ I, S.ConeMapAt T f (x t)) :
    T.Causal (f ∘ x) I := /-impl-/ by
  refine ⟨fun _ i => (hf _ i).map.mem_pts (hx.maps i),
    fun t i => ((hf t i).map.tendsto.comp ((hx.cont t i).tendsto_nhdsWithin hx.maps)).mono_right
      nhdsWithin_le_nhds, ?_⟩
  intro t i g h
  exact hx.test _ i (g ∘ f) (h.comp hs ht (hx.maps i) (hf t i))

lemma Arc.deriv_cont (hx : S.Arc x v I) (hs : S.Regular 1) {t : ℝ} (i : t ∈ I)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : S → V} (hg : S.FuncAt 1 g (x t)) :
    ContinuousWithinAt (fun t => S.deriv g (x t) (v t)) I t := /-impl-/ by
  let z t : S.TanPt := ⟨x t, v t⟩
  have p := hx.maps i
  have a := (hx.tangent t i).tendsto
  have c := hs.good.chart_isChart p
  have pc := hs.good.chart_dom p
  have hz : Tendsto z (𝓝[I] t) (𝓝[S.tan.pts] (z t)) := by
    rw [tendsto_nhdsWithin_iff, Atlas.tendsto_tan_iff hs.good c pc]
    refine ⟨⟨a, ?_⟩, eventually_mem_nhdsWithin.mono (fun _ j => Atlas.mem_tan.mpr (hx.maps j))⟩
    exact ((hx.cont _ (hs.good.chart_mem p)) _ ⟨i, pc⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (a (c.dom_mem pc)))
  have h := (Atlas.FuncAt.deriv_tan (k := 0) (z := z t) hg hs.good).continuousWithinAt
    (hs.good.tan le_rfl) (Atlas.mem_tan.mpr p)
  have zc : ContinuousWithinAt z I t := hz.mono_right nhdsWithin_le_nhds
  exact h.comp zc (fun _ j => Atlas.mem_tan.mpr (hx.maps j))

lemma Arc.map (hx : S.Arc x v I) (hs : S.Regular 1) (ht : T.Regular 1)
    (hf : ∀ t ∈ I, S.ConeMapAt T f (x t)) :
    T.Arc (f ∘ x) (fun t => (S.diff T.toAtlas f (x t)).mv (v t)) I := /-impl-/ by
  refine ⟨fun t i => (hf t i).map.comp_tangent (hx.tangent t i) hs.good ht.good i, ?_,
    fun t i => (hf t i).timelike hs ht (hx.maps i) (hx.time t i)⟩
  intro c mem
  have hc := ht.good.one.isChart mem
  have h : ContinuousOn (fun t => S.deriv (c.coord ∘ f) (x t) (v t))
      (I ∩ (f ∘ x) ⁻¹' c.dom) :=
    fun t i => (hx.deriv_cont hs i.1 ((hc.funcAt_coord i.2).comp (hf t i.1).map hs.good ht.good
      (hx.maps i.1))).mono inter_subset_left
  apply h.congr
  intro t i
  have pc : f (x t) ∈ c.dom := i.2
  dsimp only
  rw [(hc.funcAt_coord pc).deriv_comp (hf _ i.1).map hs.good ht.good (hx.maps i.1),
    hc.deriv_coord ht.good pc]
  rfl

lemma LeIn.map (h : S.LeIn D p q) (hs : S.Regular 1) (ht : T.Regular 1)
    (hf : ∀ x ∈ D, S.ConeMapAt T f x) (hm : MapsTo f D E) :
    T.LeIn E (f p) (f q) := /-impl-/ by
  obtain ⟨x, hx, m, rfl, rfl⟩ := h
  exact ⟨_, hx.map hs ht (fun _ i => hf _ (m i)), hm.comp m, rfl, rfl⟩

lemma LtIn.map (h : S.LtIn D p q) (hs : S.Regular 1) (ht : T.Regular 1)
    (hf : ∀ x ∈ D, S.ConeMapAt T f x) (hm : MapsTo f D E) :
    T.LtIn E (f p) (f q) := /-impl-/ by
  refine Relation.TransGen.lift (p := T.ArcIn E) f ?_ _ _ h
  rintro _ _ ⟨x, v, hx, m, rfl, rfl⟩
  exact ⟨_, _, hx.map hs ht (fun _ i => hf _ (m i)), hm.comp m, rfl, rfl⟩

lemma LeIn.map_le (h : S.LeIn D p q) (hs : S.Regular 1) (ht : T.Regular 1)
    (hf : ∀ x ∈ D, S.ConeMapAt T f x) :
    T.Le (f p) (f q) := /-impl-/
  (h.map hs ht hf (mapsTo_univ ..)).le

lemma LtIn.map_lt (h : S.LtIn D p q) (hs : S.Regular 1) (ht : T.Regular 1)
    (hf : ∀ x ∈ D, S.ConeMapAt T f x) :
    T.Lt (f p) (f q) := /-impl-/
  (h.map hs ht hf (mapsTo_univ ..)).lt

/-! ## Lifting -/

lemma Causal.of_map (hx : T.Causal (f ∘ x) I) (hs : S.Regular 1) (ht : T.Regular 1)
    (hm : MapsTo x I S.pts) (hc : ContinuousOn x I)
    (hf : ∀ t ∈ I, S.ConeIsoAt T f (x t)) :
    S.Causal x I := /-impl-/ by
  refine ⟨hm, hc, fun t i g h => ?_⟩
  obtain ⟨u, hu, e⟩ := (hf t i).tempoAt hs ht (hm i) h
  obtain ⟨s, j, k⟩ := hx.test _ i u hu
  have E : u ∘ (f ∘ x) =ᶠ[𝓝[I] t] g ∘ x := ((hc t i).tendsto_nhdsWithin hm).eventually e
  exact ⟨_, inter_mem j E, fun _ a _ b ab => a.2.ge.trans ((k a.1 b.1 ab).trans b.2.le)⟩

lemma Arc.of_map (hx : T.Arc (f ∘ x) v I) (hs : S.Regular 1) (ht : T.Regular 1)
    (hm : MapsTo x I S.pts) (hc : ContinuousOn x I)
    (hf : ∀ t ∈ I, S.ConeIsoAt T f (x t)) :
    S.Arc x (fun t => (S.diff T.toAtlas f (x t)).inv.mv (v t)) I := /-impl-/ by
  have d := fun t i => (hf t i).det
  constructor
  · intro t i
    rw [(hf t i).map.tangentAt_iff hs.good ht.good i (Mat.mv_injective (d t i))
      ((hc t i).tendsto_nhdsWithin hm), Mat.mv_inv_mv (d t i)]
    exact hx.tangent _ i
  · -- Factor chart coordinates through `f` near `x t`.
    intro c mem t j
    have cc := hs.good.one.isChart mem
    have pc : x t ∈ c.dom := j.2
    have m := (hf t j.1).map
    obtain ⟨r, hr, e⟩ := m.left_chart hs.good ht.good cc pc (Mat.mv_injective (d t j.1))
    have h := hx.deriv_cont ht j.1 hr
    have k := (hc t j.1).tendsto_nhdsWithin hm
    suffices E : (fun t => (c.jac (x t)).mv ((S.diff T.toAtlas f (x t)).inv.mv (v t))) =ᶠ[𝓝[I] t]
        fun t => T.deriv r (f (x t)) (v t) from
      (h.congr_of_eventuallyEq E (E.self_of_nhdsWithin j.1)).mono inter_subset_left
    have near := hr.eventually ht.good.one (hx.maps j.1)
    filter_upwards [k.eventually (eventually_eventually_nhdsWithin.mpr e),
      k (cc.dom_mem pc), (hx.tangent t j.1).tendsto.eventually near,
      self_mem_nhdsWithin] with s e i h a
    rw [← cc.deriv_coord hs.good i, ← Atlas.deriv_congr hs.good (hm a) e,
      h.deriv_comp (hf s a).map hs.good ht.good (hm a), Mat.mv_inv_mv (d s a)]
  · intro t i
    rw [← (hf t i).timelike_iff hs ht (hm i), Mat.mv_inv_mv (d t i)]
    exact hx.time _ i

lemma Arc.congr_path (hx : S.Arc x v I) {y : ℝ → S} (e : EqOn y x I) :
    S.Arc y v I := /-impl-/ by
  refine ⟨hx.tangent.congr e (fun _ _ => rfl), ?_,
    fun t i => by rw [e i]; exact hx.time _ i⟩
  intro c mem
  refine ((hx.cont c mem).mono ?_).congr ?_
  · intro t i
    exact ⟨i.1, show x t ∈ c.dom from e i.1 ▸ (show y t ∈ c.dom from i.2)⟩
  · intro t i
    dsimp only
    rw [e i.1]

/-! ## Embeddings -/
namespace ConeEmb
open Atlas.Extensions

lemma causal (hf : S.ConeEmb T f) (hs : S.Regular 1) (ht : T.Regular 1)
    (hx : S.Causal x I) : T.Causal (f ∘ x) I := /-impl-/
  hx.map hs ht (fun _ i => hf.coneMapAt (hx.maps i))

lemma causal_iff (hf : S.ConeEmb T f) (hs : S.Regular 1) (ht : T.Regular 1)
    (hm : MapsTo x I S.pts) : T.Causal (f ∘ x) I ↔ S.Causal x I := /-impl-/ by
  refine ⟨fun h => h.of_map hs ht hm ?_ (fun _ i => hf.cone _ (hm i)), hf.causal hs ht⟩
  intro t i
  exact (hf.emb.tendsto_of_comp (hm i) hm.evWithin (h.cont _ i)).mono_right nhdsWithin_le_nhds

lemma lift (hf : S.ConeEmb T f) (hs : S.Regular 1) (ht : T.Regular 1)
    {y : ℝ → T} (hy : T.Causal y I) (hi : I.Nonempty)
    (hm : MapsTo y I (f '' S.pts)) :
    ∃ x, S.Causal x I ∧ EqOn (f ∘ x) y I := /-impl-/ by
  have : Nonempty S := by
    obtain ⟨_, i⟩ := hi
    obtain ⟨p, _⟩ := hm i
    exact ⟨p⟩
  choose! x hx e using show ∀ t ∈ I, ∃ p ∈ S.pts, f p = y t from hm
  exact ⟨x, (hf.causal_iff hs ht hx).mp (hy.congr e), e⟩

lemma le (hf : S.ConeEmb T f) (hs : S.Regular 1) (ht : T.Regular 1)
    (h : S.Le p q) : T.Le (f p) (f q) := /-impl-/
  h.map_le hs ht (fun _ i => hf.coneMapAt i)

lemma lt (hf : S.ConeEmb T f) (hs : S.Regular 1) (ht : T.Regular 1)
    (h : S.Lt p q) : T.Lt (f p) (f q) := /-impl-/
  h.map_lt hs ht (fun _ i => hf.coneMapAt i)

lemma leIn (hf : S.ConeEmb T f) (hs : S.Regular 1) (ht : T.Regular 1)
    (hd : D ⊆ S.pts) (hp : p ∈ S.pts) (hq : q ∈ S.pts) :
    T.LeIn (f '' D) (f p) (f q) ↔ S.LeIn D p q := /-impl-/ by
  refine ⟨fun k => ?_, fun k => k.map hs ht (fun _ i => hf.coneMapAt (hd i)) (mapsTo_image ..)⟩
  obtain ⟨y, hy, m, a, b⟩ := k
  have l := left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  have r := right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  obtain ⟨x, hx, e⟩ := hf.lift hs ht hy ⟨_, l⟩ (m.mono_right (image_mono hd))
  refine ⟨_, hx, ?_, hf.emb.inj (hx.maps l) hp ((e l).trans a),
    hf.emb.inj (hx.maps r) hq ((e r).trans b)⟩
  intro t i
  obtain ⟨z, hz, he⟩ := m i
  rwa [hf.emb.inj (hx.maps i) (hd hz) ((e i).trans he.symm)]

lemma ltIn (hf : S.ConeEmb T f) (hs : S.Regular 1) (ht : T.Regular 1)
    (hd : D ⊆ S.pts) (hp : p ∈ S.pts) (hq : q ∈ S.pts) :
    T.LtIn (f '' D) (f p) (f q) ↔ S.LtIn D p q := /-impl-/ by
  refine ⟨fun k => ?_, fun k => k.map hs ht (fun _ i => hf.coneMapAt (hd i)) (mapsTo_image ..)⟩
  have : Nonempty S := ⟨p⟩
  obtain ⟨g, h⟩ := hf.emb.exists_homeo
  have m : MapsTo g (f '' D) D := by
    rintro _ ⟨_, i, rfl⟩
    rwa [h.left (hd i)]
  rw [← h.left hp, ← h.left hq]
  refine Relation.TransGen.lift (p := S.ArcIn D) g ?_ _ _ k
  rintro _ _ ⟨y, w, hy, my, rfl, rfl⟩
  have i := my.mono_right (image_mono hd)
  have j := (m.comp my).mono_right hd
  have a := Arc.of_map (f := f) (hy.congr_path (fun _ u => h.right (i u)))
    hs ht j (h.inv_cont.comp hy.continuous i) (fun _ u => hf.cone _ (j u))
  exact ⟨_, _, a, m.comp my, rfl, rfl⟩

lemma strong (hf : S.ConeEmb T f) (hs : S.Regular 1) (ht : T.Regular 1)
    (h : T.Strong) : S.Strong := /-impl-/ by
  intro p hp u hu
  have j : f '' (u ∩ S.pts) ∈ 𝓝[f '' S.pts] (f p) := by
    rw [← hf.emb.map_nhdsWithin hp]
    exact image_mem_map (inter_mem hu self_mem_nhdsWithin)
  obtain ⟨w, hw, s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp j
  obtain ⟨v, hv, k⟩ := h _ (hf.emb.maps hp) w (mem_nhdsWithin_of_mem_nhds hw)
  refine ⟨_, (hf.cone _ hp).map.tendsto hv, ?_⟩
  intro a b c i j x y
  obtain ⟨_, ⟨d, e⟩, r⟩ := s ⟨k i j (hf.le hs ht x) (hf.le hs ht y), mem_image_of_mem _ x.right⟩
  rwa [← hf.emb.inj e x.right r]

end ConeEmb

/-! ## Subspacetimes -/

lemma sub_coneEmb (hs : S.Regular 1) (hd : (S.sub D).Regular 1) :
    (S.sub D).ConeEmb S id := /-impl-/
  (hs.isoEmb_incl (hd.good.thickSub hs.good)).coneEmb hd hs

lemma sub_causal (hs : S.Regular 1) (hd : (S.sub D).Regular 1) :
    (S.sub D).Causal x I ↔ S.Causal x I ∧ MapsTo x I D := /-impl-/ by
  have k := sub_coneEmb hs hd
  exact ⟨fun h => ⟨k.causal hd hs h, fun _ i => (h.maps i).2⟩,
    fun ⟨h, m⟩ => (k.causal_iff hd hs (fun _ i => ⟨h.maps i, m i⟩)).mp h⟩

lemma TempoAt.sub {g : S → ℝ} (h : S.TempoAt g p)
    (hs : S.Regular 1) (hd : (S.sub D).Regular 1) (hp : p ∈ (S.sub D).pts) :
    (S.sub D).TempoAt g p := /-impl-/
  h.comp (S := S.sub D) (T := S) (g := g) (f := id) hd hs hp ((sub_coneEmb hs hd).coneMapAt hp)

lemma sub_arc : (S.sub D).Arc x v I ↔ S.Arc x v I ∧ MapsTo x I D := /-impl-/ by
  constructor
  · intro h
    refine ⟨⟨h.tangent.of_sub, ?_, h.time⟩, fun _ i => (h.maps i).2⟩
    intro c mem
    exact (h.cont (c.sub D) ⟨c, mem, rfl⟩).mono (fun _ i => ⟨i.1, i.2, (h.maps i.1).2⟩)
  · rintro ⟨h, m⟩
    refine ⟨h.tangent.sub m, ?_, h.time⟩
    rintro _ ⟨c, i, rfl⟩
    exact (h.cont c i).mono (fun _ j => ⟨j.1, j.2.1⟩)

lemma sub_ltIn {E : Set S} : (S.sub D).LtIn E p q ↔ S.LtIn (D ∩ E) p q := /-impl-/ by
  unfold LtIn
  have w : (S.sub D).ArcIn E = (S.ArcIn (D ∩ E) : S → S → Prop) := by
    ext p q
    simp only [ArcIn, sub_arc, mapsTo_inter, and_assoc]
  rw [w]

lemma sub_leIn (hs : S.Regular 1) (hd : (S.sub D).Regular 1) {E : Set S} :
    (S.sub D).LeIn E p q ↔ S.LeIn (D ∩ E) p q := /-impl-/ by
  simp only [LeIn, sub_causal hs hd, mapsTo_inter, and_assoc]

lemma sub_lt : (S.sub D).Lt p q ↔ S.LtIn D p q := /-impl-/ by
  have w : (S.sub D).LtIn univ p q ↔ S.LtIn D p q := by
    rw [sub_ltIn, inter_univ]
  exact ⟨fun h => w.mp (h.mono (subset_univ _)), fun h => (w.mpr h).lt⟩

lemma sub_le (hs : S.Regular 1) (hd : (S.sub D).Regular 1) :
    (S.sub D).Le p q ↔ S.LeIn D p q := /-impl-/ by
  have w : (S.sub D).LeIn univ p q ↔ S.LeIn D p q := by
    rw [sub_leIn hs hd, inter_univ]
  exact ⟨fun h => w.mp (h.mono (subset_univ _)), fun h => (w.mpr h).le⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
