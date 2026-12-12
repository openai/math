import OAI.Geometry.Skein.CylinderMovie.Composition

/-!
A movie supported in an embedded spatial window factors through that window.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Manifold.TransverseHeight
  BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {x : DecoratedTangle b}
variable {k n : ℕ} {P : OpenManifold k} {Q : OpenManifold n} {s : Set P.X}

structure SupportedInWindow (a : Picture K N) (t : OpenUnit)
    (F : Unary b c) (x : DecoratedTangle b) (B : Set M.inside.X) : Prop where
  dots (r) : (r, t) ∈ a.centers → r ∈ frameMap F '' B
  off : EqOn (CylinderMovie.slice t a.field) (applyUnary F x).field (frameMap F '' B)ᶜ

structure LocalWindow (P : OpenManifold k) (s : Set P.X)
    (a : P.X → Picture K N) (t : P.X → OpenUnit)
    (f : P.X → Unary b c) : Prop where
  wide : InsertionFamilyOn P s f
  fits : ∃ x B, IsCompact B ∧ ∀ z ∈ s, SupportedInWindow (a z) (t z) (f z) x B

section

variable {a : P.X → Picture K N} {f : P.X → Unary b c} {t : P.X → OpenUnit}

lemma wide_unary_congr (hf : InsertionFamilyOn P s f) {g : P.X → Unary b c}
    (he : EqOn f g s) : InsertionFamilyOn P s g := by
  apply InsertionFamilyOn.of_family
  rw [show (fun z : s => g z) = fun z : s => f z from funext fun z => (he z.property).symm]
  exact hf.family

lemma LocalWindow.nonempty_source (h : LocalWindow P s a t f) : Nonempty (DecoratedTangle b) :=
  ⟨h.fits.choose⟩

lemma LocalWindow.reparam (h : LocalWindow P s a t f)
    {u : Set Q.X} {r : Q.X → P.X} (hr : SmoothChangeOn Q P u s r) :
    LocalWindow Q u (a ∘ r) (t ∘ r) (f ∘ r) := by
  obtain ⟨x, B, cB, hB⟩ := h.fits
  exact ⟨h.wide.reparam hr, x, B, cB, fun z hz => hB (r z) (hr.maps hz)⟩

lemma LocalWindow.mono (h : LocalWindow P s a t f) {s'} (hi : s' ⊆ s) :
    LocalWindow P s' a t f :=
  h.reparam (r := id) ⟨hi, fun _ _ => smoothAt_id.smoothGermWithin⟩

lemma LocalWindow.transfer (h : LocalWindow P s a t f) {a' : P.X → Picture K N}
    {t' : P.X → OpenUnit}
    (he : ∀ z ∈ s, CylinderMovie.slice (t' z) (a' z).field = CylinderMovie.slice (t z) (a z).field)
    (hd : ∀ z ∈ s, ∀ r, (r, t' z) ∈ (a' z).centers → (r, t z) ∈ (a z).centers) :
    LocalWindow P s a' t' f := by
  obtain ⟨x, B, cB, hB⟩ := h.fits
  exact ⟨h.wide, x, B, cB, fun z hz =>
    ⟨fun r h => (hB z hz).dots _ (hd z hz r h),
      by rw [he z hz]; exact (hB z hz).off⟩⟩

lemma applyUnary_injective (F : Unary b c) : Injective (applyUnary F) :=
  fun _ _ e => congrFun (F.decoratedTangle_injective e) ()

lemma mem_range_of_support {F : Unary b c} {B : Set M.inside.X} (cB : IsCompact B)
    {w : DecoratedTangle c} (he : EqOn w.field (applyUnary F x).field (frameMap F '' B)ᶜ) :
    w ∈ range (applyUnary F) := by
  have ha : F.Admits (fun _ => x) w := by
    refine ⟨he.mono (compl_subset_compl.mpr ?_), fun _ => ?_⟩
    · exact (image_subset_range ..).trans (subset_iUnion (fun i => range (F.placements i).f) ())
    · filter_upwards [cB.compl_mem_cocompact] with r hr
      exact he (by rintro ⟨u, hu, e⟩; exact hr (((F.placements ()).inj e) ▸ hu))
  obtain ⟨a, rfl⟩ := ha.lift
  exact ⟨a (), rfl⟩

lemma memRangeOfSupport_wide (hf : InsertionFamilyOn P s f) {w : P.X → DecoratedTangle c}
    (hw : DecoratedTangleFamilyOn P s w)
    {B : Set M.inside.X} (cB : IsCompact B)
    (he : ∀ z ∈ s, EqOn (w z).field (applyUnary (f z) x).field (frameMap (f z) '' B)ᶜ)
    {y : P.X → DecoratedTangle b} (hy : ∀ z ∈ s, applyUnary (f z) (y z) = w z) :
    DecoratedTangleFamilyOn P s y := by
  have hw' : DecoratedTangleFamilyOn P s (fun z => applyUnary (f z) (y z)) :=
    hw.congr (fun _ _ => rfl) (fun _ hz => congrArg DecoratedTangle.field (hy _ hz).symm)
  refine hf.pull (x := fun z _ => y z) hw' (fun _ _ => x) (fun _ => .const _) (fun _ => ?_) ()
  filter_upwards [cB.compl_mem_cocompact] with r hr z hz
  rw [← applyUnary, hy z hz]
  exact he z hz (by rintro ⟨u, hu, e⟩; exact hr ((((f z).placements ()).inj e) ▸ hu))

lemma LocalWindow.mem_range_of_slice (h : LocalWindow P s a t f) {z} (hz : z ∈ s)
    {w : DecoratedTangle c}
    (he : CylinderMovie.slice (t z) (a z).field = w.field) :
    w ∈ range (applyUnary (f z)) := by
  obtain ⟨x, B, cB, hB⟩ := h.fits
  exact mem_range_of_support cB (by rw [← he]; exact (hB z hz).off)

lemma LocalWindow.takes_wide (h : LocalWindow P s a t f)
    {w : P.X → DecoratedTangle c} (hw : DecoratedTangleFamilyOn P s w)
    (he : ∀ z ∈ s, CylinderMovie.slice (t z) (a z).field = (w z).field)
    {y : P.X → DecoratedTangle b} (hy : ∀ z ∈ s, applyUnary (f z) (y z) = w z) :
    DecoratedTangleFamilyOn P s y := by
  obtain ⟨x, B, cB, hB⟩ := h.fits
  exact memRangeOfSupport_wide h.wide hw cB (fun z hz => by rw [← he z hz]; exact (hB z hz).off) hy

lemma LocalWindow.catching {p q : P.X → DecoratedTangle c} {a : ∀ z, Movie K (p z) (q z)}
    (h : LocalWindow P s (fun z => (a z).val) t f) :
    ∃ B : Set M.inside.X, IsCompact B ∧
      ∀ z ∈ s, ∀ r, ¬CylinderMovie.RegularAt (a z).val (r, t z) → r ∈ frameMap (f z) '' B := by
  obtain ⟨x, B, cB, hB⟩ := h.fits
  refine ⟨B, cB, fun z hz r hr => by_contradiction (fun e => hr ?_)⟩
  exact regular_of_slice (a z)
    (mt ((hB z hz).dots r) e) (applyUnary (f z) x) ((hB z hz).off e)

abbrev familyEmbedding (f : P.X → Unary b c) (z : P.X × M.inside.X) :=
  (z.1, frameMap (f z.1) z.2)

lemma familyEmbedding_fiber (hf : InsertionFamilyOn P s f) {z} (hz : z.1 ∈ s) :
    FiberwiseDiffeoAt P (Inner M) (Inner N) (fun z => frameMap (f z.1) z.2) s z :=
  ⟨hz, hf.smooth _ _ hz, frame_localDiffeo (f z.1) _⟩

lemma familyEmbedding_injective (f : P.X → Unary b c) : Injective (familyEmbedding f) := by
  rintro ⟨p, x⟩ ⟨q, y⟩ e
  obtain rfl : p = q := congrArg Prod.fst e
  exact Prod.ext rfl (((f p).placements ()).inj (congrArg Prod.snd e))

lemma familyEmbedding_image (hf : InsertionFamilyOn P s f)
    (hs : IsCompact s) {B} (cB : IsCompact B) :
    IsCompact (familyEmbedding f '' (s ×ˢ B)) :=
  (hs.prod cB).image_of_continuousOn fun _ hz =>
    (continuousWithinAt_fst.prodMk
      (((hf.smooth _ _ hz.1).continuous hz.1).mono (fun _ e => e.1)))

lemma familyEmbedding_preimage (hf : InsertionFamilyOn P s f)
    {C : Set (P.X × N.inside.X)} (hC : IsCompact C)
    (hi : ∀ z ∈ C, z.1 ∈ s ∧ z.2 ∈ frameRange (f z.1)) :
    IsCompact (familyEmbedding f ⁻¹' C) := by
  refine isCompact_iff_ultrafilter_le_nhds'.mpr (fun l hl => ?_)
  obtain ⟨⟨p, y⟩, hz, e⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hC (l.map (familyEmbedding f)) hl
  obtain ⟨hp, x, he⟩ := hi _ hz
  obtain rfl : frameMap (f p) x = y := he
  have le :
      map (familyEmbedding f) (l : Filter _) ≤ map (familyEmbedding f) (fiberNhds s (p, x)) := by
    rw [show map _ _ = fiberNhds s (familyEmbedding f (p, x)) from
      (familyEmbedding_fiber hf (z := (p, x)) hp).map]
    refine le_inf e (le_principal_iff.mpr ?_)
    exact mem_map.mpr (mem_of_superset hl (fun z h => (hi (familyEmbedding f z) h).1))
  have e := map_le_iff_le_comap.mp le
  rw [comap_map (familyEmbedding_injective _)] at e
  exact ⟨(p, x), hz, e.trans nhdsWithin_le_nhds⟩

lemma familyEmbedding_contains (hf : InsertionFamilyOn P s f)
    {C : Set (P.X × N.inside.X)} (hC : IsCompact C)
    (hi : ∀ z ∈ C, z.1 ∈ s ∧ z.2 ∈ frameRange (f z.1)) :
    ∃ B, IsCompact B ∧ ∀ z ∈ C, z.2 ∈ frameMap (f z.1) '' B := by
  refine ⟨_, (familyEmbedding_preimage hf hC hi).image continuous_snd, fun z hz => ?_⟩
  obtain ⟨_, x, e⟩ := hi z hz
  exact ⟨x, ⟨(z.1, x), show familyEmbedding f _ ∈ C by convert hz; exact Prod.ext rfl e, rfl⟩, e⟩

lemma frameRange_near (hf : InsertionFamilyOn P s f) {z} (hz : z.1 ∈ s)
    (h : z.2 ∈ frameRange (f z.1)) :
    ∀ᶠ u in fiberNhds s z, u.2 ∈ frameRange (f u.1) := by
  obtain ⟨p, y⟩ := z
  change y ∈ frameRange (f p) at h
  obtain ⟨x, rfl⟩ := h
  exact (familyEmbedding_fiber hf (z := (p, x)) hz).lift (.of_forall fun _ => ⟨_, rfl⟩)

theorem LocalWindow.factor {g : P.X → Unary d c}
    (hf : LocalWindow P s a t f) (hg : LocalWindow P s a t g)
    (hi : ∀ z ∈ s, frameRange (f z) ⊆ frameRange (g z))
    [T2Space P.X] (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ k : P.X → Unary b d, InsertionFamilyOn P s k ∧ ∀ z ∈ s, nest (g z) (k z) = f z := by
  obtain ⟨x, B, cB, hB⟩ := hf.fits
  obtain ⟨y, C, cC, hC⟩ := hg.fits
  obtain ⟨D, cD, hD⟩ := familyEmbedding_contains hg.wide (familyEmbedding_image hf.wide hs cB)
    (by rintro _ ⟨⟨p, r⟩, ⟨hp, _⟩, rfl⟩; exact ⟨hp, hi p hp ⟨r, rfl⟩⟩)
  have he z (hz : z ∈ s) :
      EqOn (applyUnary (f z) x).field (applyUnary (g z) y).field (frameMap (g z) '' (C ∪ D))ᶜ := by
    rw [image_union, compl_union]
    rintro r ⟨e₁, e₂⟩
    refine ((hB z hz).off ?_).symm.trans ((hC z hz).off e₁)
    rintro ⟨m, hm, rfl⟩
    exact e₂ (hD _ ⟨(z, m), ⟨hz, hm⟩, rfl⟩)
  obtain ⟨r, hr⟩ := exists_retract hne
  choose k hk using fun z => (g (r z)).bind_factor (f (r z)) (fun _ => x)
    (let ⟨u, hu⟩ := mem_range_of_support (cC.union cD) (he _ (r z).property)
     ⟨fun _ => u, hu⟩)
    (fun _ => hi _ (r z).property)
  have eq : EqOn (fun z => nest (g z) (k z)) f s := fun z hz => by
    have e := hk z
    rw [hr.fix hz] at e
    exact e
  have hw : DecoratedTangleFamilyOn P s (fun z => applyUnary (f z) x) :=
    hf.wide.insert_familyOn .refl hs (fun _ _ => x) (fun _ => .const x)
  exact ⟨k, hg.wide.bind_factor (wide_unary_congr hf.wide eq.symm)
    (fun _ _ => x) (fun _ => .const x)
    (memRangeOfSupport_wide hg.wide hw (cC.union cD) he
      (fun _ hz => congrArg (applyUnary · x) (eq hz))),
    fun _ hz => eq hz⟩

lemma SupportedInWindow.placeAlong {a : Picture K N} {t F B}
    (h : SupportedInWindow a t (F : Unary b c) x B)
    {g : OpenUnit → Unary c d} (hg : OperationFamily g)
    {v} (hv : PlacedAlong g a v) :
    SupportedInWindow v t (nest (g t) F) x B where
  dots r hr := by
    obtain ⟨j, hj, e⟩ := hr
    rw [hv.pins] at hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    rw [LabeledGerm.center_map] at e
    obtain rfl : t = i.center.2 := congrArg Prod.snd e
    obtain rfl : r = frameMap (g _) i.center.1 := congrArg Prod.fst e
    rw [frame_nest, image_comp]
    exact mem_image_of_mem _ (h.dots _ ⟨i, hi, rfl⟩)
  off := by
    rw [nest_applyUnary, frame_nest, image_comp]
    exact hv.off hg t _ h.off

lemma LocalWindow.placeAlong (h : LocalWindow P s a t f)
    {g : OpenUnit → Unary c d} (hg : OperationFamily g)
    (ct : Timed P s t)
    {v} (hv : ∀ z ∈ s, PlacedAlong g (a z) (v z)) :
    LocalWindow P s v t (fun z => nest (g (t z)) (f z)) := by
  obtain ⟨x, B, cB, hB⟩ := h.fits
  exact ⟨nest_wide (hg.reparam ⟨mapsTo_univ .., ct⟩) h.wide,
    x, B, cB, fun z hz => (hB z hz).placeAlong hg (hv z hz)⟩

end

/-! ## All-time views and movie lifts -/

/-- Window over a set of times, for a single movie. -/
abbrev View (a : Picture K N) (I : Set OpenUnit) (f : OpenUnit → Unary b c) :=
  LocalWindow openUnitInterval I (fun _ => a) id f

variable {f : OpenUnit → Unary b c}

section
variable {a : Picture K N}

lemma SupportedInWindow.all_dots {x : DecoratedTangle b} {B}
    (h : ∀ t, SupportedInWindow a t (f t) x B) {z} (hz : z ∈ a.centers) :
    z ∈ range (operationPathMap f) :=
  (mem_operationPathMap f).mpr (image_subset_range _ _ ((h _).dots _ hz))

lemma SupportedInWindow.down {t B} (h : SupportedInWindow a t (f t) x B)
    {v} (hv : PlacedAlong f v a) (hf : OperationFamily f)
    {r} (hr : r ∉ B) :
    CylinderMovie.slice t v.field r = x.field r := by
  rw [← hv.read hf]
  rw [← read_applyUnary (f t) x, read_cancel]
  exact h.off (by rintro ⟨u, hu, e⟩; exact hr ((((f t).placements ()).inj e) ▸ hu))

lemma SupportedInWindow.back_still {x : DecoratedTangle b} {B}
    (hw : ∀ t, SupportedInWindow a t (f t) x B)
    {v} (hv : PlacedAlong f v a) (hf : OperationFamily f)
    (ht : Admissible h (ambientWeight b) v) {r} (hr : r ∉ B) (t) :
    v.field (r, t) = still x (r, t) := by
  refine still_of_shots ht ?_ (.of_forall fun u => (hw u).down hv hf hr)
  rintro ⟨i, hi, e⟩
  have k := hv.pullback_eq.hit hi
  obtain ⟨u, hu, he⟩ := (hw t).dots (frameMap (f t) r)
    ⟨_, k, by rw [LabeledGerm.center_map, ← e]⟩
  exact hr ((((f t).placements ()).inj he) ▸ hu)

abbrev pullSlot (f : OpenUnit → Unary b c) (a : Picture K N) : Picture K M :=
  restriction (CylinderMovie.cylinder M) (operationPathMap f) (operationPathGauge f) a

namespace View
variable {p q : DecoratedTangle c} {a : Movie K p q}

lemma pullSlot_spec (h : View a.val univ f) : PlacedAlong f (pullSlot f a.val) a.val := by
  have hf : OperationFamily f := h.wide
  have hp := (hf.supported a).isRestriction a.admissible (operationPathGauge f)
  obtain ⟨x, B, _, hB⟩ := h.fits
  refine ⟨hp.pull_mark, (hp.labeledGerms.trans ?_).symm, fun y t r hr => ?_⟩
  · refine Algebra.KoszulSign.restrict_all ?_
    exact fun i hi => SupportedInWindow.all_dots (fun t => hB t trivial) ⟨i, hi, rfl⟩
  · exact ((hB t trivial).off (fun e => hr (image_subset_range _ _ e))).trans (frame_out _ x y hr)

end View

lemma startFilter_germ {P : OpenUnit → Prop} (h : ∀ᶠ t in startFilter, P t) :
    ∀ᶠ t in startFilter, ∀ᶠ u in 𝓝 t, P u := by
  obtain ⟨t, h⟩ := eventually_startFilter.mp h
  exact eventually_startFilter.mpr ⟨t, fun _ hu => (gt_mem_nhds hu).mono (fun u => h u)⟩

lemma endFilter_germ {P : OpenUnit → Prop} (h : ∀ᶠ t in endFilter, P t) :
    ∀ᶠ t in endFilter, ∀ᶠ u in 𝓝 t, P u := by
  obtain ⟨t, h⟩ := eventually_endFilter.mp h
  exact eventually_endFilter.mpr ⟨t, fun _ hu => (lt_mem_nhds hu).mono (fun u => h u)⟩

lemma PlacedAlong.back_still {v} (hv : PlacedAlong f v a)
    {F : Unary b c} {t} (he : ∀ᶠ u in 𝓝 t, f u = F)
    {p : DecoratedTangle c} (hx : applyUnary F x = p)
    (ha : ∀ r, a.field (r, t) = still p (r, t)) (r) :
    v.field (r, t) = still x (r, t) := by
  rw [← hv.field]
  exact pullSlot_still he x (by rw [hx]; exact ha _)

lemma View.exists_movie {p q : DecoratedTangle c} {a : Movie K p q}
    (hw : View a.val univ f) {F G : Unary b c}
    (hf : ∀ᶠ t in startFilter, f t = F) (hg : ∀ᶠ t in endFilter, f t = G)
    {x y : DecoratedTangle b} (hx : applyUnary F x = p) (hy : applyUnary G y = q) :
    ∃ v : Movie K x y, PlacedAlong f v.val a.val := by
  have d := hw.pullSlot_spec
  have h : OperationFamily f := hw.wide
  have ht := d.pullback_eq.admissible (h.supported a) a.admissible h.compatibleGauge
  refine ⟨⟨_, ht, ?_, ?_, ?_⟩, d⟩
  · exact ((startFilter_germ hf).and a.endCondition.initialSlice).mono
      (fun _ e => d.back_still e.1 hx e.2)
  · exact ((endFilter_germ hg).and a.endCondition.finalSlice).mono
      (fun _ e => d.back_still e.1 hy e.2)
  · obtain ⟨u, B, cB, hB⟩ := hw.fits
    filter_upwards [cB.compl_mem_cocompact, u.agree x] with r hr e t
    exact (SupportedInWindow.back_still (fun t => hB t trivial) d h ht hr t).trans
      (gaugePull_mono e)

section
variable {f : P.X → OpenUnit → Unary b c}
  {p q : P.X → DecoratedTangle c} {a : ∀ z, Movie K (p z) (q z)}
  {x y : P.X → DecoratedTangle b} {v : ∀ z, Movie K (x z) (y z)}

abbrev WindowFamily (P : OpenManifold k) (s : Set P.X)
    (a : P.X → Picture K N) (f : P.X → OpenUnit → Unary b c) :=
  LocalWindow (P.prod openUnitInterval) (Prod.fst ⁻¹' s) (a ∘ Prod.fst) Prod.snd (uncurry f)

lemma PictureFamily.pullbackFamily (ha : PictureFamily P s a)
    (hw : WindowFamily P s (fun z => (a z).val) f)
    {F G : P.X → Unary b c}
    (hf : ∀ᶠ t in startFilter, ∀ z ∈ s, f z t = F z)
    (hg : ∀ᶠ t in endFilter, ∀ z ∈ s, f z t = G z)
    (hx : ∀ z ∈ s, applyUnary (F z) (x z) = p z) (hy : ∀ z ∈ s, applyUnary (G z) (y z) = q z)
    (cx : DecoratedTangleFamilyOn P s x) (cy : DecoratedTangleFamilyOn P s y)
    (hd : ∀ z ∈ s, PlacedAlong (f z) (v z).val (a z).val) :
    PictureFamily P s v := by
  have hc : SmoothOperationPaths P s f := hw.wide
  have guide :
      PullbackFamily (U := CylinderMovie.cylinder M) P s (fun z => operationPathMap (f z))
        (fun z => (a z).val) :=
    ⟨fun z hz => (hc.operationFamily hz).supported (a z), hc.smoothOn,
      fun _ _ d _ _ z hz _ => (hd z hz).in_range (d z hz)⟩
  refine ⟨cx, cy, guide.diagramFamily (g := fun z => operationPathGauge (f z)) ha.regularFamily
      hc.compatibleGauge (fun z hz => (hd z hz).pullback_eq), ?_, ?_, ?_⟩
  · filter_upwards [startFilter_germ hf, ha.initialSlice] with t h e z hz
    exact (hd z hz).back_still (h.mono (fun _ e => e z hz)) (hx z hz) (e z hz)
  · filter_upwards [endFilter_germ hg, ha.finalSlice] with t h e z hz
    exact (hd z hz).back_still (h.mono (fun _ e => e z hz)) (hy z hz) (e z hz)
  · obtain ⟨u, B, cB, hB⟩ := hw.fits
    filter_upwards [cB.compl_mem_cocompact, cx.agree (DecoratedTangleFamilyOn.const u)] with r hr e
      z hz t
    exact (SupportedInWindow.back_still (fun t => hB (z, t) hz) (hd z hz) (hc.operationFamily hz)
      (v z).admissible hr t).trans (gaugePull_mono (e z hz).symm)

end

lemma View.interval {I} (h : View a I f) {l u} (hi : Icc l u ⊆ I) :
    View a (Icc l u) f :=
  h.mono hi

lemma View.has_regularSlice {p q : DecoratedTangle c} {a : Movie K p q} {I}
    (h : View a.val I f) {l} (hi : l ∈ I) (hl : CylinderMovie.Regular a.val l) :
    regularSlice a hl ∈ range (applyUnary (f l)) :=
  h.mem_range_of_slice hi rfl

lemma View.retime {p q : DecoratedTangle c} {a : Movie K p q} {I}
    (h : View a.val I f) {r} (hr : AdmissibleReparametrization r a.val) (hi : ∀ t, r t ∈ I) :
    View (pullTime r a.val) univ (f ∘ r) :=
  (h.reparam (Q := openUnitInterval) (u := univ) (r := r) ⟨fun t _ => hi t,
        fun t _ => (hr.smooth t).smoothGermWithin⟩).transfer
    (fun t _ => slice_pullTime (hr.smooth t))
    (fun _ _ _ => (hr.spec.centers hr.supported _).mp)

end

variable {l m u : OpenUnit} {p q : DecoratedTangle c} {a : Movie K p q}

lemma View.exists_binary {d} (h : View a.val (Icc l u) f)
    (ht : ThreeCuts a.val l m u d)
    {x y} (hx : applyUnary (f l) x = regularSlice a ht.low)
    (hy : applyUnary (f u) y = regularSlice a ht.high) :
    ∃ v : Movie K x y,
      PlacedAlong (f ∘ twoSpeedReparam l m u d) v.val (binaryClip a ht).val :=
  (h.retime ht.admissibleReparametrization (fun _ => twoSpeedTime_mem ht.lm ht.mu d _)).exists_movie
    (startFilter_bound.mono (fun _ e => congrArg f (twoSpeedTime_start _ _ _ ht.span e.le)))
    (endFilter_bound.mono (fun _ e => congrArg f (twoSpeedTime_finish _ _ _ ht.span e.le)))
    hx hy

lemma View.exists_clip (h : View a.val (Icc l u) f)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (le : l ≤ u)
    {x y} (hx : applyUnary (f l) x = regularSlice a hl)
    (hy : applyUnary (f u) y = regularSlice a hu) :
    ∃ v : Movie K x y, PlacedAlong (f ∘ clipReparam l u) v.val (clip a hl hu le).val :=
  h.exists_binary (flat_threeCuts hl hu le) hx hy

section

/-- Family over a set of (parameter,time) pairs. -/
abbrev WindowFamilyOn (P : OpenManifold k) (S : Set (P.X × OpenUnit))
    (a : P.X → Picture K N) (f : P.X → OpenUnit → Unary b c) :=
  LocalWindow (P.prod openUnitInterval) S (a ∘ Prod.fst) Prod.snd (uncurry f)

lemma WindowFamilyOn.view {S} {a : P.X → Picture K N} {f : P.X → OpenUnit → Unary b c}
    (h : WindowFamilyOn P S a f) {z} {I} (hi : ∀ t ∈ I, (z, t) ∈ S) :
    View (a z) I (f z) :=
  h.reparam (r := fun t => (z, t)) ⟨hi, fun _ _ => ((smoothAt_const _).pair
        smoothAt_id).smoothGermWithin⟩

lemma WindowFamilyOn.along {S} {a : P.X → Picture K N} {f : P.X → OpenUnit → Unary b c}
    (h : WindowFamilyOn P S a f) {t : P.X → OpenUnit} (ct : Timed P s t)
    (hi : ∀ z ∈ s, (z, t z) ∈ S) :
    LocalWindow P s a t (fun z => f z (t z)) :=
  h.reparam (r := fun z => (z, t z)) ⟨hi, fun z hz => smoothAt_id.smoothGermWithin.pair (ct z hz)⟩

variable {S : Set (P.X × OpenUnit)} {f : P.X → OpenUnit → Unary b c}
    {x y : P.X → DecoratedTangle b} {v : ∀ z, Movie K (x z) (y z)}
    {p q : P.X → DecoratedTangle c} {a : ∀ z, Movie K (p z) (q z)}
    {l m u : P.X → OpenUnit} {d : P.X → ℝ}

lemma twoSpeedReparam_joint (cl : Timed P s l) (cm : Timed P s m) (cu : Timed P s u)
    (cd : ∀ z ∈ s, SmoothGermWithin P R d s z) {z : P.X × OpenUnit} (hz : z.1 ∈ s)
    (lm : l z.1 ≤ m z.1) (mu : m z.1 ≤ u z.1) :
    SmoothGermWithin (P.prod openUnitInterval) openUnitInterval
      (fun z => twoSpeedReparam (l z.1) (m z.1) (u z.1) (d z.1) z.2) (Prod.fst ⁻¹' s) z := by
  have hv : SmoothGermWithin (P.prod openUnitInterval) P Prod.fst (Prod.fst ⁻¹' s) z :=
    smoothAt_fst.smoothGermWithin
  exact twoSpeedTime_smoothOn (P := P.prod openUnitInterval) hz
    ((cl _ hz).comp hv hz self_mem_nhdsWithin)
    ((cm _ hz).comp hv hz self_mem_nhdsWithin)
    ((cu _ hz).comp hv hz self_mem_nhdsWithin)
    lm mu
    ((cd _ hz).comp hv hz self_mem_nhdsWithin)
    ((pos_localDiffeo _).smoothAt.comp smoothAt_snd).smoothGermWithin

lemma fill_movie (a : ∀ z, Movie K (p z) (q z))
    {r t : ∀ z, z ∈ s → DecoratedTangle c}
    (k : ∀ z hz, Movie K (r z hz) (t z hz)) :
    ∃ r' t' : P.X → DecoratedTangle c, ∃ v : ∀ z, Movie K (r' z) (t' z),
      ∀ z hz, r z hz = r' z ∧ t z hz = t' z ∧ (v z).val = (k z hz).val := by
  choose r' t' v he using show ∀ z, ∃ r' t', ∃ v : Movie K r' t',
      ∀ hz, r z hz = r' ∧ t z hz = t' ∧ v.val = (k z hz).val from by
    intro z
    by_cases h : z ∈ s
    · exact ⟨_, _, k z h, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, a z, fun hz => (h hz).elim⟩
  exact ⟨_, _, _, he⟩

lemma PictureFamily.down_binary
    (ha : PictureFamily P s a) (hs : IsPreconnected s)
    (cl : Timed P s l) (cm : Timed P s m) (cu : Timed P s u)
    (cd : ∀ z ∈ s, SmoothGermWithin P R d s z)
    (hw : WindowFamilyOn P S (fun z => (a z).val) f)
    (hi : ∀ z ∈ s, ∀ t ∈ Icc (l z) (u z), (z, t) ∈ S)
    (ht : ∀ z ∈ s, ThreeCuts (a z).val (l z) (m z) (u z) (d z))
    (hx : ∀ z hz, applyUnary (f z (l z)) (x z) = regularSlice (a z) (ht z hz).low)
    (hy : ∀ z hz, applyUnary (f z (u z)) (y z) = regularSlice (a z) (ht z hz).high)
    (hv : ∀ z hz, PlacedAlong (f z ∘ twoSpeedReparam (l z) (m z) (u z) (d z))
      (v z).val (binaryClip (a z) (ht z hz)).val) :
    PictureFamily P s v := by
  obtain ⟨r, t, w, ew⟩ := fill_movie a (fun z hz => binaryClip (a z) (ht z hz))
  have rw : PictureFamily P s w :=
    ha.binary hs cl cm cu cd ht
      (fun z hz => (ew z hz).1) (fun z hz => (ew z hz).2.1)
      (fun z hz => (ew z hz).2.2)
  let pace z := twoSpeedReparam (l z) (m z) (u z) (d z)
  have pc : SmoothChangeOn (P.prod openUnitInterval) (P.prod openUnitInterval) (Prod.fst ⁻¹' s) S
      (fun z => (z.1, pace z.1 z.2)) :=
    ⟨fun z hz => hi _ hz _ (twoSpeedTime_mem (ht _ hz).lm (ht _ hz).mu _ _),
      fun z hz => smoothAt_fst.smoothGermWithin.pair
        (twoSpeedReparam_joint cl cm cu cd hz (ht _ hz).lm (ht _ hz).mu)⟩
  have pw : WindowFamily P s (fun z => (w z).val) (fun z => f z ∘ pace z) := by
    refine (hw.reparam pc).transfer ?_ ?_
    · intro z hz
      change CylinderMovie.slice _ (w z.1).val.field = _
      rw [(ew _ hz).2.2]
      exact slice_pullTime ((ht _ hz).admissibleReparametrization.smooth _)
    · intro z hz r
      change (_, _) ∈ (w z.1).val.centers → _
      rw [(ew _ hz).2.2]
      exact ((ht _ hz).admissibleReparametrization.spec.centers
          (ht _ hz).admissibleReparametrization.supported _).mp
  have px z hz := (hx z hz).trans (ew z hz).1
  have py z hz := (hy z hz).trans (ew z hz).2.1
  refine rw.pullbackFamily (F := fun z => f z (l z)) (G := fun z => f z (u z))
    pw ?_ ?_ px py ?_ ?_ (fun z hz => by rw [(ew z hz).2.2]; exact hv z hz)
  · exact startFilter_bound.mono fun _ e z hz => congrArg _ (twoSpeedTime_start _ _ _
        (ht z hz).span e.le)
  · exact endFilter_bound.mono fun _ e z hz => congrArg _ (twoSpeedTime_finish _ _ _
        (ht z hz).span e.le)
  · exact (hw.along cl (fun z hz => hi z hz _ ⟨le_rfl, (ht z hz).lm.trans (ht z hz).mu⟩)).takes_wide
      rw.start (fun z hz => congrArg DecoratedTangle.field (ew z hz).1) px
  · exact (hw.along cu (fun z hz => hi z hz _ ⟨(ht z hz).lm.trans (ht z hz).mu, le_rfl⟩)).takes_wide
      rw.finish (fun z hz => congrArg DecoratedTangle.field (ew z hz).2.1) py

lemma PictureFamily.down_clip
    (ha : PictureFamily P s a) (hs : IsPreconnected s)
    (cl : Timed P s l) (cu : Timed P s u)
    (hw : WindowFamilyOn P S (fun z => (a z).val) f)
    (hi : ∀ z ∈ s, ∀ t ∈ Icc (l z) (u z), (z, t) ∈ S)
    (hl : ∀ z ∈ s, CylinderMovie.Regular (a z).val (l z)) (hu : ∀ z ∈ s,
        CylinderMovie.Regular (a z).val (u z))
    (le : ∀ z ∈ s, l z ≤ u z)
    (hx : ∀ z hz, applyUnary (f z (l z)) (x z) = regularSlice (a z) (hl z hz))
    (hy : ∀ z hz, applyUnary (f z (u z)) (y z) = regularSlice (a z) (hu z hz))
    (hv : ∀ z hz, PlacedAlong (f z ∘ clipReparam (l z) (u z))
      (v z).val (clip (a z) (hl z hz) (hu z hz) (le z hz)).val) :
    PictureFamily P s v :=
  ha.down_binary hs cl cl cu (fun _ _ => (smoothAt_const _).smoothGermWithin) hw hi
    (fun z hz => flat_threeCuts (hl z hz) (hu z hz) (le z hz)) hx hy hv

end

lemma twoSpeedReparam_zero (hl : l ≤ m) (hu : m ≤ u) :
    twoSpeedReparam l m u 0 = clipReparam l u := by
  funext t
  apply Subtype.ext
  rw [twoSpeedReparam, twoSpeedTime_val hl hu, clipReparam_val (hl.trans hu), twoSpeedFunction]
  simp only [add_zero, one_mul, sub_zero]
  ring

lemma operationFamily_reparam (hl : l ≤ m) (hu : m ≤ u) (d)
    (hf : InsertionFamilyOn openUnitInterval (Icc l u) f) :
    OperationFamily (f ∘ twoSpeedReparam l m u d) :=
  hf.reparam
    ⟨fun _ _ => twoSpeedTime_mem hl hu d _,
      fun t _ => ((twoSpeedTime_smooth hl hu d _).comp (pos_localDiffeo t).smoothAt).smoothGermWithin⟩

lemma operationFamily_clipReparam (le : l ≤ u) (hf : InsertionFamilyOn openUnitInterval
      (Icc l u) f) :
    OperationFamily (f ∘ clipReparam l u) :=
  operationFamily_reparam le_rfl le _ hf

variable {y z : DecoratedTangle b}

structure CarriesOn (a : Movie K p q) (f : OpenUnit → Unary b c) (l u : OpenUnit)
    (v : Movie K x y) : Prop where
  low : CylinderMovie.Regular a.val l
  high : CylinderMovie.Regular a.val u
  le : l ≤ u
  start : applyUnary (f l) x = regularSlice a low
  finish : applyUnary (f u) y = regularSlice a high
  shows : PlacedAlong (f ∘ clipReparam l u) v.val (clip a low high le).val

lemma View.carriesOn (h : View a.val (Icc l u) f)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (le : l ≤ u)
    (hx : applyUnary (f l) x = regularSlice a hl)
    (hy : applyUnary (f u) y = regularSlice a hu) :
    ∃ v : Movie K x y, CarriesOn a f l u v :=
  let ⟨v, hv⟩ := h.exists_clip hl hu le hx hy
  ⟨v, hl, hu, le, hx, hy, hv⟩

lemma View.has_clip (h : View a.val (Icc l u) f)
    (hl : CylinderMovie.Regular a.val l) (hu : CylinderMovie.Regular a.val u) (le : l ≤ u) :
    ∃ x y : DecoratedTangle b, ∃ v : Movie K x y, CarriesOn a f l u v := by
  obtain ⟨x, hx⟩ := h.has_regularSlice ⟨le_rfl, le⟩ hl
  obtain ⟨y, hy⟩ := h.has_regularSlice ⟨le, le_rfl⟩ hu
  exact ⟨x, y, h.carriesOn hl hu le hx hy⟩

lemma CarriesOn.unique {v v' : Movie K x y} (hv : CarriesOn a f l u v)
    (hv' : CarriesOn a f l u v') (hf : InsertionFamilyOn openUnitInterval (Icc l u) f) :
    v = v' :=
  Subtype.ext (hv.shows.inject hv'.shows (operationFamily_clipReparam hv.le hf))

lemma CarriesOn.congr {v : Movie K x y} (hv : CarriesOn a f l u v)
    {g} (he : EqOn f g (Icc l u)) :
    CarriesOn a g l u v := by
  refine ⟨hv.low, hv.high, hv.le, ?_, ?_, ?_⟩
  · rw [← he ⟨le_rfl, hv.le⟩, hv.start]
  · rw [← he ⟨hv.le, le_rfl⟩, hv.finish]
  · rw [← show f ∘ clipReparam l u = g ∘ clipReparam l u from
      funext fun t => he (twoSpeedTime_mem le_rfl hv.le _ _)]
    exact hv.shows

theorem View.cleave [HasMovieOperations] {v : Movie K x z}
    (hw : View a.val (Icc l u) f)
    (hv : CarriesOn a f l u v)
    {v₁ : Movie K x y} (h₁ : CarriesOn a f l m v₁)
    {v₂ : Movie K y z} (h₂ : CarriesOn a f m u v₂) :
    ∃ w : Movie K x z,
      Motion h (ambientWeight b) v.val w.val ∧
      SignedPermutation w.val (intervalSign a.val l u * (intervalSign a.val m u *
            intervalSign a.val l m))
        (splice v₂ v₁).val := by
  have ht r := show ThreeCuts a.val l m u (transition r) from
    ⟨h₁.le, h₂.le, transition_span _, hv.low, h₁.high, hv.high⟩
  choose w dw using fun r => hw.exists_binary (ht r) hv.start hv.finish
  have wp : WindowFamilyOn R (Prod.snd ⁻¹' Icc l u) (fun _ => a.val) (fun _ => f) :=
    hw.reparam (Q := R.prod openUnitInterval) (r := Prod.snd) ⟨fun _ h => h, fun _ _ => smoothAt_snd.smoothGermWithin⟩
  have rw : PictureFamily R unitIntervalSet w :=
    (PictureFamily.const a).down_binary (show IsPreconnected unitIntervalSet from isPreconnected_Icc)
      (timed_const _) (timed_const _) (timed_const _) transition_change.smooth
      wp (fun _ _ _ h => h) (fun r _ => ht r) (fun _ _ => hv.start)
      (fun _ _ => hv.finish) (fun r _ => dw r)
  have D {r e} (he : transition r = e) (ht' : ThreeCuts a.val l m u e) :
      PlacedAlong (f ∘ twoSpeedReparam l m u e) (w r).val (binaryClip a ht').val := by
    subst e
    exact dw r
  have d0 := D transition_zero (transition_zero ▸ ht 0)
  rw [twoSpeedReparam_zero h₁.le h₂.le, binaryClip_zero] at d0
  refine ⟨w 1, ?_, ?_⟩
  · rw [hv.shows.inject d0 (operationFamily_clipReparam hv.le hw.wide)]
    exact rw.motion
  have t1 : ThreeCuts a.val l m u 1 := transition_one ▸ ht 1
  have r1 := operationFamily_reparam h₁.le h₂.le 1 hw.wide
  have se : ∀ᶠ t in 𝓝 midTime, (f ∘ twoSpeedReparam l m u 1) t = f m :=
    (twoSpeedReparam_mid h₁.le h₂.le).mono (fun _ h => congrArg _ h)
  refine (D transition_one t1).inject_reorderPins ?_ r1 (binaryClip_one a t1)
  refine placeAlong_spliced (v := (clip a t1.mid t1.high t1.mu).val)
    (w := (clip a t1.low t1.mid t1.lm).val) r1 ?_ (splice_spec v₂ v₁) ?_ ?_ ?_
  · exact se.mono fun _ h => h.trans se.self_of_nhds.symm
  · rw [se.self_of_nhds, h₁.finish]
    exact splice_spec ..
  · rw [show (f ∘ twoSpeedReparam l m u 1) ∘ lower = f ∘ clipReparam l m from
      funext fun t => congrArg f (twoSpeedReparam_lower h₁.le h₂.le t)]
    exact h₁.shows
  · rw [show (f ∘ twoSpeedReparam l m u 1) ∘ upper = f ∘ clipReparam m u from
      funext fun t => congrArg f (twoSpeedReparam_upper h₁.le h₂.le t)]
    exact h₂.shows

abbrev clipTime (l u : OpenUnit) := twoSpeedTime l l u 0

lemma clipTime_zero (l u) : clipTime l u 0 = l :=
  twoSpeedTime_start _ _ _ ⟨le_rfl, zero_le_one⟩ (by norm_num)

lemma clipTime_one (l u) : clipTime l u 1 = u :=
  twoSpeedTime_finish _ _ _ ⟨le_rfl, zero_le_one⟩ (by norm_num)

lemma clipTime_change (le : l ≤ u) :
    SmoothChangeOn R openUnitInterval unitIntervalSet (Icc l u) (clipTime l u) :=
  ⟨fun _ _ => twoSpeedTime_mem le_rfl le _ _,
    fun _ _ => (twoSpeedTime_smooth le_rfl le _ _).smoothGermWithin⟩

lemma constantNearEnds_clipTime {X : Type*} (f : OpenUnit → X) (l u) :
    ConstantNearEnds (f ∘ clipTime l u) := by
  have e : (0 : ℝ) ∈ unitIntervalSet := ⟨le_rfl, zero_le_one⟩
  constructor
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/6))]
      with t ht
    rw [comp_apply, comp_apply, clipTime_zero]
    exact congrArg f (twoSpeedTime_start _ _ _ e ht.le)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : 5/6 < (1 : ℝ)))]
      with t ht
    rw [comp_apply, comp_apply, clipTime_one]
    exact congrArg f (twoSpeedTime_finish _ _ _ e ht.le)

def restrictPath (le : l ≤ u) (hf : InsertionFamilyOn openUnitInterval (Icc l u) f) :
    OperationPath (f l) (f u) :=
  ⟨f ∘ clipTime l u, congrArg f (clipTime_zero ..), congrArg f (clipTime_one ..),
    hf.reparam (clipTime_change le)⟩

lemma restrictPath_constantNearEnds (le : l ≤ u) (hf : InsertionFamilyOn openUnitInterval
      (Icc l u) f) :
    ConstantNearEnds (restrictPath le hf).curve :=
  constantNearEnds_clipTime ..

abbrev restrictMovingSlot [HasMovieOperations] (le : l ≤ u)
    (hf : InsertionFamilyOn openUnitInterval (Icc l u) f)
    (v : Movie K x y) : Movie K (applyUnary (f l) x) (applyUnary (f u) y) :=
  placeAlong (restrictPath le hf) (restrictPath_constantNearEnds ..) v

lemma restrictMovingSlot_spec [HasMovieOperations] (le : l ≤ u)
    (hf : InsertionFamilyOn openUnitInterval (Icc l u) f)
    (v : Movie K x y) :
    PlacedAlong (f ∘ clipReparam l u) v.val (restrictMovingSlot le hf v).val :=
  placeAlong_spec (restrictPath le hf) (restrictPath_constantNearEnds ..) v

lemma CarriesOn.restrictMovingSlot_eq [HasMovieOperations] {v : Movie K x y}
    (hv : CarriesOn a f l u v) (hf : InsertionFamilyOn openUnitInterval (Icc l u) f) :
    (restrictMovingSlot hv.le hf v).val = (clip a hv.low hv.high hv.le).val :=
  (restrictMovingSlot_spec ..).unique (operationFamily_clipReparam hv.le hf) hv.shows

lemma CarriesOn.widen [HasMovieOperations] {v : Movie K x y}
    (hv : CarriesOn a f l u v)
    {k : OpenUnit → Unary b d} (hk : InsertionFamilyOn openUnitInterval (Icc l u) k)
    {g : OpenUnit → Unary d c} (hg : InsertionFamilyOn openUnitInterval (Icc l u) g)
    (he : ∀ t ∈ Icc l u, nest (g t) (k t) = f t) :
    CarriesOn a g l u (restrictMovingSlot hv.le hk v) := by
  have hb := hv.congr (g := fun t => nest (g t) (k t)) (fun _ h => (he _ h).symm)
  refine ⟨hv.low, hv.high, hv.le, hb.start, hb.finish, ?_⟩
  have dg := restrictMovingSlot_spec hv.le hg (restrictMovingSlot hv.le hk v)
  have d :=
    (restrictMovingSlot_spec ..).trans dg (operationFamily_clipReparam hv.le hk)
      (operationFamily_clipReparam hv.le hg)
  rw [hb.shows.unique (operationFamily_clipReparam hv.le (nest_wide hg hk)) d]
  exact dg

lemma CarriesOn.extend {v : Movie K x y} (hv : CarriesOn a f l u v)
    (hf : InsertionFamilyOn openUnitInterval (Icc l u) f)
    {g : OpenUnit → Unary c d} (hg : OperationFamily g)
    {r s} {w : Movie K r s} (hw : PlacedAlong g a.val w.val) :
    CarriesOn w (fun t => nest (g t) (f t)) l u v where
  low := hw.regular hg hv.low
  high := hw.regular hg hv.high
  le := hv.le
  start := by rw [nest_applyUnary,hv.start,hw.regularSlice_eq hg]
  finish := by rw [nest_applyUnary,hv.finish,hw.regularSlice_eq hg]
  shows :=
    hv.shows.trans (hw.clips hg _ _ _) (operationFamily_clipReparam hv.le hf)
      (hg.reparam_openUnit (flat_threeCuts hv.low hv.high hv.le).admissibleReparametrization.smooth)

lemma View.extend {I} (h : View a.val I f)
    {g : OpenUnit → Unary c d} (hg : OperationFamily g)
    {r s : DecoratedTangle d} {w : Movie K r s} (hw : PlacedAlong g a.val w.val) :
    View w.val I (fun t => nest (g t) (f t)) :=
  h.placeAlong hg (fun _ _ => smoothAt_id.smoothGermWithin) (fun _ _ => hw)

variable {p' q' : DecoratedTangle c} {w : Movie K p' q'} {r : OpenUnit → OpenUnit}

lemma TimePullback.view (hs : TimePullback r a.val w.val) {I J : Set OpenUnit} (hi : MapsTo r I J)
    (h : View w.val J f) :
    View a.val I (f ∘ r) :=
  (h.reparam (Q := openUnitInterval) ⟨hi, fun _ _ => (hs.admissibleReparametrization.smooth
          _).smoothGermWithin⟩).transfer
    (fun _ _ => (hs.slice_eq _).symm)
    (fun _ _ _ => (hs.pullback_eq.centers hs.admissibleReparametrization.supported _).mp)

lemma CarriesOn.timePullback {v : Movie K x y} (hv : CarriesOn a (f ∘ r) l u v)
    (hs : TimePullback r a.val w.val) :
    CarriesOn w f (r l) (r u) v where
  low := hs.regular hv.low
  high := hs.regular hv.high
  le := hs.mono.monotone hv.le
  start := hv.start.trans (hs.regularSlice_eq hv.low).symm
  finish := hv.finish.trans (hs.regularSlice_eq hv.high).symm
  shows := by
    have e : (f ∘ r) ∘ clipReparam l u = f ∘ clipReparam (r l) (r u) :=
      funext fun t => congrArg f (hs.aff hv.le t)
    rw [← e, hs.clip_eq hv.low hv.high hv.le]
    exact hv.shows

lemma View.reorderPins {I} (h : View a.val I f) {a' : Movie K p q}
    {c} (e : SignedPermutation a.val c a'.val) :
    View a'.val I f :=
  h.transfer (fun _ _ => by rw [← e.1]) (fun _ _ _ ht => e.centers.symm ▸ ht)

lemma View.carriesOn_reorderPins (h : View a.val (Icc l u) f) {a' : Movie K p q}
    {c} (e : SignedPermutation a.val c a'.val) {v : Movie K x y}
    (hv : CarriesOn a f l u v)
    {d r}
    (hd : ViaZ (lowPins a.val l) (lowPins a'.val l) d)
    (hr : ViaZ (lowPins a.val u) (lowPins a'.val u) r) :
    ∃ v' : Movie K x y, CarriesOn a' f l u v' ∧
      ∃ c', SignedPermutation v.val c' v'.val ∧
        intervalSign a.val l u * (c' * d) = r * intervalSign a'.val l u := by
  obtain ⟨c', he, hc⟩ := e.clip_change hv.low hv.high hv.le hd hr
  obtain ⟨v', hv'⟩ := (h.reorderPins e).carriesOn (e.good hv.low) (e.good hv.high) hv.le
    (hv.start.trans (e.snapshot_eq hv.low))
    (hv.finish.trans (e.snapshot_eq hv.high))
  exact ⟨v', hv', c',
    hv.shows.inject_reorderPins hv'.shows (operationFamily_clipReparam hv.le h.wide) he, hc⟩

lemma CarriesOn.pins_nil {v : Movie K x y}
    (hv : CarriesOn a f l u v)
    (he : ∀ z ∈ a.val.centers, z ∉ slab N l u) :
    v.val.labeledGerms = [] :=
  List.map_eq_nil_iff.mp (hv.shows.pins.symm.trans (clip_pins_nil _ _ _ _ he))

lemma misses_slab (ha : ∀ t ∈ Icc l u, CylinderMovie.Regular a.val t) :
    ∀ z ∈ a.val.centers, z ∉ slab N l u :=
  fun _ hz ht => (ha _ ht).no_tip hz rfl

lemma View.carriesOn_smooth (h : View a.val (Icc l u) f)
    {v : Movie K x y} (hv : CarriesOn a f l u v)
    (ha : ∀ t ∈ Icc l u, CylinderMovie.Regular a.val t) :
    ∃ j : ObjectPath x y, ConstantNearEnds j.curve ∧ Traces (j.curve ∘ Subtype.val) v.val ∧
      ∀ t, applyUnary (f (clipTime l u t)) (j.curve t) =
        regularSlice a (ha _ (twoSpeedTime_mem le_rfl hv.le 0 t)) := by
  have hst (t : ℝ) : clipTime l u t ∈ Icc l u := twoSpeedTime_mem le_rfl hv.le _ _
  choose r hr using fun t => h.has_regularSlice (hst t) (ha _ (hst t))
  have w : DecoratedTangleFamilyOn R unitIntervalSet r :=
    (h.reparam (clipTime_change hv.le)).takes_wide
      ((PictureFamily.const a).regularSlice_wide (clipTime_change hv.le).smooth
        (fun t _ => ha _ (hst t)) (fun _ _ => rfl))
      (fun _ _ => rfl) (fun t _ => hr t)
  have e {w t} (ht : clipTime l u t = w) {z} {hw : CylinderMovie.Regular a.val w}
      (hz : applyUnary (f w) z = regularSlice a hw) :
      r t = z := by
    subst w
    exact applyUnary_injective _ ((hr t).trans hz.symm)
  have sj : ConstantNearEnds r :=
    ⟨(constantNearEnds_clipTime id l u).1.mono (fun _ ht => e ht (hr _)),
      (constantNearEnds_clipTime id l u).2.mono (fun _ ht => e ht (hr _))⟩
  refine ⟨⟨r, e (clipTime_zero ..) hv.start, e (clipTime_one ..) hv.finish, w⟩, sj,
    ⟨hv.pins_nil (misses_slab ha), ?_⟩, hr⟩
  intro t
  rw [← hv.shows.read (operationFamily_clipReparam hv.le h.wide)]
  have sl : CylinderMovie.slice t (clip a hv.low hv.high hv.le).val.field =
      (applyUnary (f (clipTime l u t)) (r t)).field := by
    rw [hr]
    exact slice_pullTime ((flat_threeCuts hv.low hv.high hv.le).admissibleReparametrization.smooth
        t)
  rw [sl]
  exact read_applyUnary ..

lemma Traces.regular {j : OpenUnit → DecoratedTangle c} (h : Traces j a.val) (t) :
    CylinderMovie.Regular a.val t :=
  fun r => regular_of_slice _
    (by rintro ⟨_, hm, _⟩; rw [h.pins] at hm; contradiction)
    _ (congrFun (h.slices t) r)

lemma Traces.regularSlice_eq {j : OpenUnit → DecoratedTangle c} (h : Traces j a.val) (t) :
    regularSlice a (h.regular t) = j t :=
  DecoratedTangle.ext (h.slices t)

lemma frame_self (c : Background h N) :
    frameMap (selfOp c) = id := by rfl

lemma placedAlong_self (a : Movie K p q) :
    PlacedAlong (fun _ => selfOp c) a.val a.val := by
  have e : operationPathMap (fun _ => selfOp c) = id :=
    funext fun z => Prod.ext (congrFun (frame_self c) z.1) rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact gaugePull_id _
  · rw [e, LabeledGerm.map_id, List.map_id]
  · intro _ _ r hr
    exact (hr ⟨r, congrFun (frame_self c) r⟩).elim

lemma carriesOn_self (a : Movie K p q) (hl : CylinderMovie.Regular a.val l)
    (hu : CylinderMovie.Regular a.val u) (le : l ≤ u) :
    CarriesOn a (fun _ => selfOp c) l u (clip a hl hu le) :=
  ⟨hl, hu, le, rfl, rfl, placedAlong_self _⟩

lemma view_self (a : Movie K p q) (I) :
    View a.val I (fun _ => selfOp c) := by
  obtain ⟨B, cB, hB⟩ := mem_cocompact.mp a.endCondition.off
  refine ⟨.const _, p, _, cB.union ((finite_dots a.val).image Prod.fst).isCompact, fun t _ => ?_⟩
  change SupportedInWindow a.val t (selfOp c) p _
  constructor
  · rw [frame_self, image_id]
    exact fun r hr => Or.inr ⟨_, hr, rfl⟩
  · rw [frame_self, image_id]
    intro r hr
    exact (gaugePull_mono (hB (fun e => hr (Or.inl e)) t)).trans
      (congrFun (still_slice p t) r)

end

end OAI.Geometry.Skein.CylinderMovie
