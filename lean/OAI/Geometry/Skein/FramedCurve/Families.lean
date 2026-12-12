import OAI.Geometry.Skein.FramedCurve.Arcs

/-!
Local parametrizations describe smooth families of ribbons and their isotopies.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {k l m n : ℕ}
variable {P : OpenManifold k} {Q : OpenManifold l} {M : OpenManifold m} {N : OpenManifold n}

lemma imm_over {f} {z : P.X × M.X} (h : SmoothAt (P.prod M) N f z)
    (i : ImmersionAt M N (fun y => f (z.1, y)) z.2) :
    ImmersionAt (P.prod M) (P.prod N) («over» f) z := by
  rcases z with ⟨p, x⟩
  refine ⟨h.graph, (injective_iff_map_eq_zero _).mpr ?_⟩
  rintro ⟨u, v⟩ e
  rw [h.d_over] at e
  obtain rfl : u = 0 := congrArg Prod.fst e
  have ee : derivAt (P.prod M) N f (p, x) (0, v) = 0 := congrArg Prod.snd e
  rw [← h.d_slice] at ee
  obtain rfl := i.inj (ee.trans (map_zero _).symm)
  rfl

lemma imm_slice {f : P.X × M.X → N.X} {z}
    (i : ImmersionAt (P.prod M) (P.prod N) («over» f) z) :
    ImmersionAt M N (fun y => f (z.1, y)) z.2 := by
  rcases z with ⟨p, x⟩
  have h : SmoothAt (P.prod M) N f (p, x) := i.smoothAt.snd
  refine ⟨h.slice, ?_⟩
  intro u v e
  have p : ((0, u) : ModelSpace P × ModelSpace M) = (0, v) := i.inj (by
    rw [h.d_over, h.d_over, ← h.d_slice, ← h.d_slice, e])
  exact congrArg Prod.snd p

abbrev total {X Y : Type*} (s : Set X) (U : X → Set Y) : Set (X × Y) :=
  {z | z.1 ∈ s ∧ z.2 ∈ U z.1}

/-- Family of interior points. -/
def LocalFamilyParametrization (P : OpenManifold k) (M : OpenManifold m) (s : Set P.X)
    (U : P.X → Set M.X) (z : P.X × M.X) :
    Prop :=
  ∃ (f : P.X × ℝ → M.X) (a : ℝ), f (z.1, a) = z.2 ∧
    ImmersionAt (P.prod R) (P.prod M) («over» f) (z.1, a) ∧
    map («over» f) (fiberNhds s (z.1, a)) = 𝓝[total s U] z

section
variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
variable {s : Set A} {U : A → Set Y} {f : A × X → Y}

lemma fiber_slice {p : A} {x : X} (hp : p ∈ s)
    (ct : ContinuousAt f (p, x))
    (e : map («over» f) (fiberNhds s (p, x)) = 𝓝[total s U] («over» f (p, x))) :
    map (fun y => f (p, y)) (𝓝 x) = 𝓝[U p] (f (p, x)) := by
  apply le_antisymm
  · apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ct.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
    have h : ∀ᶠ y in fiberNhds s (p, x), «over» f y ∈ total s U := e.le self_mem_nhdsWithin
    exact ((tends_slice hp).eventually h).mono fun _ h => h.2
  have q : Tendsto (Prod.mk p) (𝓝[U p] (f (p, x))) (𝓝[total s U] («over» f (p, x))) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
      fun _ h => ⟨hp, h⟩
  intro v hv
  have h : ∀ᶠ z in fiberNhds s (p, x), («over» f z).1 = p → («over» f z).2 ∈ v := by
    have t : Tendsto Prod.snd (fiberNhds s (p, x)) (𝓝 x) :=
      continuous_snd.continuousWithinAt
    filter_upwards [t hv]
    rintro ⟨q, y⟩ g rfl
    exact g
  have g : ∀ᶠ z in 𝓝[total s U] («over» f (p, x)), z.1 = p → z.2 ∈ v := e.ge h
  exact (q.eventually g).mono fun _ r => r rfl

lemma fiber_pull {t : Set B} {p : B} {x : X} {r : B → A}
    (hr : Tendsto r (𝓝[t] p) (𝓝[s] (r p)))
    (ct : ContinuousAt f (r p, x))
    (e : map («over» f) (fiberNhds s (r p, x)) = 𝓝[total s U] («over» f (r p, x))) :
    map («over» (fun z : B × X => f (r z.1, z.2))) (fiberNhds t (p, x)) =
      𝓝[total t (U ∘ r)] (p, f (r p, x)) := by
  apply le_antisymm
  · have q : Tendsto (fun z => (r z.1, z.2)) (fiberNhds t (p, x)) (fiberNhds s (r p, x)) := by
      have h : Tendsto (fun z => r z.1) (fiberNhds t (p, x)) (𝓝[s] (r p)) := hr.comp
        (continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun _ => id)
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((h.mono_right nhdsWithin_le_nhds).prodMk_nhds continuous_snd.continuousWithinAt)
        (h self_mem_nhdsWithin)
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact Tendsto.prodMk_nhds continuous_fst.continuousWithinAt
        (ct.tendsto.comp (q.mono_right nhdsWithin_le_nhds))
    have h : ∀ᶠ z in fiberNhds s (r p, x), «over» f z ∈ total s U := e.le self_mem_nhdsWithin
    exact ((q.eventually h).and eventually_mem_nhdsWithin).mono fun _ h => ⟨h.2, h.1.2⟩
  let L := 𝓝[total t (U ∘ r)] (p, f (r p, x))
  have a : Tendsto Prod.fst L (𝓝[t] p) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun _ h => h.1
  have b : Tendsto (fun z => r z.1) L (𝓝[s] (r p)) := hr.comp a
  have c : Tendsto (fun z => (r z.1, z.2)) L (𝓝[total s U] («over» f (r p, x))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (b.mono_right nhdsWithin_le_nhds).prodMk_nhds continuous_snd.continuousWithinAt
    exact ((b.eventually eventually_mem_nhdsWithin).and eventually_mem_nhdsWithin).mono
      fun _ h => ⟨h.1, h.2.2⟩
  rw [← e] at c
  intro v hv
  rw [mem_map, fiberNhds, show Prod.fst ⁻¹' t = t ×ˢ (univ : Set X) from
    ext fun _ => (and_iff_left trivial).symm, nhdsWithin_prod_eq, nhdsWithin_univ] at hv
  obtain ⟨u, hu, w, hw, h⟩ := mem_prod_iff.mp hv
  have ht : «over» f '' (Prod.snd ⁻¹' w) ∈ map («over» f) (fiberNhds s (r p, x)) :=
    image_mem_map (continuous_snd.continuousWithinAt hw)
  filter_upwards [a hu, c ht]
  rintro ⟨q, y⟩ hq ⟨⟨_, z⟩, hz, e⟩
  change _ = (r q, y) at e
  cases e
  exact h (show (q, z) ∈ u ×ˢ w from ⟨hq, hz⟩)

end

namespace LocalFamilyParametrization

variable {s : Set P.X} {U : P.X → Set M.X} {z : P.X × M.X}

lemma interiorPoint (h : LocalFamilyParametrization P M s U z) (hp : z.1 ∈ s) :
    InteriorPoint M (U z.1) z.2 := by
  rcases z with ⟨p, x⟩
  obtain ⟨f, a, e, i, q⟩ := h
  change f (p, a) = x at e
  subst x
  exact ⟨_, _, rfl, imm_slice i, fiber_slice hp i.smoothAt.snd.continuous q⟩

lemma congr (h : LocalFamilyParametrization P M s U z) {t W}
    (e : s =ᶠ[𝓝 z.1] t) (q : total s U =ᶠ[𝓝 z] total t W) :
    LocalFamilyParametrization P M t W z := by
  obtain ⟨f, a, d, i, h⟩ := h
  have w : (Prod.fst ⁻¹' s) =ᶠ[𝓝 (z.1, a)] (Prod.fst ⁻¹' t) :=
    e.comp_tendsto continuous_fst.continuousAt
  exact ⟨f,a,d,i,by rw [fiberNhds,← nhdsWithin_eq_iff_eventuallyEqSet.mpr q,
    ← nhdsWithin_eq_iff_eventuallyEqSet.mpr w]; exact h⟩

lemma pull {p : Q.X} {t r} (hr : SmoothAt Q P r p)
    (rt : ∀ᶠ y in 𝓝[t] p, r y ∈ s) {x} (h : LocalFamilyParametrization P M s U (r p, x)) :
    LocalFamilyParametrization Q M t (U ∘ r) (p, x) := by
  obtain ⟨f, a, e, i, q⟩ := h
  change f (r p, a) = x at e
  subst x
  have g : SmoothAt (Q.prod R) (P.prod R) (fun z => (r z.1, z.2)) (p, a) :=
    (smoothAt_fst.comp_smoothMap hr).pair smoothAt_snd
  have d := imm_slice i
  exact ⟨_, a, rfl, imm_over (g.comp_smoothMap i.smoothAt.snd) d,
    fiber_pull (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hr.continuous.continuousWithinAt rt) i.smoothAt.snd.continuous q⟩

lemma map (h : LocalFamilyParametrization P M s U z) {g : P.X × M.X → N.X}
    (i : ImmersionAt (P.prod M) (P.prod N) («over» g) z)
    {W} (q : _root_.Filter.map («over» g) (𝓝[total s U] z) = 𝓝[total s W] («over» g z)) :
    LocalFamilyParametrization P N s W («over» g z) := by
  obtain ⟨f, a, e, j, r⟩ := h
  have ez : «over» f (z.1, a) = z := Prod.ext rfl e
  refine ⟨g ∘ «over» f, a, congrArg g ez, ImmersionAt.comp (ez.symm ▸ i) j, ?_⟩
  change Filter.map («over» g ∘ «over» f) (fiberNhds s (z.1, a)) = _
  rw [← map_map, r, q]

lemma const {u} (h : InteriorPoint M u z.2) : LocalFamilyParametrization P M s (fun _ => u) z := by
  rcases z with ⟨p, x⟩
  obtain ⟨f, a, e, i, q⟩ := h
  change f a = x at e
  subst x
  refine ⟨_, a, rfl, imm_over (smoothAt_snd.comp_smoothMap i.smoothAt) i, ?_⟩
  change Filter.map (fun z => (id z.1, f z.2)) (fiberNhds s (p, a)) = 𝓝[s ×ˢ u] _
  rw [fiberNhds, show Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) from
    ext fun _ => (and_iff_left trivial).symm, nhdsWithin_prod_eq,
    nhdsWithin_univ, ← prod_map_map_eq, map_id, q, nhdsWithin_prod_eq]

end LocalFamilyParametrization

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {k l m n : ℕ}
variable {P : OpenManifold k} {Q : OpenManifold l} {M : OpenManifold m} {N : OpenManifold n}

/-- Family of links over s, typically compact. -/
structure RibbonFamily (P : OpenManifold k) (M : OpenManifold m) (s : Set P.X) (U : P.X → Set M.X)
    (v : P.X × M.X → ModelSpace M) : Prop where
  compact : IsCompact (total s U)
  localFamilyParametrization : ∀ z ∈ total s U, LocalFamilyParametrization P M s U z
  along : ∀ z ∈ total s U, VelocityAlong (P.prod M) M Prod.snd v (total s U) z
  out : ∀ z ∈ total s U, v z ∉ tangent M (U z.1) z.2

abbrev Ribbon.SmoothFamily (P : OpenManifold k) (s : Set P.X) (a : P.X → Ribbon M) : Prop :=
  RibbonFamily P M s (fun p => (a p).s) (fun z => (a z.1).v z.2)

section
variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [T2Space A] {s : Set A} {U : A → Set X}

lemma compact_pull (h : IsCompact (total s U)) {t : Set B} (ct : IsCompact t)
    {r : B → A} (hr : ContinuousOn r t) (rt : MapsTo r t s) :
    IsCompact (total t (U ∘ r)) := by
  have g : ContinuousOn (fun z : B × (A × X) => (r z.1, z.2.1)) (t ×ˢ total s U) :=
    (hr.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      continuous_snd.fst.continuousOn
  have := isCompact_iff_compactSpace.mp (ct.prod h)
  have l := ((isClosed_eq g.domRestrict.fst g.domRestrict.snd).isCompact.image
    (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd))
  convert l using 1
  apply Subset.antisymm
  · rintro ⟨b, x⟩ ⟨hb, hx⟩
    exact ⟨⟨(b, r b, x), hb, rt hb, hx⟩, rfl, rfl⟩
  · rintro _ ⟨⟨⟨b, a, x⟩, hb, _, hx⟩, e, rfl⟩
    change r b = a at e
    subst a
    exact ⟨hb, hx⟩

lemma compact_slice (h : IsCompact (total s U)) {p} (hp : p ∈ s) :
    IsCompact (U p) := by
  convert (h.inter_right (isClosed_singleton (X := A) (x := p) |>.preimage continuous_fst)).image
    continuous_snd using 1
  apply Subset.antisymm
  · exact fun x hx => ⟨(p, x), ⟨⟨hp, hx⟩, rfl⟩, rfl⟩
  · rintro _ ⟨⟨_, x⟩, ⟨⟨_, hx⟩, e⟩, rfl⟩
    cases e; exact hx

end

namespace RibbonFamily
variable {s : Set P.X} {U : P.X → Set M.X} {v : P.X × M.X → ModelSpace M} {p : P.X}

lemma interiorPoint (h : RibbonFamily P M s U v) (hp : p ∈ s) :
    ∀ x ∈ U p, InteriorPoint M (U p) x :=
  fun x hx => (h.localFamilyParametrization (p, x) ⟨hp, hx⟩).interiorPoint hp

lemma transverseField [T2Space P.X] (h : RibbonFamily P M s U v) (hp : p ∈ s) :
    TransverseField M (U p) (fun x => v (p, x)) :=
  ⟨⟨compact_slice h.compact hp, fun x hx => Or.inl (h.interiorPoint hp x hx)⟩,
    fun x hx => (h.along (p, x) ⟨hp, hx⟩).pre smoothAt_slice.smoothGermWithin hx
      (eventually_mem_nhdsWithin.mono fun _ hy => ⟨hp, hy⟩),
    fun x hx => h.out (p, x) ⟨hp, hx⟩⟩

lemma congr (h : RibbonFamily P M s U v) {W w} (e : EqOn U W s)
    (g : EqOn v w (total s U)) : RibbonFamily P M s W w := by
  have q : total s U = total s W := by
    ext ⟨p, x⟩
    exact and_congr_right fun hp => by change x ∈ U p ↔ x ∈ W p; rw [e hp]
  refine ⟨q ▸ h.compact, ?_, ?_, ?_⟩
  · exact fun z hz => (h.localFamilyParametrization z (q.symm ▸ hz)).congr EventuallyEq.rfl
      (Eventually.of_forall fun _ => by rw [q])
  · rw [← q]
    exact fun z hz => (h.along z hz).congr EventuallyEq.rfl
      (eventually_mem_nhdsWithin.mono fun _ hz => g hz)
  · intro z hz
    rw [← q] at hz
    rw [← e hz.1, ← g hz]
    exact h.out z hz

lemma pull [T2Space P.X] (h : RibbonFamily P M s U v)
    {t : Set Q.X} (ct : IsCompact t) {r} (hr : ∀ p ∈ t, SmoothAt Q P r p)
    (rt : MapsTo r t s) :
    RibbonFamily Q M t (U ∘ r) (fun z => v (r z.1, z.2)) where
  compact := compact_pull h.compact ct (fun p hp => (hr p hp).continuous.continuousWithinAt) rt
  localFamilyParametrization z hz := (h.localFamilyParametrization (r z.1, z.2) ⟨rt hz.1, hz.2⟩).pull (hr _ hz.1)
    (eventually_mem_nhdsWithin.mono fun _ hp => rt hp)
  along z hz := (h.along (r z.1, z.2) ⟨rt hz.1, hz.2⟩).pre (A := P.prod M) (C := Q.prod M) (g := fun z => (r z.1, z.2))
    ((smoothAt_fst.comp_smoothMap (hr _ hz.1)).pair smoothAt_snd).smoothGermWithin hz
    (by filter_upwards [eventually_mem_nhdsWithin] with y hy using ⟨rt hy.1, hy.2⟩)
  out z hz := h.out (r z.1, z.2) ⟨rt hz.1, hz.2⟩

lemma glue (c : IsCompact (total s U))
    (locality : ∀ z ∈ total s U, ∃ t W w, RibbonFamily P M t W w ∧
      t =ᶠ[𝓝 z.1] s ∧ total t W =ᶠ[𝓝 z] total s U ∧ w =ᶠ[𝓝[total s U] z] v) :
    RibbonFamily P M s U v where
  compact := c
  localFamilyParametrization z hz :=
    let ⟨_, _, _, h, e, q, _⟩ := locality z hz
    (h.localFamilyParametrization _ (Eq.mpr q.eq_of_nhds hz)).congr e q
  along z hz := by
    obtain ⟨_, _, _, h, _, q, g⟩ := locality z hz
    exact ((h.along _ (Eq.mpr q.eq_of_nhds hz)).mono (by
      rw [← nhdsWithin_eq_iff_eventuallyEqSet.mpr q]; exact self_mem_nhdsWithin)).congr
      EventuallyEq.rfl g
  out z hz := by
    obtain ⟨t, W, _, h, _, q, g⟩ := locality z hz
    have ht : z ∈ total t W := Eq.mpr q.eq_of_nhds hz
    have e : W z.1 =ᶠ[𝓝 z.2] U z.1 :=
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually q).mono fun y d =>
        propext ⟨fun a => (show (z.1, y) ∈ total s U from Eq.mp d ⟨ht.1, a⟩).2,
                 fun a => (show (z.1, y) ∈ total t W from Eq.mpr d ⟨hz.1, a⟩).2⟩
    rw [← tangent_congr e, ← g.eq_of_nhdsWithin hz]
    exact h.out z ht

lemma image [T2Space P.X] [T2Space N.X] (c : IsCompact (total s U))
    (dU : ∀ z ∈ total s U, LocalFamilyParametrization P M s U z) {W : P.X → Set N.X}
    {f : P.X × M.X → N.X} (sf : ∀ z ∈ total s U, SmoothAt (P.prod M) N f z)
    (i : ∀ z ∈ total s U, ImmersionAt M N (fun y => f (z.1, y)) z.2)
    (j : ∀ p ∈ s, InjOn (fun y => f (p, y)) (U p))
    (e : ∀ p ∈ s, (fun y => f (p, y)) '' U p = W p) {w}
    (hw : ∀ z ∈ total s U, VelocityAlong (P.prod M) N f (w ∘ «over» f) (total s U) z)
    (out : ∀ z ∈ total s U, ∀ v ∈ tangent M (U z.1) z.2,
      derivAt M N (fun y => f (z.1, y)) z.2 v ≠ w («over» f z)) :
    RibbonFamily P N s W w := by
  have E : «over» f '' total s U = total s W := by
    apply Subset.antisymm
    · rintro _ ⟨⟨p, x⟩, ⟨hp, hx⟩, rfl⟩
      exact ⟨hp, show f (p, x) ∈ W p from e p hp ▸ mem_image_of_mem _ hx⟩
    · rintro ⟨p, y⟩ ⟨hp, hy⟩
      change y ∈ W p at hy
      rw [← e p hp] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨(p, x), ⟨hp, hx⟩, rfl⟩
  have J : InjOn («over» f) (total s U) := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩ ⟨q, y⟩ ⟨_, hy⟩ g
    obtain rfl : p = q := congrArg Prod.fst g
    exact Prod.ext rfl (j p hp hx hy (congrArg Prod.snd g))
  have im := fun z hz => imm_over (sf z hz) (i z hz)
  have ct : ContinuousOn («over» f) (total s U) :=
    fun z hz => (im z hz).continuous.continuousWithinAt
  have mps (z) (hz : z ∈ total s U) := E ▸ compact_map c ct J hz
  refine ⟨E ▸ c.image_of_continuousOn ct, ?_, ?_, ?_⟩
  · rw [← E]
    rintro _ ⟨z, hz, rfl⟩
    exact (dU z hz).map (im z hz) (mps z hz)
  · intro _ hy
    obtain ⟨z, hz, rfl⟩ := E.symm ▸ hy
    exact along_desc (im z hz) (mps z hz).ge hy (hw z hz)
  · rw [← E]
    rintro _ ⟨z, hz, rfl⟩
    have ct' : ContinuousOn (fun x => f (z.1, x)) (U z.1) :=
      fun x hx => (i (z.1, x) ⟨hz.1, hx⟩).continuous.continuousWithinAt
    have a := compact_map (compact_slice c hz.1) ct' (j _ hz.1) hz.2
    rw [e _ hz.1] at a
    change w _ ∉ tangent N (W z.1) (f (z.1, z.2))
    rw [tangent_map_eq (i z hz) a]
    rintro ⟨v, hv, g⟩
    exact out z hz v hv g

lemma map [T2Space P.X] [T2Space N.X] (h : RibbonFamily P M s U v) {W : P.X → Set N.X}
    {f : P.X × M.X → N.X} (sf : ∀ z ∈ total s U, SmoothAt (P.prod M) N f z)
    (i : ∀ z ∈ total s U, ImmersionAt M N (fun y => f (z.1, y)) z.2)
    (j : ∀ p ∈ s, InjOn (fun y => f (p, y)) (U p))
    (e : ∀ p ∈ s, (fun y => f (p, y)) '' U p = W p) {w}
    (hw : ∀ z ∈ total s U, w («over» f z) = derivAt M N (fun y => f (z.1, y)) z.2 (v z)) :
    RibbonFamily P N s W w := by
  apply image h.compact h.localFamilyParametrization sf i j e
  · intro z hz
    have a : VelocityAlong (P.prod M) (P.prod M) id (fun z => (0, v z)) (total s U) z :=
      (VelocityAlong.zero smoothAt_fst.smoothGermWithin).pair (h.along z hz)
    exact (a.post hz (sf z hz)).congr EventuallyEq.rfl
      (eventually_mem_nhdsWithin.mono fun z hz =>
       ((hw z hz).trans ((sf z hz).d_slice (v z))).symm)
  · intro z hz u hu g
    exact h.out z hz ((i z hz).inj (g.trans (hw z hz)) ▸ hu)

end RibbonFamily

namespace Ribbon
variable {s : Set P.X}

lemma smoothFamily_const (cs : IsCompact s) (a : Ribbon M) : SmoothFamily P s (fun _ => a) where
  compact := cs.prod a.compact
  localFamilyParametrization _ hz := LocalFamilyParametrization.const (a.interiorPoint _ hz.2)
  along _ hz := (a.along _ hz.2).pre smoothAt_snd.smoothGermWithin hz
    (eventually_mem_nhdsWithin.mono fun _ hz => hz.2)
  out _ hz := a.out _ hz.2

lemma SmoothFamily.congr {a b : P.X → Ribbon M} (h : SmoothFamily P s a) (e : EqOn a b s) :
    SmoothFamily P s b :=
  RibbonFamily.congr h (fun _ hp => congrArg Ribbon.s (e hp))
    (fun z hz => congrArg (fun a : Ribbon M => a.v z.2) (e hz.1))

end Ribbon

lemma RibbonFamily.exists_smoothFamily [T2Space P.X] {s : Set P.X} {U v} (h : RibbonFamily P M s U v) :
    ∃ a : P.X → Ribbon M, Ribbon.SmoothFamily P s a ∧
      ∀ p ∈ s, (a p).s = U p ∧ ∀ x ∈ U p, (a p).v x = v (p, x) := by
  classical
  let a := fun p => if hp : p ∈ s then
    Ribbon.ofTransverseField _ _ (h.transverseField hp) (h.interiorPoint hp) else Ribbon.empty M
  have e (p) (hp : p ∈ s) : (a p).s = U p ∧ ∀ x ∈ U p, (a p).v x = v (p, x) := by
    rw [show a p = _ from dite_eq_left hp]
    exact ⟨rfl, fun x hx => Ribbon.ofTransverseField_v hx⟩
  exact ⟨a, h.congr (fun p hp => (e p hp).1.symm)
    (fun _ hz => ((e _ hz.1).2 _ hz.2).symm), e⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {X : Type}

lemma splice {a b : ℝ → X} (e : a 1 = b 0) :
    ∃ c : ℝ → X, c 0 = a 0 ∧ c 1 = b 1 ∧
    ∃ r t : ℝ → ℝ, (∀ p, SmoothAt R R r p) ∧ (∀ p, SmoothAt R R t p) ∧
      (∀ p, r p ∈ seg) ∧ (∀ p, t p ∈ seg) ∧
      EqOn c (a ∘ r) (Iio (2/3)) ∧ EqOn c (b ∘ t) (Ioi (1/3)) := by
  have step (a b : ℝ) (h : a < b) :
      ∃ f : ℝ → ℝ, (∀ x, SmoothAt R R f x) ∧ (∀ p, f p ∈ seg) ∧
        f =ᶠ[𝓝ˢ (Iic a)] 0 ∧ f =ᶠ[𝓝ˢ (Ici b)] 1 := by
    have : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
    have l : IsClosed (Iic a) := isClosed_Iic
    have r : IsClosed (Ici b) := isClosed_Ici
    exact bump R l r (show Disjoint (Iic a) (Ici b) from Iic_disjoint_Ici.mpr h.not_ge)
  obtain ⟨r, sr, ir, r0, r1⟩ := step 0 (1/3) (by norm_num)
  obtain ⟨t, st, it, t0, t1⟩ := step (2/3) 1 (by norm_num)
  refine ⟨fun p => if p < 2/3 then a (r p) else b (t p), ?_, ?_, r, t, sr, st, ir, it,
    fun _ hp => ite_eq_left hp, ?_⟩
  · dsimp only
    rw [ite_eq_left (by norm_num)]
    exact congrArg a (subset_of_mem_nhdsSet r0 self_mem_Iic)
  · dsimp only
    rw [ite_eq_right (by norm_num)]
    exact congrArg b (subset_of_mem_nhdsSet t1 self_mem_Ici)
  · intro p hp
    dsimp only
    split_ifs with h
    · exact (congrArg a (show r p = 1 from subset_of_mem_nhdsSet r1
        (show 1/3 ≤ p from le_of_lt hp))).trans (e.trans (congrArg b
          (show t p = 0 from subset_of_mem_nhdsSet t0 h.le)).symm)
    · rfl

lemma compact_total_local {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space A]
    {s : Set A} {U : A → Set B} (cs : IsCompact s)
    (h : ∀ p ∈ s, ∃ t W, IsCompact (total t W) ∧ t ∈ 𝓝[s] p ∧ W =ᶠ[𝓝[s] p] U) :
    IsCompact (total s U) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro f hf
  have a : ∀ᶠ z in (f : Filter (A × B)), z ∈ total s U := le_principal_iff.mp hf
  have b : s ∈ map Prod.fst (f : Filter (A × B)) := a.mono fun _ h => h.1
  obtain ⟨p, hp, d⟩ := isCompact_iff_ultrafilter_le_nhds.mp cs (f.map Prod.fst)
    (le_principal_iff.mpr b)
  have q : Tendsto Prod.fst (f : Filter (A × B)) (𝓝[s] p) := le_inf d (le_principal_iff.mpr b)
  obtain ⟨t, W, c, ht, e⟩ := h p hp
  have k : ∀ᶠ z in (f : Filter (A × B)), z ∈ total t W := by
    filter_upwards [a, q ht, q.eventually e] with z hz ht e using
      ⟨ht, e.symm ▸ hz.2⟩
  obtain ⟨z, hz, g⟩ := isCompact_iff_ultrafilter_le_nhds.mp c f (le_principal_iff.mpr k)
  obtain rfl : z.1 = p := tendsto_nhds_unique
    (continuous_fst.continuousAt.tendsto.mono_left g) d
  exact ⟨z, ⟨hp, e.eq_of_nhdsWithin hp ▸ hz.2⟩, g⟩

lemma Ribbon.SmoothFamily.locality {k m : ℕ} {P : OpenManifold k} {M : OpenManifold m} [T2Space P.X]
    {s : Set P.X} {a : P.X → Ribbon M} (cs : IsCompact s)
    (h : ∀ p ∈ s, ∃ t b, Ribbon.SmoothFamily P t b ∧ t =ᶠ[𝓝 p] s ∧ b =ᶠ[𝓝[s] p] a) :
    Ribbon.SmoothFamily P s a := by
  apply RibbonFamily.glue
  · apply compact_total_local cs
    intro p hp
    obtain ⟨t, b, h, q, e⟩ := h p hp
    refine ⟨_, _, h.compact, ?_, e.fun_comp Ribbon.s⟩
    rw [← nhdsWithin_eq_iff_eventuallyEqSet.mpr q]
    exact self_mem_nhdsWithin
  · intro z hz
    obtain ⟨t, b, h, q, e⟩ := h _ hz.1
    refine ⟨_, _, _, h, q, ?_, ?_⟩
    · filter_upwards [continuous_fst.continuousAt.tendsto.eventually
        (q.and (eventually_nhdsWithin_iff.mp e))] with y hy
      have g : (y.1 ∈ t) = (y.1 ∈ s) := hy.1
      rw [g]
      exact propext (and_congr_right fun hp => by rw [hy.2 hp])
    · exact ((continuous_fst.continuousWithinAt.tendsto_nhdsWithin
        (fun _ h => h.1)).eventually e).mono fun y h =>
          congrArg (fun c : Ribbon M => c.v y.2) h

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {m n : ℕ} {M : OpenManifold m} {N : OpenManifold n}

lemma compact_seg : IsCompact seg := isCompact_Icc

namespace Ribbon

def IsotopicIn (G : Ribbon M → Prop) (a b : Ribbon M) : Prop :=
  ∃ r : ℝ → Ribbon M, r 0 = a ∧ r 1 = b ∧ SmoothFamily R seg r ∧ ∀ p ∈ seg, G (r p)

/-- Smooth isotopy. -/
def Isotopic (a b : Ribbon M) : Prop :=
  ∃ r : ℝ → Ribbon M, r 0 = a ∧ r 1 = b ∧ SmoothFamily R seg r

variable {a b c : Ribbon M} {G H : Ribbon M → Prop}

lemma IsotopicIn.self (h : G a) : IsotopicIn G a a :=
  ⟨_, rfl, rfl, smoothFamily_const compact_seg a, fun _ _ => h⟩

lemma IsotopicIn.start (h : IsotopicIn G a b) : G a :=
  let ⟨_, e, _, _, p⟩ := h; e ▸ p 0 seg_zero

lemma IsotopicIn.stop (h : IsotopicIn G a b) : G b :=
  let ⟨_, _, e, _, p⟩ := h; e ▸ p (1 : ℝ) seg_one

lemma IsotopicIn.mono (h : IsotopicIn G a b) (le : ∀ x, G x → H x) :
    IsotopicIn H a b :=
  let ⟨_, e, d, k, p⟩ := h; ⟨_, e, d, k, fun x hx => le _ (p x hx)⟩

lemma SmoothFamily.change {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l}
    [T2Space P.X] {s : Set P.X} {a : P.X → Ribbon M} (h : SmoothFamily P s a)
    {t : Set Q.X} (ct : IsCompact t) {r} (hr : ∀ p ∈ t, SmoothAt Q P r p)
    (rt : MapsTo r t s) : SmoothFamily Q t (a ∘ r) := RibbonFamily.pull h ct hr rt

lemma IsotopicIn.symm (h : IsotopicIn G a b) : IsotopicIn G b a := by
  obtain ⟨r, rfl, rfl, k, p⟩ := h
  let f : ℝ → ℝ := fun x => 1-x
  have ft : MapsTo f seg seg := by
    rintro x ⟨u, v⟩
    exact ⟨sub_nonneg.mpr v, sub_le_self _ u⟩
  refine ⟨r ∘ f,by simp [f],by simp [f],k.change compact_seg (fun _ _ => ?_) ft,
    fun _ hx => p _ (ft hx)⟩
  exact (smoothAt_const (1 : ℝ)).sub smoothAt_id

lemma IsotopicIn.trans (h : IsotopicIn G a b) (k : IsotopicIn G b c) : IsotopicIn G a c := by
  obtain ⟨u, rfl, rfl, i, p⟩ := h
  obtain ⟨v, e, rfl, j, q⟩ := k
  obtain ⟨w, z, d, r, t, sr, st, ir, it, a, b⟩ := splice e.symm
  have cover (x : ℝ) : x ∈ Iio (2/3) ∨ x ∈ Ioi (1/3) :=
    (lt_or_ge x (2/3)).imp_right ((show (1 : ℝ)/3 < 2/3 from by norm_num).trans_le)
  refine ⟨w, z, d, SmoothFamily.locality compact_seg ?_, fun x _ => ?_⟩
  · intro x _
    rcases cover x with h|h
    · exact ⟨_, _, i.change compact_seg (fun _ _ => sr _) (fun _ _ => ir _), EventuallyEq.rfl,
        (a.symm.eventuallyEq_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds h)))⟩
    · exact ⟨_, _, j.change compact_seg (fun _ _ => st _) (fun _ _ => it _), EventuallyEq.rfl,
        (b.symm.eventuallyEq_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds h)))⟩
  · rcases cover x with h|h
    · rw [a h]; exact p _ (ir _)
    · rw [b h]; exact q _ (it _)

lemma IsotopicIn.isotopic (h : IsotopicIn G a b) : Isotopic a b :=
  let ⟨_, z, d, k, _⟩ := h; ⟨_, z, d, k⟩

lemma Isotopic.any (h : Isotopic a b) : IsotopicIn (fun _ => True) a b :=
  let ⟨_, z, d, k⟩ := h; ⟨_, z, d, k, fun _ _ => trivial⟩

lemma Isotopic.refl (a : Ribbon M) : Isotopic a a :=
  (IsotopicIn.self (G := fun _ => True) trivial).isotopic

lemma Isotopic.symm (h : Isotopic a b) : Isotopic b a := h.any.symm.isotopic

lemma Isotopic.trans (h : Isotopic a b) (k : Isotopic b c) : Isotopic a c :=
  (h.any.trans k.any).isotopic

lemma isotopic {U v} (h : RibbonFamily R M seg U v)
    (a0 : a.s = U 0) (av : ∀ x ∈ a.s, a.v x = v (0, x))
    (b1 : b.s = U (1 : ℝ)) (bv : ∀ x ∈ b.s, b.v x = v ((1 : ℝ), x)) : Isotopic a b := by
  obtain ⟨r, k, p⟩ := h.exists_smoothFamily
  refine ⟨r, (Ribbon.ext (a0.trans (p 0 seg_zero).1.symm) ?_).symm,
    (Ribbon.ext (b1.trans (p (1 : ℝ) seg_one).1.symm) ?_).symm, k⟩
  · exact fun x hx => (av _ hx).trans ((p 0 seg_zero).2 x (a0 ▸ hx)).symm
  · exact fun x hx => (bv _ hx).trans ((p (1 : ℝ) seg_one).2 x (b1 ▸ hx)).symm

lemma SmoothFamily.map {k : ℕ} {P : OpenManifold k} [T2Space P.X] [T2Space N.X]
    {s : Set P.X} {a : P.X → Ribbon M} (h : SmoothFamily P s a)
    {f : P.X × M.X → N.X}
    (sf : ∀ p ∈ s, ∀ x ∈ (a p).s, SmoothAt (P.prod M) N f (p, x))
    (i : ∀ p ∈ s, ∀ x ∈ (a p).s, ImmersionAt M N (fun y => f (p, y)) x)
    (j : ∀ p ∈ s, InjOn (fun y => f (p, y)) (a p).s) :
    ∃ b : P.X → Ribbon N, SmoothFamily P s b ∧
      ∀ p (hp : p ∈ s), b p = (a p).map (fun y => f (p, y)) (i p hp) (j p hp) := by
  classical
  let b := fun p => if hp : p ∈ s then
    (a p).map (fun y => f (p, y)) (i p hp) (j p hp) else Ribbon.empty N
  refine ⟨b, RibbonFamily.map h (fun _ hz => sf _ hz.1 _ hz.2)
    (fun _ hz => i _ hz.1 _ hz.2) j ?_ ?_, fun p hp => dite_eq_left hp⟩
  · intro p hp
    simp only [b, dite_eq_left hp, map_s]
  · rintro ⟨p, x⟩ ⟨hp, hx⟩
    change (b p).v (f (p, x)) = _
    simp only [b, dite_eq_left hp]
    exact map_v hx

lemma Isotopic.map [T2Space N.X] (h : Isotopic a b) {f}
    (i : ∀ x, ImmersionAt M N f x) (j : Injective f) :
    Isotopic (a.map f (fun x _ => i x) j.injOn) (b.map f (fun x _ => i x) j.injOn) := by
  obtain ⟨u, rfl, rfl, k⟩ := h
  obtain ⟨w, g, e⟩ := k.map (f := f ∘ Prod.snd)
    (fun _ _ x _ => smoothAt_snd.comp_smoothMap (i x).smoothAt)
    (fun _ _ x _ => i x) (fun _ _ => j.injOn)
  exact ⟨w, e _ seg_zero, e _ seg_one, g⟩

lemma isotopic_map [T2Space N.X] (a : Ribbon M)
    {f : ℝ × M.X → N.X}
    (sf : ∀ p ∈ seg, ∀ x ∈ a.s, SmoothAt (R.prod M) N f (p, x))
    (i : ∀ p ∈ seg, ∀ x ∈ a.s, ImmersionAt M N (fun y => f (p, y)) x)
    (j : ∀ p ∈ seg, InjOn (fun y => f (p, y)) a.s) :
    Isotopic (a.map _ (i 0 seg_zero) (j 0 seg_zero)) (a.map _ (i 1 seg_one) (j 1 seg_one)) :=
  let ⟨w, g, e⟩ := (smoothFamily_const (P := R) compact_seg a).map sf i j
  ⟨w, e _ seg_zero, e _ seg_one, g⟩

end Ribbon

end

end OAI.Geometry.Skein.FramedCurve
