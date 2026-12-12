import OAI.Geometry.Skein.TangleCategory.Framing

/-!
Oriented embeddings transport local orientations. Countable codes give representatives for collared
pieces.
-/

/-! Local positivity calculus for orientations. -/

namespace OAI.Geometry.Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {n : ℕ} {A B C : OpenManifold n}

/-- Orientation-preserving local diffeomorphism at x. -/
structure Orientation.PreservesOrientationAt (u : Orientation.Field A) (v : Orientation.Field B)
    (f : A.X → B.X) (x : A.X) :
    Prop where
  regular : A.atlas.LocalDiffeoAt B.atlas f x
  preserves : u.PreservesAt v regular

variable {u : Orientation.Field A} {v : Orientation.Field B} {w : Orientation.Field C}
variable {f : A.X → B.X} {g : B.X → C.X} {x : A.X}

lemma Orientation.PreservesOrientation.pointwise (hf : Orientation.PreservesOrientation u v f)
    (x : A.X) :
    Orientation.PreservesOrientationAt u v f x :=
  ⟨hf.regular x, hf.preserves x⟩

lemma Orientation.positive_of (hf : ∀ x, Orientation.PreservesOrientationAt u v f x) :
    Orientation.PreservesOrientation u v f :=
  ⟨fun x => (hf x).regular, fun x => (hf x).preserves⟩

lemma Orientation.PreservesOrientationAt.neg (hf : Orientation.PreservesOrientationAt u v f x) :
    Orientation.PreservesOrientationAt u.neg v.neg f x :=
  ⟨hf.regular, AtlasOrientation.preservesAt_neg hf.preserves⟩

lemma Orientation.PreservesOrientation.neg (hf : Orientation.PreservesOrientation u v f) :
    Orientation.PreservesOrientation u.neg v.neg f :=
  Orientation.positive_of fun x => (hf.pointwise x).neg

lemma Orientation.PreservesOrientationAt.negL (hf : Orientation.PreservesOrientationAt u v.neg f
      x) :
    Orientation.PreservesOrientationAt u.neg v f x := by
  simpa only [AtlasOrientation.neg_neg] using hf.neg

lemma Orientation.PreservesOrientationAt.negR (hf : Orientation.PreservesOrientationAt u.neg v f
      x) :
    Orientation.PreservesOrientationAt u v.neg f x := by
  simpa only [AtlasOrientation.neg_neg] using hf.neg

lemma Orientation.PreservesOrientation.negL (hf : Orientation.PreservesOrientation u v.neg f) :
    Orientation.PreservesOrientation u.neg v f :=
  Orientation.positive_of fun x => (hf.pointwise x).negL

lemma Orientation.PreservesOrientation.negR (hf : Orientation.PreservesOrientation u.neg v f) :
    Orientation.PreservesOrientation u v.neg f :=
  Orientation.positive_of fun x => (hf.pointwise x).negR

lemma Orientation.PreservesOrientationAt.comp (hf : Orientation.PreservesOrientationAt u v f x)
    (hg : Orientation.PreservesOrientationAt v w g (f x)) :
    Orientation.PreservesOrientationAt u w (g ∘ f) x :=
  ⟨hf.regular.comp hg.regular, AtlasOrientation.PreservesAt.comp hf.preserves hg.preserves _⟩

lemma Orientation.PreservesOrientation.comp (hf : Orientation.PreservesOrientation u v f)
    (hg : Orientation.PreservesOrientation v w g) :
    Orientation.PreservesOrientation u w (g ∘ f) :=
  Orientation.positive_of fun x => (hf.pointwise x).comp (hg.pointwise _)

lemma Orientation.PreservesOrientationAt.of_comp_right
    (hf : Orientation.PreservesOrientationAt u v f x) (h : Orientation.PreservesOrientationAt u w
      (g ∘ f) x) :
    Orientation.PreservesOrientationAt v w g (f x) := by
  have r := hf.regular.cancel_right h.regular
  refine ⟨r, ?_⟩
  have s := h.preserves
  rw [AtlasOrientation.PreservesAt, AtlasOrientation.derivativeEquiv_comp hf.regular r, ← map_trans,
      hf.preserves] at s
  exact s

lemma Orientation.PreservesOrientation.of_comp_right (hf : Orientation.PreservesOrientation u v f)
    (sf : Surjective f)
    (h : Orientation.PreservesOrientation u w (g ∘ f)) : Orientation.PreservesOrientation v w
      g := by
  apply Orientation.positive_of
  rintro y
  obtain ⟨x, rfl⟩ := sf y
  exact (hf.pointwise x).of_comp_right (h.pointwise x)

lemma Orientation.PreservesOrientationAt.of_comp_left_regular
    (hg : Orientation.PreservesOrientationAt v w g (f x)) (r : A.atlas.LocalDiffeoAt B.atlas f x)
    (h : Orientation.PreservesOrientationAt u w (g ∘ f) x) : Orientation.PreservesOrientationAt u v
      f x := by
  refine ⟨r, ?_⟩
  apply (map (AtlasOrientation.derivativeEquiv hg.regular) n).injective
  rw [map_trans, ← AtlasOrientation.derivativeEquiv_comp r hg.regular h.regular, hg.preserves,
      h.preserves]
  rfl

lemma Orientation.PreservesOrientationAt.of_comp_left (hg : Orientation.PreservesOrientationAt v w g
      (f x)) (ig : Injective g)
    (h : Orientation.PreservesOrientationAt u w (g ∘ f) x) : Orientation.PreservesOrientationAt u v
      f x :=
  hg.of_comp_left_regular (SmoothStructure.cancel_left hg.regular ig h.regular) h

lemma Orientation.PreservesOrientation.of_comp_left (hg : Orientation.PreservesOrientation v w g)
    (ig : Injective g)
    (h : Orientation.PreservesOrientation u w (g ∘ f)) : Orientation.PreservesOrientation u v f :=
  Orientation.positive_of fun x => (hg.pointwise (f x)).of_comp_left ig (h.pointwise x)

lemma Orientation.PreservesOrientationAt.germ (hf : Orientation.PreservesOrientationAt u v f x)
    {f' : A.X → B.X}
    (h : f =ᶠ[𝓝 x] f') : Orientation.PreservesOrientationAt u v f' x := by
  have r := hf.regular.congr_of_eventuallyEq h
  refine ⟨r, ?_⟩
  have e : AtlasOrientation.derivativeEquiv hf.regular = AtlasOrientation.derivativeEquiv r := by
    apply DFunLike.ext; intro y
    exact DFunLike.congr_fun (h.mfderiv_eq (I := A.atlas.I) (I' := B.atlas.I)) y
  rw [AtlasOrientation.PreservesAt, ← e, hf.preserves, h.eq_of_nhds]

lemma Orientation.PreservesOrientation.identity (u : Orientation.Field A) :
    Orientation.PreservesOrientation u u id := by
  refine ⟨A.atlas.id_local, fun x => ?_⟩
  have e : AtlasOrientation.derivativeEquiv (A.atlas.id_local x) = .refl ℝ A.atlas.E := by
    apply DFunLike.ext; intro y
    exact DFunLike.congr_fun (mfderiv_id (I := A.atlas.I) (x := x)) y
  rw [AtlasOrientation.PreservesAt, e]
  exact map_id _

lemma Orientation.PreservesOrientation.inverse (hf : Orientation.PreservesOrientation u v f)
    {g : B.X → A.X}
    (hg : LeftInverse g f) (sf : Surjective f) : Orientation.PreservesOrientation v u g :=
  hf.of_comp_right sf (hg.id ▸ Orientation.PreservesOrientation.identity u)

/-- Pull an orientation along a local diffeomorphism. -/
def Orientation.pullOrientation (p : A.atlas.LocalDiffeo B.atlas f) (v : Orientation.Field B) :
    Orientation.Field A :=
  AtlasOrientation.pullback p A.atlas.dim v

lemma Orientation.positive_pullOrientation (p : A.atlas.LocalDiffeo B.atlas f)
    (v : Orientation.Field B) :
    Orientation.PreservesOrientation (Orientation.pullOrientation p v) v f :=
  ⟨p, AtlasOrientation.preserves_pullback _ _ _⟩

lemma Orientation.PreservesOrientation.eq_pullOrientation
    (hf : Orientation.PreservesOrientation u v f) :
    u = Orientation.pullOrientation hf.regular v :=
  (AtlasOrientation.preserves_iff_eq_pullback ..).mp hf.preserves

lemma Orientation.PreservesOrientation.uniq (hf : Orientation.PreservesOrientation u v f)
    {u' : Orientation.Field A}
    (hf' : Orientation.PreservesOrientation u' v f) : u = u' :=
  hf.eq_pullOrientation.trans hf'.eq_pullOrientation.symm

lemma Orientation.PreservesOrientationAt.uniq (hf : Orientation.PreservesOrientationAt u v f x)
    {u' : Orientation.Field A}
    (hf' : Orientation.PreservesOrientationAt u' v f x) : u.field x = u'.field x :=
  (map (AtlasOrientation.derivativeEquiv hf.regular) n).injective
    (hf.preserves.trans hf'.preserves.symm)

variable {k : ℕ} {P : OpenManifold k}

lemma Orientation.stable_positiveAt (u : Orientation.Field A) (v : Orientation.Field B)
    (F : P.X → A.X → B.X) (z : P.X → A.X) {p : P.X}
    (hF : ContMDiffAt (P.atlas.I.prod A.atlas.I) B.atlas.I ∞ (uncurry F) (p, z p))
    (hz : ContMDiffAt P.atlas.I A.atlas.I ∞ z p) (r : A.atlas.LocalDiffeoAt B.atlas (F p) (z p)) :
    ∀ᶠ q in 𝓝 p, A.atlas.LocalDiffeoAt B.atlas (F q) (z q) →
      (Orientation.PreservesOrientationAt u v (F q) (z q) ↔ Orientation.PreservesOrientationAt u v
          (F p) (z p)) := by
  have card := (hF.mfderiv F z hz (by decide)).continuousAt
  let b q := F q (z q)
  let d q : A.atlas.E →L[ℝ] B.atlas.E :=
    mfderiv A.atlas.I B.atlas.I (F q) (z q)
  let m := inTangentCoordinates A.atlas.I B.atlas.I z b d p
  have m_eq (q) (rq : A.atlas.LocalDiffeoAt B.atlas (F q) (z q))
      (hz : z q ∈ chartDomain A.atlas.I (z p)) (hb : b q ∈ chartDomain B.atlas.I (b p)) :
      m q = ((((toChart hz).symm.trans (AtlasOrientation.derivativeEquiv rq)).trans (toChart hb))
              : _ →L[ℝ] _) :=
    inTangentCoordinates_eq z b d
      (by rwa [chartDomain, extChartAt_source] at hz)
      (by rwa [chartDomain, extChartAt_source] at hb)
  have me : m p = (AtlasOrientation.derivativeEquiv r : _ →L[ℝ] _) := by
    rw [m_eq p r (mem_extChartAt_source _) (mem_extChartAt_source _)]
    rw [toChart, toChart, transition_self, transition_self]
    rfl
  have bc : ContinuousAt b p :=
    hF.continuousAt.tendsto.comp (continuousAt_id.prodMk_nhds hz.continuousAt)
  filter_upwards [eventually_map_eq A.atlas.dim p m _ me card,
    hz.continuousAt (extChartAt_source_mem_nhds (I := A.atlas.I) _),
    bc (extChartAt_source_mem_nhds (I := B.atlas.I) _),
    hz.continuousAt.eventually (u.eventually_eq_in_chart (z p)), bc.eventually (v.eventually_eq_in_chart (b p))]
    with q hm iz ib gu gv rq
  have step : map (AtlasOrientation.derivativeEquiv r) n (u.field (z p)) =
      map (toChart (show b q ∈ chartDomain B.atlas.I (b p) from ib)) n
        (map (AtlasOrientation.derivativeEquiv rq) n (u.field (z q))) := by
    rw [hm _ (m_eq q rq iz ib).symm, ← map_trans, ← map_trans,
        ← gu iz, map_symm, Equiv.symm_apply_apply]
  constructor
  · intro hq
    exact ⟨r, step.trans ((congrArg _ hq.preserves).trans (gv ib))⟩
  intro hp
  refine ⟨rq, ?_⟩
  exact (map _ n).injective (step.symm.trans (hp.preserves.trans (gv ib).symm))

/-- On a connected parameter range with a smooth family of local diffeomorphisms at the selected
points, positivity at those points is constant. -/
lemma Orientation.positiveAt_along (u : Orientation.Field A) (v : Orientation.Field B)
    (F : P.X → A.X → B.X) (z : P.X → A.X)
    {s : Set P.X} (hs : IsPreconnected s)
    (hF : ∀ p ∈ s, ContMDiffAt (P.atlas.I.prod A.atlas.I) B.atlas.I ∞ (uncurry F) (p, z p))
    (hz : ∀ p ∈ s, ContMDiffAt P.atlas.I A.atlas.I ∞ z p)
    (hr : ∀ p ∈ s, A.atlas.LocalDiffeoAt B.atlas (F p) (z p))
    {p q} (hp : p ∈ s) (hq : q ∈ s)
    (ip : Orientation.PreservesOrientationAt u v (F p) (z p)) :
      Orientation.PreservesOrientationAt u v (F q) (z q) := by
  have lc :
      IsLocallyConstant (fun x : s => Orientation.PreservesOrientationAt u v (F x) (z x)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (Orientation.stable_positiveAt u v F z (hF _ x.2) (hz _ x.2) (hr _ x.2))]
      with y hy
    exact propext (hy (hr _ y.2))
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  exact cast (lc.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩) ip

lemma Orientation.PreservesOrientationAt.eventually
    (hf : Orientation.PreservesOrientationAt u v f x) :
    ∀ᶠ y in 𝓝 x, Orientation.PreservesOrientationAt u v f y := by
  obtain ⟨e, hx, he⟩ := hf.regular
  filter_upwards [e.open_source.mem_nhds hx,
    Orientation.stable_positiveAt (P := A) u v (fun _ => f) id
      (hf.regular.contMDiffAt.comp (f := Prod.snd) (x, x) contMDiffAt_snd)
      contMDiffAt_id hf.regular]
    with y hy h
  exact (h ⟨e, hy, he⟩).mpr hf

lemma Orientation.PreservesOrientationAt.extend {s : Set A.X} {y}
    (hf : Orientation.PreservesOrientationAt u v f x) (hs : IsPreconnected s)
    (hr : ∀ z ∈ s, A.atlas.LocalDiffeoAt B.atlas f z)
    (hx : x ∈ s) (hy : y ∈ s) : Orientation.PreservesOrientationAt u v f y :=
  Orientation.positiveAt_along (P := A) u v (fun _ => f) id hs
    (fun p hp => (hr p hp).contMDiffAt.comp (f := Prod.snd) (p, p) contMDiffAt_snd)
    (fun _ _ => contMDiffAt_id) hr hx hy hf

lemma Orientation.PreservesOrientation.along (F : P.X → A.X → B.X)
    {s : Set P.X} (hs : IsPreconnected s)
    (hF : ∀ p ∈ s, ∀ x, ContMDiffAt (P.atlas.I.prod A.atlas.I) B.atlas.I ∞ (uncurry F) (p, x))
    (hr : ∀ p ∈ s, A.atlas.LocalDiffeo B.atlas (F p))
    {p q} (hp : p ∈ s) (hq : q ∈ s)
    (ip : Orientation.PreservesOrientation u v (F p)) : Orientation.PreservesOrientation u v
      (F q) :=
  Orientation.positive_of fun x => Orientation.positiveAt_along u v F (fun _ => x) hs
    (fun _ h => hF _ h _) (fun _ _ => contMDiffAt_const) (fun _ h => hr _ h _)
    hp hq (ip.pointwise x)

namespace Collars.OrientedEmbedding
variable {M N Q : OrientedManifold n}

def refl (M : OrientedManifold n) : OrientedEmbedding M M := ⟨id, .identity _, injective_id⟩

def comp (j : OrientedEmbedding M N) (k : OrientedEmbedding N Q) : OrientedEmbedding M Q :=
  ⟨k.f ∘ j.f, j.preservesOrientation.comp k.preservesOrientation, k.inj.comp j.inj⟩

def neg (j : OrientedEmbedding M N) : OrientedEmbedding M.neg N.neg :=
  ⟨j.f, j.preservesOrientation.neg, j.inj⟩

lemma embedding (j : OrientedEmbedding M N) : Topology.IsOpenEmbedding j.f :=
  .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.mpr
    fun x => (j.preservesOrientation.regular x).contMDiffAt.continuousAt) j.inj j.preservesOrientation.regular.isOpenMap

lemma ext_fun {j k : OrientedEmbedding M N} (h : j.f = k.f) : j = k := by
  cases j; cases k; cases h; rfl

end Collars.OrientedEmbedding

end

end OAI.Geometry.Manifold

/-! Descent of orientations under jointly surjective local diffeos. -/

namespace OAI.Geometry.Manifold.Orientation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open TangentOrientation.AtlasOrientation

variable {n : ℕ} {A B : OpenManifold n}

lemma cuts_push {f : A.X → B.X} (h : A.atlas.LocalDiffeo B.atlas f) (u : Orientation.Field A)
    (v : B.X → ModelOrientation B.atlas.E n) (x : A.X)
    (hv : ∀ᶠ z in 𝓝 x, v (f z) = map (derivativeEquiv (h z)) n (u.field z)) :
    ∀ᶠ y in 𝓝 (f x), ∀ t : y ∈ chartDomain B.atlas.I (f x),
      map (toChart t) n (v y) = v (f x) := by
  have g := (h x).contMDiffAt.mfderiv_const (m := 0) (by decide)
  have L := mem_extChartAt_source (I := A.atlas.I) x
  have R := mem_extChartAt_source (I := B.atlas.I) (f x)
  have d :=
    eventually_map_eq A.atlas.dim x (derivativeInCharts A.atlas.I B.atlas.I f x)
      (derivativeEquiv (h x))
    ((derivativeInCharts_eq L R (h x)).trans (congrArg ContinuousLinearEquiv.toContinuousLinearMap
      (equivInCharts_self (h x)).symm)) g.continuousAt
  refine Eventually.filter_mono (h.isOpenMap.nhds_le x) (eventually_map.mpr ?_)
  filter_upwards [d, hv, u.eventually_eq_in_chart x, extChartAt_source_mem_nhds (I := A.atlas.I) x]
    with z k hz c p t
  rw [hz, hv.self_of_nhds, k (equivInCharts p t (h z)) (derivativeInCharts_eq p t (h z)).symm,
      equivInCharts,
      ← map_trans, ← map_trans, map_symm, ← c p, Equiv.symm_apply_apply]

/-- Local coherence criterion. -/
def coherent (v : B.X → ModelOrientation B.atlas.E n)
    (hv : ∀ x, ∀ᶠ y in 𝓝 x, ∀ t : y ∈ chartDomain B.atlas.I x,
      map (toChart t) n (v y) = v x) : Orientation.Field B :=
  AtlasOrientation.ofLocal B.atlas.dim v (fun x => ⟨x, mem_extChartAt_source _, (hv x).mono
    fun _ h t => (h t).trans (map_toChart_self _).symm⟩)

variable {I : Type*} {C : I → OpenManifold n}

theorem descendOrientation (f : (i : I) → (C i).X → B.X)
    (h : ∀ i, (C i).atlas.LocalDiffeo B.atlas (f i))
    (u : (i : I) → Orientation.Field (C i))
    (cover : ∀ y, ∃ i, ∃ x, f i x = y)
    (agree : ∀ i j x z, f i x = f j z →
      map (derivativeEquiv (h i x)) n ((u i).field x) =
        map (derivativeEquiv (h j z)) n ((u j).field z)) :
    ∃ v : Orientation.Field B, ∀ i, PreservesOrientation (u i) v (f i) := by
  choose g x r using cover
  let v y := map (derivativeEquiv (h (g y) (x y))) n ((u (g y)).field (x y))
  have e (i) (p) : v (f i p) = map (derivativeEquiv (h i p)) n ((u i).field p) :=
    agree _ _ _ _ (r _)
  exact ⟨coherent v (fun y => r y ▸ cuts_push (h (g y)) (u _) v (x y)
    (Eventually.of_forall (e _))), fun i => ⟨h i, fun p => (e i p).symm⟩⟩

end

end OAI.Geometry.Manifold.Orientation

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting Set Filter Function _root_.Topology

variable {n : ℕ}

structure CollarEquiv (M N : CollaredPiece n) where
  inside : M.inside.X ≃ N.inside.X
  boundaryEquiv : M.orientedBoundary.X ≃ N.orientedBoundary.X
  interiorOrientation : Orientation.PreservesOrientation M.inside.orientation N.inside.orientation inside
  boundaryOrientation : Orientation.PreservesOrientation M.orientedBoundary.orientation N.orientedBoundary.orientation boundaryEquiv
  map_innerCollar (x : M.orientedBoundary.X) (t : OpenUnit) : inside (M.body.innerCollar (x, t)) = N.body.innerCollar (boundaryEquiv x, t)
  preservesCocompact : Filter.map inside ((cocompact M.X).comap M.interiorInclusion) =
    (cocompact N.X).comap N.interiorInclusion

def CollarEquiv.symm {M N : CollaredPiece n} (e : CollarEquiv M N) : CollarEquiv N M where
  inside := e.inside.symm
  boundaryEquiv := e.boundaryEquiv.symm
  interiorOrientation := e.interiorOrientation.inverse e.inside.left_inv e.inside.surjective
  boundaryOrientation := e.boundaryOrientation.inverse e.boundaryEquiv.left_inv e.boundaryEquiv.surjective
  map_innerCollar x t := by
    apply e.inside.injective
    rw [e.map_innerCollar, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  preservesCocompact := by rw [← e.preservesCocompact, Filter.map_map, e.inside.symm_comp_self, Filter.map_id]

lemma exists_injective_setNat (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [T1Space X] :
    ∃ f : X → Set ℕ, Injective f := by
  obtain ⟨b, c, _, g⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨d, e⟩ := (c.insert ∅).exists_eq_range ⟨_, mem_insert ..⟩
  refine ⟨fun x => {n | x ∈ d n}, ?_⟩
  intro x y h
  by_contra hn
  obtain ⟨u, b, xu, n⟩ := g.exists_subset_of_mem_open
    (show x ∈ ({y} : Set X)ᶜ from hn) isClosed_singleton.isOpen_compl
  obtain ⟨k, rfl⟩ := (Set.ext_iff.mp e _).mp (mem_insert_of_mem _ b)
  exact n ((Set.ext_iff.mp h k).mp xu) rfl

namespace ManifoldCodes

variable {H K : OrientedManifold n}

def encodePoint (H : OrientedManifold n) : H.X ↪ Set ℕ :=
  ⟨(exists_injective_setNat H.X).choose, (exists_injective_setNat H.X).choose_spec⟩

structure ManifoldCode (n : ℕ) where
  span : Set (Set ℕ)

  plot : (Euclidean n → Set ℕ) → Euclidean n → _root_.Orientation ℝ (Euclidean n) (Fin n) → Prop

def manifoldCode (H : OrientedManifold n) : ManifoldCode n where
  span := range (encodePoint H)
  plot f x s := ∃ c, f = encodePoint H ∘ c ∧
    ∃ g : (euclidean n).LocalDiffeoAt H.atlas c x, map (AtlasOrientation.derivativeEquiv g) n s = H.orientation.field (c x)

variable (e : manifoldCode H = manifoldCode K)

def pointEquiv : H.X ≃ ↑((manifoldCode H).span) :=
  .ofInjective _ (encodePoint H).injective

include e
def equivOfCodeEq : (manifoldCode H = manifoldCode K) → H.X ≃ K.X :=
  fun e => pointEquiv.trans ((Equiv.subtypeEquivRight (Set.ext_iff.mp
          (congrArg ManifoldCode.span e))).trans pointEquiv.symm)

lemma encodePoint_swap : (encodePoint K) ∘ equivOfCodeEq e = encodePoint H := by
  let q := Equiv.subtypeEquivRight (Set.ext_iff.mp (congrArg ManifoldCode.span e))
  exact funext fun x => congrArg Subtype.val (pointEquiv.apply_symm_apply (q (pointEquiv x)))

lemma pos_slot (c : Euclidean n → H.X) (x : Euclidean n)
    (g : (euclidean n).LocalDiffeoAt H.atlas c x) :
    Orientation.PreservesOrientationAt H.orientation K.orientation (equivOfCodeEq e) (c x) := by
  let s := (map (AtlasOrientation.derivativeEquiv g) n).symm (H.orientation.field (c x))
  have money : (manifoldCode K).plot (encodePoint H ∘ c) x s :=
    e ▸ (show (manifoldCode H).plot _ x s from ⟨c, rfl, g, Equiv.apply_symm_apply _ _⟩)
  obtain ⟨d, p, q, h⟩ := money
  rw [← encodePoint_swap e] at p
  obtain rfl : d = equivOfCodeEq e ∘ c :=
    funext fun z => (encodePoint K).injective (congrFun p.symm z)
  refine ⟨g.cancel_right q, ?_⟩
  rw [AtlasOrientation.derivativeEquiv_comp g (g.cancel_right q) q, ← map_trans] at h
  rw [show map (AtlasOrientation.derivativeEquiv g) n s = _ from Equiv.apply_symm_apply _ _] at h
  exact h

lemma pos : Orientation.PreservesOrientation H.orientation K.orientation (equivOfCodeEq e) := by
  refine Orientation.positive_of fun x => ?_
  obtain ⟨c, h⟩ := H.atlas.exists_euclidean_chart x
  exact c.left_inv h ▸ pos_slot e c.symm _ (SmoothStructure.localDiffeoAt_of_partial c.symm
      (c.map_source h))

omit e

structure Code (n : ℕ) where
  inside : ManifoldCode (n+1)
  boundaryCode : ManifoldCode n
  innerCollarGraph : Set ℕ → OpenUnit → Set ℕ → Prop
  far : Filter (Set ℕ)

def code (M : CollaredPiece n) : Code n where
  inside := manifoldCode M.inside
  boundaryCode := manifoldCode M.orientedBoundary
  innerCollarGraph u t v := ∃ x, encodePoint M.orientedBoundary x = u ∧ encodePoint M.inside (M.body.innerCollar (x, t)) = v
  far := Filter.map (encodePoint M.inside) ((cocompact M.X).comap M.interiorInclusion)

def collarEquivOfCodeEq {M N : CollaredPiece n} (e : code M = code N) : CollarEquiv M N where
  inside := equivOfCodeEq (congrArg Code.inside e)
  boundaryEquiv := equivOfCodeEq (congrArg Code.boundaryCode e)
  interiorOrientation := pos _
  boundaryOrientation := pos _
  preservesCocompact := by
    apply Filter.map_injective (encodePoint N.inside).injective
    rw [map_map, encodePoint_swap]
    exact congrArg Code.far e
  map_innerCollar x t := by
    let ed : manifoldCode M.orientedBoundary = manifoldCode N.orientedBoundary :=
      congrArg Code.boundaryCode e
    let ei : manifoldCode M.inside = manifoldCode N.inside := congrArg Code.inside e
    have h : (code N).innerCollarGraph (encodePoint M.orientedBoundary x) t
        (encodePoint M.inside (M.body.innerCollar (x, t))) := by
      rw [← e]
      exact ⟨x, rfl, rfl⟩
    obtain ⟨y, p, q⟩ := h
    obtain rfl : y = equivOfCodeEq ed x :=
      (encodePoint N.orientedBoundary).injective (p.trans (congrFun (encodePoint_swap ed).symm x))
    exact (encodePoint N.inside).injective ((congrFun (encodePoint_swap ei) _).trans q.symm)

abbrev PieceCodes (n : ℕ) : Type := ↥(range (code (n := n)))

def encodePiece (M : CollaredPiece n) : PieceCodes n := ⟨_, mem_range_self M⟩

def representative (i : PieceCodes n) : CollaredPiece n := i.property.choose

def collarEquiv (M : CollaredPiece n) : CollarEquiv (representative (encodePiece M)) M :=
  collarEquivOfCodeEq (encodePiece M).property.choose_spec

end ManifoldCodes

end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Orientation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Skein Skein.TangleCategory
open scoped ContDiff _root_.Manifold

abbrev planeAtlas (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Skein.Euclidean n) M]
    [IsManifold (𝓡 n) ∞ M] : OpenManifold n :=
  ⟨M, { E := Skein.Euclidean n, H := Skein.Euclidean n, I := 𝓡 n, dim := (TangleCategory.Euclidean n).atlas.dim }⟩

abbrev euclideanOrientation (n : ℕ) : Orientation.Field (TangleCategory.Euclidean n) :=
  AtlasOrientation.VectorSpace.constant (TangleCategory.Euclidean n).atlas.dim
    (standardOrientation n)

variable {n : ℕ}
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Skein.Euclidean n) M] [IsManifold (𝓡 n) ∞ M]
variable {N : Type} [TopologicalSpace N] [ChartedSpace (Skein.Euclidean n) N] [IsManifold (𝓡 n) ∞ N]

def ofOrientedChart (o : ChartOrientation (Skein.Euclidean n) M) :
    Orientation.Field (planeAtlas n M) :=
  ChartOrientation.tangentOrientation o (standardOrientation n)
    (TangleCategory.Euclidean n).atlas.dim

theorem positive_iff (o : ChartOrientation (Skein.Euclidean n) M)
    (a : SmoothChart (Skein.Euclidean n) M)
    (x) (hx : x ∈ a.source) :
    o.positive a x ↔ PreservesOrientationAt (ofOrientedChart o) (euclideanOrientation n) a x := by
  rw [← ChartOrientation.chart_preserves o (standardOrientation n)
      (TangleCategory.Euclidean n).atlas.dim a x hx]
  exact ⟨fun h => ⟨_, h⟩, fun h => h.preserves⟩

theorem posOn_iff (o : ChartOrientation (Skein.Euclidean n) M)
    (t : ChartOrientation (Skein.Euclidean n) N)
    (a : SmoothPartialEquiv (Skein.Euclidean n) (Skein.Euclidean n) M N) :
    o.PreservesOrientation t a ↔ ∀ x ∈ a.source, PreservesOrientationAt (ofOrientedChart o)
      (ofOrientedChart t) a x := by
  rw [← ChartOrientation.preserves_iff o (standardOrientation n)
      (TangleCategory.Euclidean n).atlas.dim t a]
  exact ⟨fun h x hx => ⟨_, h x hx⟩, fun h x hx => (h x hx).preserves⟩

theorem ofOrientedChart_standard :
    ofOrientedChart (ChartOrientation.standard (Skein.Euclidean n)) = euclideanOrientation n := by
  have h :
      PreservesOrientation (ofOrientedChart (ChartOrientation.standard (Skein.Euclidean n)))
        (euclideanOrientation n) id := by
    apply positive_of
    intro x
    refine (positive_iff _ (PartialDiffeomorph.refl _ _) x trivial).1 ?_
    change 0 < _
    rw [PartialDiffeomorph.tangent_refl]
    change 0 < LinearMap.det _
    simp
  exact h.uniq (.identity _)

end

end OAI.Geometry.Manifold.Orientation
