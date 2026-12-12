import OAI.Geometry.Skein.Projection.Subdivision

/-!
Define the map of a closed movie using a generic perturbation. It is unique up to equivalence and
respects concatenation.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff

open GenericProjection GenericProjection.FiberFamily GenericProjection.FiberFamily.IncidenceBounds
namespace GenericSlices

abbrev parameters := (ℝ×ℝ)×ℝ

variable {g : ℝ×SpaceTime→ℝ} {σ : ℝ→FramedSurface}

def sliceEmbedding (σ : ℝ→FramedSurface) (g : ℝ×SpaceTime→ℝ) :
    SliceEmbedding SpaceTime parameters where
 pos j := j.2
 loc j v := (j.1.2, v)
 cutoff j v := g (j.1.1, j.1.2, v)
 support j := (σ j.1.1).support
 conormal j := (σ j.1.1).conormal

lemma smoothEmbedding (n : ContDiff ℝ ∞ g) : (sliceEmbedding σ g).SmoothEmbedding := by
 refine ⟨contDiff_snd, contDiff_fst.fst.snd.prodMk contDiff_snd,
    n.comp (contDiff_fst.fst.fst.prodMk (contDiff_fst.fst.snd.prodMk contDiff_snd)),
     fun j _ _ => congrArg Prod.snd, ?_⟩
 intro j v
 rw [show GenericProjection.D ((sliceEmbedding σ g).loc j) v = _ from
    ((hasFDerivAt_const j.1.2 v).prodMk (hasFDerivAt_id v)).fderiv]
 exact fun _ _ => congrArg Prod.snd

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]

variable {q : PerturbationFamily SpaceTime Θ SpaceTime}

def frequentlyGeneric (u : SliceEmbedding SpaceTime parameters)
    (q : PerturbationFamily SpaceTime Θ SpaceTime) (t : Θ) :=
 let r := u.fiberFamily q
 FrequentlyGeneric r t ∧ FrequentlyRegular r t ∧ ¬ HasDegeneracy r t

lemma frequently_generic (σ) (n : ContDiff ℝ ∞ g)
 (l : InterpolatesPolynomials q 23) :
 LowerDimensional {t|¬frequentlyGeneric (sliceEmbedding σ g) q t}:=by
 have f := (smoothEmbedding (σ := σ) n).incidenceBounds l

 refine ((f.frequently_generic (by simp) ?_).union
     ((f.frequently_regular (by simp [Module.finrank_prod]) ?_).union
    (f.degeneracy_small (by simp [parameters,Module.finrank_prod])))).mono ?_

 · rintro _ _ _ _ _ d
   refine Set.disjoint_left.mpr ?_
   rintro _ ⟨_, rfl⟩ ⟨_, e⟩; exact d.ne (congrArg Prod.fst e).symm
 · rintro _ _ _ d
   refine Set.disjoint_left.mpr ?_
   rintro _ ⟨_, rfl⟩ ⟨_, e⟩; exact d.ne (congrArg (fun z : SpaceTime => z.2.1) e).symm
 intro θ v
 change ¬ frequentlyGeneric _ _ _ at v
 simp only [mem_union, mem_ofPred_eq]
 unfold frequentlyGeneric at v; tauto

variable {θ : Θ}

def perturbedMovie (σ : ℝ→FramedSurface) (q : PerturbationFamily SpaceTime Θ SpaceTime)
    (g : ℝ×SpaceTime→ℝ) (θ : Θ) :
    ℝ→FramedSurface := fun z =>
 (σ z).pullback (perturb q g z θ)

omit [FiniteDimensional ℝ Θ] in
lemma locally_projectable (n : ContDiff ℝ ∞ g) (i : InterpolatesPolynomials q 23)
 (θ : Θ) (p t x : ℝ) :
 ((sliceEmbedding σ g).fiberFamily q).link ((p, t), x) θ = (perturbedMovie σ q g θ p).slice t := by

 unfold SliceEmbedding.fiberFamily perturbedMovie
 unfold SliceEmbedding.link
 unfold FramedSurface.slice
 refine congr (congrArg FramedCurve.mk rfl) (funext fun v => ?_)
 have k :=
   ((((smooth_perturb i n).comp (f := Prod.mk (p, θ))
           (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (t, v)).hasFDerivAt.comp v
   ((hasFDerivAt_const t v).prodMk (hasFDerivAt_id _))).fderiv

 exact congrArg (ContinuousLinearMap.comp _) k

variable {t p : ℝ}

def ProjectableTime (W : FramedSurface) (t : ℝ) :=
  W.projectableSlice t ∧ ∃ᶠ s in 𝓝[>] t, W.genericSlice s

omit [FiniteDimensional ℝ Θ] in
lemma visible (n : ContDiff ℝ ∞ g) (i : InterpolatesPolynomials q 23)
   (b : frequentlyGeneric (sliceEmbedding σ g) q θ)
   (h : RegularSlice (perturbedMovie σ q g θ) p t)
   (a : ∀ᶠ w in 𝓝 t, ∀x, (sliceEmbedding σ g).Active q ((p, w), x) θ) :
    ProjectableTime (perturbedMovie σ q g θ p) t := by
 have m := (b.1 p t).and_eventually (eventually_nhdsWithin_of_eventually_nhds a)
 let u := ((sliceEmbedding σ g).fiberFamily q)
 refine ⟨fun _ _ => ⟨fun x _ => (b.2.1 (p, t) x).mono ?_, fun x _ => ?_, fun x _ => ?_⟩, m.mono ?_⟩
 · intro v y
   have w:¬ Singular u ((p, t), v) θ := y
   have L := by_contra (fun k => w ⟨a.self_of_nhds _, k⟩)
   unfold u at L; rw [locally_projectable n i] at L
   obtain ⟨A, r, c⟩ :=
     (h.genericFiberAt v (FramedCurve.generic_of_regular _ _ L.1 L.2)).regular_branches L.1 L.2
   exact ⟨_, _, c.eventually_sorted.self_of_nhds.1⟩

 · apply h.countable_fiber
   have j:{z∈u.fiber ((p,t),x) θ | vx (u.conormal ((p,t),x) θ z)=0}.Countable:=
      by_contra fun k => b.2.2 ⟨((p, t), x), a.self_of_nhds _, .inr k⟩
   unfold FiberFamily.fiber FiberFamily.conormal u at j
   rw [locally_projectable n i] at j
   exact j
 · intro y v
   refine Projection.visible _ fun ⟨j₂, j₁⟩ => b.2.2 ⟨((p, t), x), a.self_of_nhds x,
    .inl ⟨_, y, ⟨⟨a.self_of_nhds _, v, rfl⟩, ?_, ?_⟩⟩⟩
   · unfold FiberFamily.conormal;rw [locally_projectable n i];exact j₁
   unfold FiberFamily.conormal;rw [locally_projectable n i];exact j₂
 rintro s ⟨w, y⟩ x
 exact by_contra fun f => w ⟨x, y x, by rw [locally_projectable n i]; exact f⟩

end GenericSlices

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff

open GenericSlices
namespace FramedSurface

variable {W : FramedSurface} {a b : ℝ}

theorem genericMovie (k : a < b) (day : ∀t ∈ Ioo a b, ProjectableTime W t)
    {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    {σ : J→ FramedSurface} {p : J} (pic : RegularMovie σ p a b) (q : W = σ p) :
      W.GenericMovie a b := by
 subst W
 refine ⟨k, pic.begin, pic.end_, ?_, ?_⟩
 · intro t m
   by_contra! h
   rw [eventually_nhdsWithin_iff] at h
   obtain ⟨s, u, e⟩ :=
      (((show ∀ᶠ w in 𝓝[>]t, t < w from self_mem_nhdsWithin).and
        (eventually_nhdsWithin_of_eventually_nhds (show ∀ᶠ w in 𝓝 t, w < b from gt_mem_nhds m.2))).and
        (eventually_nhdsWithin_of_eventually_nhds h.eventually_nhds)).exists
   exact (day s ⟨m.1.trans_lt u.1, u.2⟩).2
      (eventually_nhdsWithin_iff.mpr (e.mono (fun _ n g => n (lt_trans u.1 g))))
 intro t v
 rcases lt_or_eq_of_le v.1 with j|rfl
 · rcases lt_or_eq_of_le v.2 with l|rfl
   · exact (day t ⟨j, l⟩).1
   exact (pic.regularSlab t v).projectableSlice pic.end_
 exact (pic.regularSlab _ v).projectableSlice pic.begin

end FramedSurface
variable {a b : ℝ} {B : Set ℝ} {σ : ℝ→FramedSurface} {U : Set TransversePlane}

open GenericProjection

structure AdmissiblePerturbation (B : Set ℝ) (σ : ℝ→FramedSurface) (U : Set TransversePlane)
    (a b : ℝ)
    (f : ℝ→SpaceTime→SpaceTime) : Prop where
 smooth : ContDiff ℝ ∞ (uncurry f)
 invertible(p : ℝ)(h : p ∈ B) : SmoothInvertible (f p)
 fixedOutside(p : ℝ)(e : SpaceTime)(h : (p, e.1) ∉ U) : f p e = e
 uniformSupport : ∃K : Set Space, IsCompact K ∧ ∀p e, e.2 ∉ K→f p e = e
 regularMovie(p : ℝ)(h : p ∈ B) : RegularMovie (fun z => (σ z).pullback (f z)) p a b

structure GenericPerturbation (B : Set ℝ) (σ : ℝ→FramedSurface) (U : Set TransversePlane) (a b : ℝ)
    (f : ℝ→SpaceTime→SpaceTime) : Prop extends AdmissiblePerturbation B σ U a b f where
 projectableTime (p : ℝ) (h : p ∈ B) (w : ℝ) (k : (p, w) ∈ U) : ProjectableTime ((σ p).pullback (f p)) w

lemma exists_genericPerturbation
 (c : IsCompact B)
 (j : ∀p ∈ B, RegularMovie σ p a b)
 (u : IsOpen U)
 (e : U ⊆ Prod.snd ⁻¹' Ioo a b) :
 ∃(Θ : Type) (_ : NormedAddCommGroup Θ) (_ : NormedSpace ℝ Θ) (_ : FiniteDimensional ℝ Θ),

  ∃f : Θ→ℝ→SpaceTime→SpaceTime, ContDiff ℝ ∞ (fun x : (Θ×ℝ)×SpaceTime => f x.1.1 x.1.2 x.2)
   ∧ f 0 = (fun _ v => v)
   ∧ (∃K : Set Space, IsCompact K ∧ ∀θ p v, v.2 ∉ K→ f θ p v = v)
   ∧ (∀ᶠ θ in 𝓝 (0 : Θ), AdmissiblePerturbation B σ U a b (f θ))
   ∧ ∃ᶠ θ in 𝓝 (0 : Θ), GenericPerturbation B σ U a b (f θ) := by
 let D: Set (ℝ×SpaceTime):={x| x.1∈B ∧ x.2∈ (σ x.1).slab a b}
 have k : IsCompact D := (UpperCompactAt.around (Y := ℝ) (s := fun x => (σ x.2).slab a b)
   (p := 0) c fun x y => UpperCompactAt.back (s := fun z => (σ z).slab a b) Prod.snd continuousAt_snd (j x y).regularSlab.compact_slab).compact
 let A: Set (ℝ×SpaceTime):= {x| (x.1,x.2.1)∈U}
 obtain ⟨g, n, v, t, l, _⟩ :=
   cutoff k (show IsOpen A from u.preimage (continuous_fst.prodMk continuous_snd.fst))
 obtain ⟨Θ, _, _, _, q, i⟩ :=
   InterpolatesPolynomials.exists_polynomial_family SpaceTime SpaceTime 23
 let f := fun θ p => perturb q g p θ
 let L := (Prod.snd ∘ Prod.snd) '' (closure (support g))
 have l' : IsCompact L := l.image continuous_snd.snd
 have d(θ p x)(m : x.2 ∉ L) : f θ p x = x := perturb_eq_self q
   (by_contra fun y=>m (mem_image_of_mem _ (subset_closure <| mem_support.mpr y))) θ

 have p(θ p)(x : SpaceTime) (m : (p, x.1) ∉ U) : f θ p x = x := perturb_eq_self q
   (by_contra fun y => m (t (mem_support.mpr y))) θ
 have event : ∀ᶠ θ in 𝓝 (0 : Θ), AdmissiblePerturbation B σ U a b (f θ) := by
   filter_upwards [eventually_invertible_perturb c i n l] with θ w
   have o := (smooth_perturb i n).comp (f := fun z : ℝ×SpaceTime => ((z.1, θ), z.2))
     ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
   exact ⟨o, w, p θ, ⟨L, l', d θ⟩, fun x y => (j x y).pullback_spatial
       o (w x y) (fun z b => p θ _ _ (fun m => b (e m))) ⟨L, l', Eventually.of_forall (d θ)⟩⟩
 refine ⟨Θ, _, _, inferInstance, f, (smooth_perturb i n).comp
      ((contDiff_fst.snd.prodMk contDiff_fst.fst).prodMk contDiff_snd),
      funext fun z => perturb_zero .., ⟨L, l', d⟩, event, ?_⟩
 have h : ∃ᶠ θ in 𝓝 (0 : Θ), frequentlyGeneric (sliceEmbedding σ g) q θ :=
    ((mem_closure_iff_frequently.mp ((frequently_generic σ n i).dense 0))).mono fun _ w => not_not.mp w
 refine (h.and_eventually event).mono ?_
 rintro θ ⟨k, dθ⟩
 refine ⟨dθ, fun x y w m => GenericSlices.visible n i k
    ((dθ.regularMovie x y).regularSlab _ (Ioo_subset_Icc_self (e m))) ?_⟩
 filter_upwards [((continuousAt_const (x := w)).prodMk continuousAt_id).eventually
    (u.eventually_mem m)] with z hza v' E mem

 let r : SpaceTime := f θ x (z, v', E)
 have h : r.1 ∈ Ioo a b := by
   by_contra w
   have o := p θ x r (fun i => w (e i))
   have k : r = (z, v', E) := (dθ.invertible x y).bijective.1 o
   rw [k] at w
   exact w (e hza)
 refine ⟨?_, FramedLocus.opens _ ?_ mem⟩
 · intro none
   have m : f θ x (z, v', E) = (z, v', E) := perturb_eq_self q none θ
   exact v (show (x, z, v', E) ∈ D∩A from ⟨⟨y, Ioo_subset_Icc_self (e hza), m ▸
     show f θ x (z, v', E) ∈ (σ x).support from mem⟩, hza⟩) none
 exact ((j x y).regularSlab _ (Ioo_subset_Icc_self h)).framedLocus r.2 |>.pull
    (r := fun z : parameters => z.1.1) (p := ((x, z), v')) (Eventually.of_forall fun _ => contDiffAt_fst.fst)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff

def ClosedMovieMap (W : FramedSurface) (a b : ℝ) (i : ClosedMap) :=
  ∃Z, (movieCondition a b).ConnectedBy W Z ∧ ClosedTiling true Z a b i

variable {a b : ℝ} {W Z : FramedSurface} {i j : ClosedMap}
open Real

lemma ClosedMovieMap.admissible (h:ClosedMovieMap W a b i): AdmissibleMovie W a b:= h.choose_spec.1.first

lemma ClosedTiling.closedMovieMap (h : ClosedTiling true W a b i) (s : AdmissibleMovie W a b) :
    ClosedMovieMap W a b i :=
   ⟨W, PathCondition.ConnectedBy.refl s, h⟩

lemma ClosedMovieMap.congr (h : ClosedMovieMap W a b i) (e : i.Homotopic j) :
    ClosedMovieMap W a b j :=
   ⟨_, h.choose_spec.1, h.choose_spec.2.congr e⟩

lemma ClosedMovieMap.isotopy_invariant (h : ClosedMovieMap W a b i)
    (e : (movieCondition a b).ConnectedBy Z W) :
    ClosedMovieMap Z a b i :=
   ⟨_, e.trans h.choose_spec.1, h.choose_spec.2⟩

namespace ClosedTiling

theorem isotopic_maps_equivalent (x : ClosedTiling true W a b i)
   (y : ClosedTiling true Z a b j)
   (p : (movieCondition a b).ConnectedBy W Z) : i.Homotopic j := by
 obtain ⟨σ, v, rfl, rfl⟩ := p
 let U := Ioo (0 : ℝ) 1 ×ˢ Ioo a b
 obtain ⟨Θ, _, _, _, f, _, _, _, _, r⟩ := exists_genericPerturbation
    (B := unitSegment) isCompact_Icc (σ := σ) v
    (U := U) (isOpen_Ioo.prod isOpen_Ioo) (subset_trans subset_rfl fun _ k => k.2)
 obtain ⟨θ, h⟩ := r.exists
 let σ' (z) := (σ z).pullback (f θ z)
 have atZ : σ' 0 = σ 0 := by
   unfold σ'

   rw [show f θ 0 = (fun x => x) from funext fun t => h.fixedOutside _ _
       (fun q => lt_irrefl _ q.1.1), FramedSurface.pullback_id]
 have atO : σ' 1 = σ 1 := by
    unfold σ'
    rw [show f θ 1 = (fun x => x) from funext fun t => h.fixedOutside _ _
        (fun q => lt_irrefl _ q.1.2), FramedSurface.pullback_id]
 rw [←atO] at y; rw [←atZ] at x
 exact unique (persists (σ := σ') isPreconnected_Icc
    (show ∀p ∈ unitSegment, RegularSlab σ' p a b from fun p i => (h.regularMovie p i).regularSlab)
    (by
      intro p d
      rcases lt_or_eq_of_le d.1 with n|rfl
      · rcases lt_or_eq_of_le d.2 with m|w
        · exact (FramedSurface.genericMovie
            (W := σ' p) x.lt
            (fun t e => h.projectableTime p d _ ⟨⟨n, m⟩, e⟩) (h.regularMovie p d) rfl).exists_closedTiling (h.regularMovie p d).regularSlab
        exact w.symm ▸ ⟨_, y⟩
      exact ⟨_, x⟩)
     zero_mem_unitSegment one_mem_unitSegment x) y (h.regularMovie 1 one_mem_unitSegment).regularSlab

end ClosedTiling

theorem ClosedMovieMap.unique (x : ClosedMovieMap W a b i) (y : ClosedMovieMap W a b j) :
    i.Homotopic j :=
 x.choose_spec.2.isotopic_maps_equivalent y.choose_spec.2
   (x.choose_spec.1.symm.trans y.choose_spec.1)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff

variable {a b t : ℝ} {W : FramedSurface} {i j : ClosedMap}

lemma RegularMovie.glue {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  {σ : J→FramedSurface} {p : J} (v : RegularMovie σ p a t)(w : RegularMovie σ p t b) :
    RegularMovie σ p a b :=
 ⟨fun _ d => (le_total _ t).elim (fun e => v.regularSlab _ ⟨d.1, e⟩)
    (fun e => w.regularSlab _ ⟨e, d.2⟩), v.span.trans w.span, v.begin, w.end_⟩

structure LocalizedPerturbation (W : FramedSurface) (T : Set ℝ) (f : ℝ→SpaceTime→SpaceTime) :
    Prop where
 smooth : ContDiff ℝ ∞ (uncurry f)
 invertible(t : ℝ)(g : t ∈ unitSegment) : SmoothInvertible (f t)
 fixedOutside(p : ℝ)(e : SpaceTime)(h : e.1 ∉ T) : p ∈ unitSegment→ f p e = e
 bound : ∃K : Set Space, IsCompact K ∧ ∀p e, e.2 ∉ K→f p e = e
 base : f 0 = fun x => x
 projectableTime (u : ℝ) (k : u ∈ T) : GenericSlices.ProjectableTime (W.pullback (f 1)) u

lemma perturb_to_generic (v : AdmissibleMovie W a b) (T : Set ℝ) (u : IsOpen T) (e : T ⊆ Ioo a b) :
 ∃f, LocalizedPerturbation W T f := by
 obtain ⟨Θ, _, _, _, f, c, n, ⟨L, l, m⟩, h, o⟩ := exists_genericPerturbation isCompact_Icc
    (B := unitSegment) (σ := fun _ => W) (fun p _ => show (movieCondition a b).valid _ p from v.sits)
    (u.preimage (Y := ℝ) (f := @Prod.snd ℝ ℝ) continuous_snd) (preimage_mono e)

 obtain ⟨θ, x, y⟩ := (o.and_eventually
    (show ∀ᶠ t in 𝓝 (0 : Θ), ∀p ∈ unitSegment, AdmissiblePerturbation unitSegment (fun _ => W) (Prod.snd ⁻¹' T) a b (f (p • t)) from
      UpperCompactAt.near_uniform isCompact_Icc fun p _ =>
         ((continuousAt_snd.smul continuousAt_fst (b := ((0 : Θ), p)))).eventually (smul_zero (A := Θ) p ▸ h))).exists
 refine ⟨fun t => f (t • θ) t, c.comp
      (((contDiff_fst.smul contDiff_const).prodMk contDiff_fst).prodMk contDiff_snd),
     fun p i => (y p i).invertible p i,
     fun p w j i => (y p i).fixedOutside p _ j, ⟨_, l, fun _ => m _ _⟩,
     show f (0•θ) _=_ by rw [zero_smul,n],?_⟩
 intro w i
 rw [one_smul]
 exact x.projectableTime _ one_mem_unitSegment w i

variable {T : Set ℝ} {f : ℝ→SpaceTime→SpaceTime}

lemma LocalizedPerturbation.change (d : LocalizedPerturbation W T f) (v : AdmissibleMovie W a b)
    (e : T ⊆ Ioo a b)
 (p) (i : p ∈ unitSegment) :
    RegularMovie (fun q => W.pullback (f q)) p a b :=
 RegularMovie.pullback_spatial (σ := fun _ => W) v.sits d.smooth (d.invertible p i)
   (fun _ a => d.fixedOutside p _ (fun w => a (e w)) i)
   ⟨_, d.bound.choose_spec.1, Eventually.of_forall d.bound.choose_spec.2⟩

lemma exists_generic_movie (v : AdmissibleMovie W a b) :
 ∃f, LocalizedPerturbation W (Ioo a b) f ∧ ∃ i, ClosedTiling true (W.pullback (f 1)) a b i ∧
   ClosedMovieMap W a b i := by
 obtain ⟨f, h⟩ := perturb_to_generic v _ isOpen_Ioo subset_rfl

 have k := h.change v subset_rfl _ one_mem_unitSegment
 obtain ⟨i, c⟩ :=
   (FramedSurface.genericMovie k.span h.projectableTime k rfl).exists_closedTiling (σ := fun q => W.pullback (f q))
     k.regularSlab
 refine ⟨f, h, i, c, _, ⟨fun p => W.pullback (f p), h.change v subset_rfl,
      ?_, rfl⟩, c⟩
 dsimp
 rw [h.base, FramedSurface.pullback_id]

lemma ClosedMovieMap.exists_map (v : AdmissibleMovie W a b) : ∃ i, ClosedMovieMap W a b i := by
 obtain ⟨_, _, _, _, g⟩ := exists_generic_movie v
 exact ⟨_, g⟩

open OAI.Topology.AlexanderSpanier in
lemma degree_of_diffeomorphism (f : SpaceTime→SpaceTime)
  (k : SmoothInvertible f) (e : ∀w : SpaceTime, w.1 ∉ Ioo a b→ f w = w) {d : Bool}
  (w : ClosedTiling d (W.pullback f) a b i) :
    EulerBound (W.slab a b) 3 (-i.q) := by
 have j : (W.pullback f).slab a b = f ⁻¹' W.slab a b := by
   refine Set.ext fun t => ?_
   have v : t.1 ∈ Icc a b ↔ (f t).1 ∈ Icc a b := by
     by_cases m : f t = t
     · rw [m]
     exact iff_of_true (by_contra fun y => m (e _ (fun z => y (Ioo_subset_Icc_self z))))
       (by_contra fun y => m (k.bijective.1 (e _ (fun z => y (Ioo_subset_Icc_self z)))))
   exact and_congr v Iff.rfl

 have c := w.degree.image (f := f) k.smooth.continuous.continuousOn k.bijective.1.injOn
 rwa [j, k.bijective.2.image_preimage] at c

lemma exists_localizedPerturbation (v : ClosedMovieMap W a b i) :
  ∃f, LocalizedPerturbation W (Ioo a b) f ∧ ClosedTiling true (W.pullback (f 1)) a b i := by
 obtain ⟨f, h, j, c, m⟩ := exists_generic_movie v.admissible
 exact ⟨f, h, c.congr (m.unique v)⟩

open OAI.Topology.AlexanderSpanier in
lemma ClosedMovieMap.degree (v : ClosedMovieMap W a b i) : EulerBound (W.slab a b) 3 (-i.q) := by
 obtain ⟨_, k, m⟩ := exists_localizedPerturbation v
 exact degree_of_diffeomorphism _ (k.invertible _ one_mem_unitSegment)
   (fun _ e => k.fixedOutside _ _ e one_mem_unitSegment) m

theorem ClosedMovieMap.compose (v : ClosedMovieMap W a t i) (w : ClosedMovieMap W t b j) :
 i.target = j.source ∧ ClosedMovieMap W a b (i.vcomp j) := by
 let T := Ioo a t ∪ Ioo t b
 have e : T ⊆ Ioo a b := union_subset
     (Ioo_subset_Ioo (le_rfl) (RegularMovie.span w.admissible).le)
     (Ioo_subset_Ioo (RegularMovie.span v.admissible).le le_rfl)
 obtain ⟨f, h⟩ :=
   perturb_to_generic (RegularMovie.glue v.admissible w.admissible) T (isOpen_Ioo.union isOpen_Ioo)
     e

 let σ : ℝ→FramedSurface := fun p => W.pullback (f p)
 have z:σ 0=W:=by simp [σ,h.base,FramedSurface.pullback_id]
 have s : AdmissibleMovie W a b := RegularMovie.glue v.admissible w.admissible
 have m(p) (q : p ∈ unitSegment) : RegularMovie σ p a b := h.change s e p q
 have l : a < t := RegularMovie.span v.admissible
 have n : t < b := RegularMovie.span w.admissible
 have c (p) (x : p ∈ unitSegment) : (σ p).genericSlice t := by
    unfold σ FramedSurface.genericSlice
    rw [slice_pullback_eq W h.smooth (fun _ => h.fixedOutside _ _ (by simp [T]) x)]
    exact RegularMovie.end_ v.admissible
 have p (k) (x : k ∈ unitSegment) : RegularMovie σ k a t :=
    ⟨(m k x).regularSlab.part le_rfl n.le, l, (m k x).begin, c k x⟩
 have q (k) (x : k ∈ unitSegment) : RegularMovie σ k t b :=
    ⟨(m k x).regularSlab.part l.le le_rfl, n, c k x, (m k x).end_⟩
 obtain ⟨i, g⟩ := (FramedSurface.genericMovie l
     (fun _ x => h.projectableTime _ (.inl x)) (p 1 one_mem_unitSegment) rfl).exists_closedTiling (σ := σ) (p _ one_mem_unitSegment).regularSlab
 obtain ⟨j, b'⟩ := (FramedSurface.genericMovie n
     (fun _ x => h.projectableTime _ (.inr x)) (q 1 one_mem_unitSegment) rfl).exists_closedTiling (σ := σ) (q _ one_mem_unitSegment).regularSlab

 have ⟨E, u⟩ := ClosedTiling.comp
    (g.congr (ClosedMovieMap.unique ⟨σ 1, ⟨σ, p, z, rfl⟩, g⟩ v)) (b'.congr (ClosedMovieMap.unique ⟨σ 1, ⟨σ, q, z, rfl⟩, b'⟩ w))
 exact ⟨E, σ 1, ⟨σ, m, z, rfl⟩, u⟩

end

end OAI.Geometry.Skein.Projection
