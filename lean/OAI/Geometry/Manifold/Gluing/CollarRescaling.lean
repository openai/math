import OAI.Geometry.Manifold.Surface.ChartExtension

/-!
Smooth increasing rescalings shorten a collar while leaving its germ at height zero unchanged.
-/

namespace OAI.Geometry.Manifold.Gluing

open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
open Surface Surface.ChartExtension

structure CollarRescaling where
  p : ℝ → ℝ
  regular : IsIncreasingDiffeomorph p
  germ : p =ᶠ[𝓝 0] id
  one : p 1 ≤ 1

namespace CollarRescaling
variable (R : CollarRescaling)

instance : CoeFun CollarRescaling (fun _ => ℝ → ℝ) := ⟨p⟩

@[simp] lemma zero : R.p 0 = 0 := R.germ.eq_of_nhds

def half (t : Half) : Half :=
  ⟨R.p t, R.zero ▸ R.regular.strictMono.monotone t.2.1, lt_of_lt_of_le
      (R.regular.strictMono t.2.2) R.one⟩

@[simp] lemma half_zero : R.half 0 = 0 := Subtype.ext R.zero

lemma isOpenEmbedding_half : IsOpenEmbedding R.half := by
  let E := R.regular.homeomorph
  refine ⟨(IsEmbedding.of_comp_iff (show IsEmbedding (Subtype.val : Half →
          ℝ) from IsEmbedding.subtypeVal)).mp (E.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
  have h (t : Half) : t ∈ range R.half ↔ t.val < R.p 1 := by
    constructor
    · rintro ⟨u, rfl⟩; exact R.regular.strictMono u.2.2
    intro a; obtain ⟨u, H⟩ := R.regular.surjective t
    have A : (0 : ℝ) ≤ u := R.regular.strictMono.le_iff_le.mp (by rw [R.zero, H]; exact t.property.1)
    have B : u < 1 := R.regular.strictMono.lt_iff_lt.mp (by rw [H]; exact a)
    exact ⟨⟨u, A, B⟩, Subtype.ext H⟩
  rw [show range R.half = (Subtype.val : Half → ℝ) ⁻¹' Iio (R.p 1) from Set.ext h]; exact isOpen_Iio.preimage continuous_subtype_val

lemma half_germ : ∀ᶠ t : Half in 𝓝 0, R.half t = t := by
  filter_upwards [(continuous_subtype_val.continuousAt (x := (0 : Half))).eventually R.germ] with t
    ht
  exact Subtype.ext ht

def pos (t : OpenUnit) : OpenUnit := ⟨R.p t, R.zero ▸ R.regular.strictMono t.2.1,
    lt_of_lt_of_le (R.regular.strictMono t.2.2) R.one⟩

lemma pos_local : unitIntervalAtlas.LocalDiffeo unitIntervalAtlas R.pos := localDiffeo_interval _ _ <|
    SmoothStructure.LocalDiffeo.comp (localDiffeo_val 0 1) R.regular.diffeomorph.isLocalDiffeomorph

lemma exists_short (d : ℝ) (h : 0 < d) (a : d ≤ 1) : ∃ R : CollarRescaling, R.p 1 < d := by
  let k := d / 4
  have kP : 0 < k := div_pos h (by norm_num)
  let l := fun x : ℝ => k*x+2*k
  have hd : IsIncreasingDiffeomorph id := by rw [show (id:ℝ → ℝ) = fun x => 1*x+0 from by ext; simp]; exact IsIncreasingDiffeomorph.affine zero_lt_one
  have hz : IsIncreasingDiffeomorph l := IsIncreasingDiffeomorph.affine kP
  have Q : k < 2*k := by linarith
  let p := IsIncreasingDiffeomorph.blend k (2*k) id l
  have S : IsIncreasingDiffeomorph p := IsIncreasingDiffeomorph.of_blend hd hz Q <| by
    intro x hx; dsimp only [l, id]; refine le_trans hx.2 ?_
    nlinarith [lt_of_lt_of_le kP hx.1]
  have near : p =ᶠ[𝓝 0] id := by
    filter_upwards [eventually_le_nhds kP] with t ht
    exact IsIncreasingDiffeomorph.blend_left Q ht
  have P : p 1 < d := by
    rw [show p 1 = l 1 from IsIncreasingDiffeomorph.blend_right Q (by dsimp only [k]; linarith)]
    dsimp only [l, k]; linarith
  exact ⟨⟨p, S, near, (P.le.trans a)⟩, P⟩

include R in
lemma lt_endpoint (t : Half) : (R.half t).val < R.p 1 := R.regular.strictMono t.2.2

omit R in
lemma exists_range_subset {A : Set ↥Half} (h : A ∈ 𝓝 0) :
    ∃ R : CollarRescaling, ∀ t : Half, R.half t ∈ A := by
  obtain ⟨a, H, J⟩ := Metric.mem_nhds_iff.mp h
  let k : ℝ := min 1 a
  have h1 : 0 < k := lt_min zero_lt_one H
  obtain ⟨R, w⟩ := exists_short k h1 (min_le_left _ _)
  refine ⟨R, fun t => J ?_⟩
  change dist ((R.half t).1) (0 : ℝ) < a
  rw [dist_zero_right, Real.norm_of_nonneg (R.half t).property.1]
  exact lt_of_lt_of_le ((R.lt_endpoint t).trans w) (min_le_right _ _)

end CollarRescaling

variable (R : CollarRescaling)
variable {M N X Y K : Type} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K] {n : ℕ}
variable {S T : OpenManifold n} {f : X ≃ₜ Y}
namespace Collar

def rescale (P : Collar X M) : Collar X M :=
  ⟨P.map ∘ Prod.map id R.half, P.emb.comp (IsOpenEmbedding.id.prodMap R.isOpenEmbedding_half), by
    rw [show (P.map ∘ Prod.map id R.half) ∘ zeroSection = P.map ∘ zeroSection from funext (by intro x; change P.map (x, R.half 0) = _; rw [CollarRescaling.half_zero]; rfl)]
    exact P.closed⟩

variable {R} (A : Collar X M)

lemma rescale_boundary : (A.rescale R).boundary = A.boundary := by
  funext x
  change A.map (x, R.half 0) = A.map (x, 0)
  rw [CollarRescaling.half_zero]

end Collar

namespace CollaredManifold

def rescale (P : CollaredManifold X S) : CollaredManifold X S := by
  refine ⟨P.collar.rescale R, P.inner, fun x => ?_, ?_⟩
  · rw [Collar.rescale_boundary]; exact P.mem_inner_iff _
  rw [show P.inner.pull _ _ = P.innerCollar ∘ Prod.map id R.pos from funext (fun x => ?_)]
  · exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod S.atlas.id_local
        R.pos_local) P.collar_local
  apply P.inner.open_emb.injective; exact (P.inner.map_pull ..).trans (P.map_innerCollar (x.1, R.pos x.2)).symm

variable {e : S.atlas.Diffeo T.atlas} {P : CollaredManifold X S} {Q : CollaredManifold Y T}

theorem preservesGerm_rescale :
    P.PreservesCollarGerm (P.rescale R) (show S.atlas.Diffeo S.atlas from Diffeomorph.refl ..)
      (Homeomorph.refl _) := by
  refine ⟨?_, Diffeomorph.refl .., fun _ => rfl⟩
  filter_upwards [R.half_germ] with t ht
  intro x; exact congrArg P.collar.map (Prod.ext rfl ht.symm)

end CollaredManifold

end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
variable (R : CollarRescaling)
namespace CollarRescaling

def band : Band → Band := by
  classical
  exact fun t => if h : t ∈ range Band.pos then Band.pos (R.half h.choose)
    else Band.neg (R.half ((Band.pos_or_neg t).resolve_left h).choose)

lemma band_pos (t : Half) : R.band (Band.pos t) = Band.pos (R.half t) := by
  simp only [band, dite_eq_left (mem_range_self _)]
  rw [Band.closed_pos.injective (mem_range_self _).choose_spec]

lemma band_neg (t : Half) : R.band (Band.neg t) = Band.neg (R.half t) := by
  classical
  by_cases h : t = 0
  · subst t; simp only [Band.neg_zero, CollarRescaling.half_zero]; exact Eq.trans (R.band_pos 0) (by simp)
  have H : Band.neg t ∉ range Band.pos := fun ⟨u, k⟩ => h ((Band.neg_eq_pos_iff.1 k.symm).1)
  rw [band, dite_eq_right H]; congr
  exact Band.closed_neg.injective (((Band.pos_or_neg (Band.neg t)).resolve_left H).choose_spec)

lemma band_germ : R.band =ᶠ[𝓝 0] id := by
  classical

  let g : Band → Half := fun x => ⟨|x.val|, abs_nonneg _, abs_lt.mpr x.property⟩
  have h :=
    (show Continuous g from Continuous.subtype_mk (continuous_subtype_val.abs) _).continuousAt
      (x := (0 : Band))
  have k : g 0 = 0 := Subtype.ext (abs_zero)
  change Tendsto g _ (𝓝 (g 0)) at h
  rw [k] at h
  filter_upwards [h.eventually R.half_germ] with t ht
  change R.band t = t
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · have l : g (Band.pos t) = t := Subtype.ext (abs_of_nonneg t.2.1)
    rw [l] at ht; rw [R.band_pos, ht]
  · have l : g (Band.neg t) = t := Subtype.ext (by change |-t.val| = _; rw [abs_neg]; exact abs_of_nonneg t.2.1)
    rw [l] at ht; rw [R.band_neg, ht]

lemma band_local : bandAtlas.LocalDiffeo bandAtlas R.band := by
  intro t; by_cases h : t = 0
  · subst t; exact SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (bandAtlas.id_local _) R.band_germ.symm
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · have l : t ≠ 0 := fun e => h (by rw [e]; rfl)
    obtain ⟨s, rfl⟩ := Band.exists_toHalf l
    apply SmoothStructure.LocalDiffeoAt.cancel_right (localDiffeo_posBand s)
    rw [show R.band ∘ posBand = posBand ∘ R.pos from funext fun x => R.band_pos (toHalf x)]
    exact SmoothStructure.LocalDiffeo.comp R.pos_local localDiffeo_posBand _
  have l : t ≠ 0 := fun e => h (by rw [e, Band.neg_zero])
  obtain ⟨s, rfl⟩ := Band.exists_toHalf l
  apply SmoothStructure.LocalDiffeoAt.cancel_right (localDiffeo_negBand s)
  rw [show R.band ∘ negBand = negBand ∘ R.pos from funext fun x => R.band_neg (toHalf x)]
  exact SmoothStructure.LocalDiffeo.comp R.pos_local localDiffeo_negBand _

end CollarRescaling

end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing.CollaredManifold

open Set Function _root_.Topology TopologicalSpace Filter _root_.Manifold
open scoped ContDiff
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ} {T S : OpenManifold n} {P : CollaredManifold X T} {Q : CollaredManifold Y S} {f : X ≃ₜ Y}
  {e : T.X → S.X}

lemma smooth_boundaryMap {g : P.inner.domain.X → Q.inner.domain.X}
    (h : ∀ a t, f (P.collar.map (a, t)) = Q.collar.map (e a, t))
    (G : ∀ x, f (P.inner.f x) = Q.inner.f (g x))
    (U : P.inner.domain.atlas.LocalDiffeo Q.inner.domain.atlas g) :
      T.atlas.SmoothMap S.atlas e := by

  let t : OpenUnit := ⟨1/2, by norm_num, by norm_num⟩
  have y (x) : g (P.innerCollar x) = Q.innerCollar (Prod.map e id x) := by
    apply Q.inner.open_emb.injective
    rw [← G, Q.map_innerCollar, P.map_innerCollar]; exact h x.1 (toHalf x.2)
  have E :
      (T.atlas.prod unitIntervalAtlas).SmoothMap (S.atlas.prod unitIntervalAtlas) (Prod.map e id) :=
    fun x => SmoothStructure.contMDiffAt_cancel_left (Q.innerCollar_local (Prod.map e id x)) (fun {x y} k => Q.collar.inner_emb.injective (by rw [← Q.map_innerCollar, ← Q.map_innerCollar, k])) (?_ : _)
  exact ((contMDiff_fst.comp E).comp (contMDiff_id.prodMk (contMDiff_const (c := t))))
  rw [show Q.innerCollar ∘ Prod.map e id = g ∘ P.innerCollar from funext (fun x => (y x).symm)]
  exact ((SmoothStructure.LocalDiffeo.comp P.innerCollar_local U) x).contMDiffAt

theorem exists_boundaryDiffeo (h : ∀ a t, f (P.collar.map (a, t)) = Q.collar.map (e a, t))
    (A : Surjective e)
    {g : P.inner.domain.X → Q.inner.domain.X} (G : ∀ x, f (P.inner.f x) = Q.inner.f (g x))
    (U : P.inner.domain.atlas.LocalDiffeo Q.inner.domain.atlas g) : ∃ E : T.atlas.Diffeo S.atlas,
      (⇑E) = e ∧ P.PreservesCollar Q E f := by
  have injE : Injective e := fun x y k => P.collar.isClosedEmbedding_boundary.injective (f.injective (by unfold Collar.boundary; rw [h x 0, h y 0, k]))
  let E₀ := Equiv.ofBijective e ⟨injE, A⟩
  have J : Bijective g := by
    constructor
    · exact fun x y k => P.inner.open_emb.injective (f.injective (by rw [G, G, k]))
    intro y
    obtain ⟨x, V⟩ := f.surjective (Q.inner.f y)
    obtain ⟨w, H⟩ := (P.mem_inner_iff _).2 (show x ∉ range P.collar.boundary from by
      rintro ⟨v, rfl⟩; exact Q.inner_not_boundary y ⟨_, (h v 0).symm.trans V⟩)
    exact ⟨w, Q.inner.open_emb.injective ((G w).symm.trans ((congrArg f H).trans V))⟩
  let v := IsLocalDiffeomorph.diffeomorphOfBijective U J
  let E : T.atlas.Diffeo S.atlas :=
    { toEquiv := E₀,
      contMDiff_toFun := smooth_boundaryMap h G U,
      contMDiff_invFun := smooth_boundaryMap (f := f.symm) (P := Q) (Q := P) (g := v.symm) (e := E₀.symm) ?_ ?_ v.symm.isLocalDiffeomorph }
  refine ⟨E, rfl, h, v, fun x => (G x).symm⟩
  · intro a t
    apply f.injective
    rw [Homeomorph.apply_symm_apply, h]; exact congrArg Q.collar.map (Prod.ext (E₀.apply_symm_apply a).symm rfl)
  intro x; apply f.injective
  rw [Homeomorph.apply_symm_apply, G]; exact congrArg Q.inner.f (v.apply_symm_apply x).symm

end

end OAI.Geometry.Manifold.Gluing.CollaredManifold
