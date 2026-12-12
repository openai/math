import OAI.Geometry.Manifold.Gluing.CollarShift
import OAI.Geometry.Manifold.Gluing.HeightDerivatives
import OAI.Geometry.Manifold.Gluing.TransverseCut

/-!
A height-preserving diffeomorphism of interiors can be straightened to a product near the boundary.
Octant charts extend the height correction for triple corners.
-/

namespace OAI.Geometry.Manifold.Gluing.TransverseCut.Straightening

open Filter Set Function _root_.Topology _root_.Manifold TopologicalSpace
open scoped ContDiff
noncomputable section

variable {X Y Z U V : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 [TopologicalSpace U] [TopologicalSpace V] {m n r b d : ℕ}
section Slice
variable {Q : SmoothStructure X m} {S : SmoothStructure Y n} {T : SmoothStructure Z r}
  {P : SmoothStructure U b}

structure FiberDiffeo (Q : SmoothStructure X m) (S : SmoothStructure Y n)
    (T : SmoothStructure Z r) where
 eqv : (Q.prod T).Diffeo (S.prod T)
 preserves_snd : ∀ p, (eqv p).2 = p.2

namespace FiberDiffeo
variable (f : FiberDiffeo Q S T)

def symm : FiberDiffeo S Q T where
 eqv := f.eqv.symm
 preserves_snd p := by
   have h := f.preserves_snd (f.eqv.symm p)
   erw [Diffeomorph.apply_symm_apply] at h
   exact h.symm

lemma smooth_pullback (g : U→Z) (h : P.SmoothMap T g) : (Q.prod P).SmoothMap (S.prod P)
    (fun p : X×U => ((f.eqv (p.1, g p.2)).1, p.2)) := by
  refine ContMDiff.prodMk ?_ ?_
  · exact contMDiff_fst.comp (f.eqv.contMDiff.comp (contMDiff_fst.prodMk (h.comp contMDiff_snd)))
  exact contMDiff_snd

lemma left_inv (x p) : (f.symm.eqv ((f.eqv (x, p)).1, p)).1 = x := by
 change (f.eqv.symm ((f.eqv (x, p)).1, p)).1 = x
 rw [show ((f.eqv (x, p)).1, p) = f.eqv (x, p) from Prod.ext rfl (f.preserves_snd (x, p)).symm,
     Diffeomorph.symm_apply_apply]

def pullback {g : U→Z} (h : P.SmoothMap T g) : FiberDiffeo Q S P where
 eqv := {
   toFun p := ((f.eqv (p.1, g p.2)).1, p.2)
   invFun p := ((f.eqv.symm (p.1, g p.2)).1, p.2)
   left_inv _x := Prod.ext (f.left_inv ..) rfl
   right_inv _x := Prod.ext (f.symm.left_inv ..) rfl
   contMDiff_toFun := f.smooth_pullback g h
   contMDiff_invFun := f.symm.smooth_pullback g h }
 preserves_snd _ := rfl

def eval (p : Z) : Q.Diffeo S where
 toFun x := (f.eqv (x, p)).1
 invFun x := (f.eqv.symm (x, p)).1
 left_inv x := f.left_inv x p
 right_inv x := f.symm.left_inv x p
 contMDiff_toFun := contMDiff_fst.comp (f.eqv.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
 contMDiff_invFun := contMDiff_fst.comp (f.eqv.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))

end FiberDiffeo
end Slice
namespace CollarGerm
variable {K S : OpenManifold n} (t : OpenUnit)

abbrev Interval := Ioo (0 : ℝ) t.val

abbrev intervalAtlas := Gluing.intervalAtlas 0 t.val

def incl (x : Interval t) : OpenUnit := ⟨x, x.2.1, x.2.2.trans t.2.2⟩

lemma incl_local : (CollarGerm.intervalAtlas t).LocalDiffeo unitIntervalAtlas (incl t) :=
  fun _x => SmoothStructure.cancel_left (localDiffeo_val 0 1 _) Subtype.val_injective
    (localDiffeo_val 0 t.val _)

def shortCollar (P : CollaredManifold X K) (p : K.X×Interval t) := P.innerCollar (p.1, incl t p.2)

variable {P : CollaredManifold X K} {R : CollaredManifold Y S}

lemma innerCollar_injective : Injective P.innerCollar := by
 intro a b h
 have e := (P.map_innerCollar a).symm.trans ((congrArg P.inner.f h).trans (P.map_innerCollar b))
 exact P.collar.inner_emb.injective e

lemma local_shortCollar :
    (K.atlas.prod (CollarGerm.intervalAtlas t)).LocalDiffeo P.inner.domain.atlas
      (shortCollar t P) :=
  SmoothStructure.LocalDiffeo.comp
    (SmoothStructure.LocalDiffeo.prod K.atlas.id_local (incl_local t)) P.innerCollar_local

lemma isOpenEmbedding_shortCollar : IsOpenEmbedding (shortCollar t P) :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding (local_shortCollar t)
  (innerCollar_injective.comp ((injective_id (α := K.X)).prodMap (fun _x _y h => Subtype.ext
          (congrArg (Subtype.val (p := fun x => x ∈ OpenUnit)) h))))

variable (P)

structure Data (P : CollaredManifold X K) (R : CollaredManifold Y S) (u : OpenUnit) where
 f : P.inner.domain.atlas.Diffeo R.inner.domain.atlas
 collarDiffeo : FiberDiffeo K.atlas S.atlas (CollarGerm.intervalAtlas u)
 map_shortCollar : ∀ p, f (shortCollar u P p) = shortCollar u R (collarDiffeo.eqv p)

private def quarter : ℝ := t.val/4

private def rate (x : ℝ) := Real.smoothTransition ((x-quarter t)/(quarter t))

private def ψ (x : ℝ) := (1-rate t x)*x + rate t x * (2*quarter t)

private lemma quarter_pos : 0 < quarter t := div_pos t.2.1 (by norm_num)

private lemma rate_nonneg (x : Interval t) : 0 ≤ rate t x.val := Real.smoothTransition.nonneg _

private lemma rate_le_one (x : Interval t) : rate t x.val ≤ 1 := Real.smoothTransition.le_one _

private lemma mid_pos : 0 < 2*quarter t := by have := quarter_pos t; linarith

private lemma mid_lt : 2*quarter t < t.val := by
  have := quarter_pos t; unfold quarter at *; linarith

def mid : Interval t := ⟨_, mid_pos t, mid_lt t⟩

private lemma cutoff_mem (x : Interval t) : ψ t x.val ∈ Ioo (0 : ℝ) t.val := by
 unfold ψ
 obtain h := rate_nonneg t x
 obtain k := rate_le_one t x
 have left (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < (1-rate t x.val)*a + rate t x.val*b := by
   by_cases j : rate t x.val = 0
   · simpa [j] using ha
   exact add_pos_of_nonneg_of_pos (by positivity [sub_nonneg_of_le k]) (by positivity)
 refine ⟨left _ _ x.2.1 (mid_pos t), ?_⟩
 have p := left (t.val-x.val) (t.val-2*quarter t) (sub_pos.mpr x.2.2) (sub_pos.mpr (mid_lt t))
 linarith

private def cutoff : Interval t→Interval t := fun x => ⟨ψ t x.val, cutoff_mem t x⟩

lemma cutoff_low (x : Interval t) (h : x.val ≤ quarter t) : cutoff t x = x := by
 apply Subtype.ext; change ψ t x.val = x.val
 rw [ψ, rate, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only[h]) (quarter_pos t).le)]; ring

lemma cutoff_high (x : Interval t) (h : 2*quarter t ≤ x.val) : cutoff t x = mid t := by
 apply Subtype.ext; change ψ t x.val = 2*quarter t
 rw [ψ, rate, Real.smoothTransition.one_of_one_le]; ring
 exact (one_le_div (quarter_pos t)).mpr (by linarith only [h])

private lemma cutoff_smooth :
    (CollarGerm.intervalAtlas t).SmoothMap (CollarGerm.intervalAtlas t) (cutoff t) := by
 intro x
 apply SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val 0 t.val (cutoff t x))
   Subtype.val_injective
 have r : ContDiff ℝ ∞ (rate t) := Real.smoothTransition.contDiff.comp
   ((contDiff_id.sub contDiff_const).div_const _)
 have s : ContDiff ℝ ∞ (ψ t) := ((contDiff_const.sub r).mul contDiff_id).add (r.mul contDiff_const)
 exact (s.contMDiff (x : ℝ)).comp _ (IsLocalDiffeomorphAt.contMDiffAt (localDiffeo_val 0 t.val x))

variable {t P} (I : Data P R t)
namespace Data

def boundaryDiffeo : K.atlas.Diffeo S.atlas := I.collarDiffeo.eval (mid t)

private def correction : FiberDiffeo K.atlas K.atlas (CollarGerm.intervalAtlas t) where
 eqv := ((I.boundaryDiffeo).prodCongr (Diffeomorph.refl _ _ _)).trans
   ((I.collarDiffeo.pullback (cutoff_smooth t)).symm.eqv)
 preserves_snd := fun p => (I.collarDiffeo.pullback (cutoff_smooth t)).symm.preserves_snd (I.boundaryDiffeo p.1, p.2)

private lemma correction_apply (p) :
    I.correction.eqv p = ((I.collarDiffeo.eqv.symm (I.boundaryDiffeo p.1, cutoff t p.2)).1, p.2) :=
      rfl

private lemma correction_high (p₂ : Interval t) (h : 2*quarter t ≤ p₂.val) (p₁ : K.X) :
    I.correction.eqv (p₁, p₂) = (p₁, p₂) := by
 refine Prod.ext ?_ rfl
 rw [I.correction_apply]
 change (I.collarDiffeo.eqv.symm (I.boundaryDiffeo p₁, cutoff t p₂)).1 = p₁
 rw [cutoff_high t _ h]
 exact I.collarDiffeo.left_inv p₁ (mid t)

private lemma correction_low (p₂ : Interval t) (h : p₂.val ≤ quarter t) (p₁ : K.X) :
    I.collarDiffeo.eqv (I.correction.eqv (p₁, p₂)) = (I.boundaryDiffeo p₁, p₂) := by
 rw [I.correction_apply]
 change I.collarDiffeo.eqv ((I.collarDiffeo.eqv.symm (I.boundaryDiffeo p₁, cutoff t p₂)).1, p₂) = _
 rw [cutoff_low t _ h, show ((I.collarDiffeo.eqv.symm (I.boundaryDiffeo p₁, p₂)).1, p₂) =
     I.collarDiffeo.eqv.symm (I.boundaryDiffeo p₁, p₂) from
      Prod.ext rfl ((I.collarDiffeo.symm.preserves_snd (I.boundaryDiffeo p₁, p₂)).symm)]
 exact I.collarDiffeo.eqv.apply_symm_apply ..

def extendInner (g : FiberDiffeo K.atlas K.atlas (CollarGerm.intervalAtlas t))
    (x : P.inner.domain.X) :
    P.inner.domain.X := by
 classical
 exact if h : x ∈ range (shortCollar t P) then shortCollar t P (g.eqv h.choose) else x

private lemma extendInner_on (g : FiberDiffeo K.atlas K.atlas (CollarGerm.intervalAtlas t)) (p) :
   extendInner g (shortCollar t P p) = shortCollar t P (g.eqv p) := by
 classical
 unfold extendInner; rw [dite_eq_left (mem_range_self _)]; congr 2; exact (isOpenEmbedding_shortCollar t).injective (mem_range_self _).choose_spec

private lemma extendInner_off (g : FiberDiffeo K.atlas K.atlas (CollarGerm.intervalAtlas t))
    (x : P.inner.domain.X) (h : x ∉ range (shortCollar t P)) :
    extendInner g x=x := by classical exact dite_eq_right h

private lemma extendInner_inv (g : FiberDiffeo K.atlas K.atlas (CollarGerm.intervalAtlas t)) :
    LeftInverse (extendInner g.symm) (extendInner (P := P) g) := by
 intro x; by_cases s : x ∈ range (shortCollar t P)
 · obtain ⟨p, rfl⟩ := s
   rw [extendInner_on, extendInner_on, show g.symm.eqv (g.eqv p) = p from g.eqv.symm_apply_apply p]
 rw [extendInner_off g x s, extendInner_off _ x s]

private def midHeight (t : OpenUnit) : Half := toHalf (incl t (mid t))

private def closedCollar [CompactSpace K.X] [T2Space X] : Set P.inner.domain.X :=
  P.inner.f ⁻¹' P.collar.truncation (midHeight t)

variable [CompactSpace K.X] [T2Space X]

private lemma isClosed_closedCollar : IsClosed (closedCollar (t := t) (P := P)) :=
  (P.collar.isCompact_truncation _).isClosed.preimage P.inner.open_emb.continuous

private lemma closedCollar_subset : closedCollar (t := t) (P := P) ⊆ range (shortCollar t P) := by
 intro x hx
 obtain ⟨⟨p, s⟩, ⟨-, k⟩, h⟩ := hx
 by_cases e : s = 0
 · subst s
   exact (P.inner_not_boundary x ⟨p, h⟩).elim
 obtain ⟨v, rfl⟩ := Band.exists_toHalf e
 have r : v.val ≤ 2*quarter t := k
 let w : Interval t := ⟨v, v.2.1, r.trans_lt (mid_lt t)⟩
 have hz : incl t w = v := rfl
 refine ⟨(p, w), P.inner.open_emb.injective ?_⟩
 rw [← h]
 change P.inner.f (P.innerCollar (p, incl t w)) = P.collar.inside (p, v)
 rw [hz]; exact P.map_innerCollar ..

private lemma extendCorrection_off (x : P.inner.domain.X) (h : x ∉ closedCollar (t := t) (P := P)) :
    extendInner I.correction x = x := by
 by_cases k : x ∈ range (shortCollar t P)
 · obtain ⟨⟨s, v⟩, rfl⟩ := k
   rw [extendInner_on, I.correction_high v (le_of_not_ge fun C => h ?_) s]
   change P.inner.f (P.innerCollar (s, incl t v)) ∈ P.collar.truncation _
   rw [P.map_innerCollar]
   exact ⟨(s, toHalf (incl t v)), ⟨mem_univ _, C⟩, rfl⟩
 exact extendInner_off I.correction x k

private lemma extendCorrection_local :
    P.inner.domain.atlas.LocalDiffeo P.inner.domain.atlas (extendInner I.correction) := by
 intro x; by_cases s : x ∈ range (shortCollar t P)
 · obtain ⟨p, rfl⟩ := s
   refine SmoothStructure.LocalDiffeoAt.cancel_right (local_shortCollar t p) ?_
   rw [show extendInner I.correction ∘ shortCollar t P = shortCollar t P ∘
       I.correction.eqv from funext (extendInner_on _)]
   exact SmoothStructure.LocalDiffeo.comp I.correction.eqv.isLocalDiffeomorph
     (local_shortCollar t) p
 apply SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (P.inner.domain.atlas.id_local x)
 filter_upwards [(isClosed_closedCollar (P := P) (t := t)).isOpen_compl.mem_nhds
     (show x ∉ closedCollar (P := P) (t := t) from fun k => s (closedCollar_subset k))] with y hy
 exact (I.extendCorrection_off y hy).symm

noncomputable def innerCorrection : P.inner.domain.atlas.Diffeo P.inner.domain.atlas :=
 IsLocalDiffeomorph.diffeomorphOfBijective I.extendCorrection_local ⟨(extendInner_inv _).injective,
    (extendInner_inv I.correction.symm).surjective⟩

/-- Interior comparison with *germ* collar exactly fixed angles. -/
def correctedDiffeo : P.inner.domain.atlas.Diffeo R.inner.domain.atlas :=
  I.innerCorrection.trans I.f

lemma correctedDiffeo_collar (s : K.X) (u : Interval t) (h : u.val ≤ quarter t) :
 I.correctedDiffeo (shortCollar t P (s, u)) = shortCollar t R (I.boundaryDiffeo s, u) := by
 change I.f (extendInner I.correction (shortCollar t P (s, u))) = _
 rw [extendInner_on, I.map_shortCollar, I.correction_low u h]

/-- Re-close because angles now agree exactly on a collar. -/
private def extend (x : X) : Y := by
 classical
 exact if h : x ∈ range P.inner.f then R.inner.f (I.correctedDiffeo h.choose) else
     R.collar.boundary (I.boundaryDiffeo ((P.inner_or_boundary x).resolve_left h).choose)

private lemma extend_inner (x : P.inner.domain.X) :
    I.extend (P.inner.f x) = R.inner.f (I.correctedDiffeo x) := by
 classical
 unfold extend
 rw [dite_eq_left (mem_range_self _)]; congr 2; exact P.inner.open_emb.injective (mem_range_self _).choose_spec

private lemma extend_boundary (x : K.X) :
    I.extend (P.collar.boundary x) = R.collar.boundary (I.boundaryDiffeo x) := by
 classical
 unfold extend
 have h : P.collar.boundary x ∉ range P.inner.f := by rintro ⟨y,e⟩; exact P.inner_not_boundary y ⟨_, e.symm⟩
 erw [dite_eq_right h]
 congr 2; exact P.collar.isClosedEmbedding_boundary.injective (((P.inner_or_boundary (P.collar.boundary x)).resolve_left h).choose_spec)

private lemma extend_collar (s : K.X) (w : Half) (h : w.val ≤ quarter t) :
 I.extend (P.collar.map (s, w)) = R.collar.map (I.boundaryDiffeo s, w) := by
 by_cases Q : w = 0
 · subst w; exact I.extend_boundary s
 obtain ⟨v, rfl⟩ := Band.exists_toHalf Q
 have U : 0 < quarter t := quarter_pos _
 have lt : v.val < t.val := (show v.val ≤ quarter t from h).trans_lt (by unfold quarter at *; linarith)
 let w : Interval t := ⟨v, v.2.1, lt⟩
 have L : P.inner.f (shortCollar t P (s, w)) = P.collar.map (s, toHalf v) := P.map_innerCollar ..
 rw [← L, I.extend_inner, I.correctedDiffeo_collar s w h]
 exact R.map_innerCollar ..

private lemma extend_germ :
    ∀ᶠ p : Half in 𝓝 0, ∀ x, I.extend (P.collar.map (x, p)) = R.collar.map (I.boundaryDiffeo x,
        p) := by
 filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
     (show (↑(0 : Half) : ℝ) < quarter t from quarter_pos _)] with s hs x
 exact I.extend_collar x s (le_of_lt hs)

private lemma extend_bijective : Bijective I.extend := by
 constructor
 · intro x y h
   rcases P.inner_or_boundary x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases P.inner_or_boundary y with ⟨y,rfl⟩|⟨y,rfl⟩
   · rw [I.extend_inner, I.extend_inner] at h
     exact congrArg P.inner.f (I.correctedDiffeo.injective (R.inner.open_emb.injective h))
   · rw [I.extend_inner, I.extend_boundary] at h
     exact (R.inner_not_boundary (I.correctedDiffeo _) ⟨_, h.symm⟩).elim
   · rw [I.extend_boundary, I.extend_inner] at h
     exact (R.inner_not_boundary (I.correctedDiffeo _) ⟨_, h⟩).elim
   rw [I.extend_boundary, I.extend_boundary] at h
   exact congrArg P.collar.boundary (I.boundaryDiffeo.injective
       (R.collar.isClosedEmbedding_boundary.injective h))
 intro y
 rcases R.inner_or_boundary y with ⟨y,rfl⟩|⟨y,rfl⟩
 · exact ⟨_, (I.extend_inner _).trans (congrArg R.inner.f (I.correctedDiffeo.apply_symm_apply y)) ⟩
 exact ⟨_, (I.extend_boundary _).trans (congrArg R.collar.boundary
       (I.boundaryDiffeo.apply_symm_apply y))⟩

private lemma isOpenEmbedding_extend : IsOpenEmbedding I.extend := by
 apply isOpenEmbedding_of_map_nhds I.extend_bijective.1
 intro x
 rcases P.inner_or_boundary x with ⟨x,rfl⟩|⟨x,rfl⟩
 · apply map_nhds_of_comp P.inner.open_emb
   rw [show I.extend ∘ P.inner.f = R.inner.f ∘ I.correctedDiffeo from funext I.extend_inner,
       I.extend_inner]
   exact (R.inner.open_emb.comp I.correctedDiffeo.toHomeomorph.isOpenEmbedding).map_nhds_eq _
 rw [show P.collar.boundary x = P.collar.map (x, 0) from rfl]
 apply map_nhds_of_comp P.collar.emb
 let k := R.collar.map ∘ Prod.map I.boundaryDiffeo _root_.id
 have ℓ : I.extend ∘ P.collar.map =ᶠ[𝓝 (x, (0 : Half))] k := by
   filter_upwards [continuousAt_snd.eventually I.extend_germ] with y h using h y.1
 rw [map_congr ℓ]; change _ = 𝓝 (I.extend (P.collar.boundary x))
 rw [I.extend_boundary]
 exact (R.collar.emb.comp (I.boundaryDiffeo.toHomeomorph.isOpenEmbedding.prodMap
       IsOpenEmbedding.id)).map_nhds_eq _

def homeomorph : X≃ₜY :=
  I.isOpenEmbedding_extend.isEmbedding.toHomeomorphOfSurjective I.extend_bijective.2

theorem preservesGerm : P.PreservesCollarGerm R I.boundaryDiffeo I.homeomorph :=
  ⟨I.extend_germ, I.correctedDiffeo, fun x => (I.extend_inner x).symm⟩

end Data
end CollarGerm

end

end OAI.Geometry.Manifold.Gluing.TransverseCut.Straightening

namespace OAI.Geometry.Manifold.Gluing.TransverseCut.HeightPreserving

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Metric Straightening
  Straightening.CollarGerm
open scoped Filter ContDiff
noncomputable section

variable {n d : ℕ} {X Y Z T U : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace T] [TopologicalSpace U]
  {A : OpenManifold n} {K : OpenManifold d} {P : CollaredManifold X A} {B : CollaredManifold Y A}

  {t : OpenUnit}

structure InnerEquiv (P : CollaredManifold X A) {K : OpenManifold n}
   (Q : CollaredManifold Y K) (t : OpenUnit) where
 diffeo : P.inner.domain.atlas.Diffeo Q.inner.domain.atlas
 map_level x : ∃ u, diffeo (shortCollar t P x) = shortCollar t Q (u, x.2)
 symm_map_level x : ∃ u, diffeo.symm (shortCollar t Q x) = shortCollar t P (u, x.2)

namespace InnerEquiv
variable {K : OpenManifold n} {Q : CollaredManifold Y K}
variable (L : InnerEquiv P Q t)

def symm : InnerEquiv Q P t := ⟨L.diffeo.symm, L.symm_map_level, L.map_level⟩

def collarMap (x : A.X × Interval t) := ((L.map_level x).choose, x.2)

lemma map_collarMap (x) : L.diffeo (shortCollar t P x) = shortCollar t Q (L.collarMap x) :=
  (L.map_level x).choose_spec

lemma collarMap_local :
    (A.atlas.prod (CollarGerm.intervalAtlas t)).LocalDiffeo
      (K.atlas.prod (CollarGerm.intervalAtlas t)) L.collarMap := by
 intro x
 apply SmoothStructure.cancel_left (local_shortCollar (P := Q) t (L.collarMap x))
   ((isOpenEmbedding_shortCollar (P := Q) t).injective)
 rw [show shortCollar t Q ∘ L.collarMap = L.diffeo ∘
     shortCollar t P from (funext L.map_collarMap).symm]
 exact SmoothStructure.LocalDiffeo.comp (local_shortCollar (P := P) t) L.diffeo.isLocalDiffeomorph x

lemma collarMap_inv (x) : L.collarMap (L.symm.collarMap x) = x := by
 apply (isOpenEmbedding_shortCollar (P := Q) t).injective
 rw [← L.map_collarMap, ← L.symm.map_collarMap]; exact Diffeomorph.apply_symm_apply ..

def collarDiffeo :
    (A.atlas.prod (CollarGerm.intervalAtlas t)).Diffeo (K.atlas.prod
        (CollarGerm.intervalAtlas t)) where
 toFun := L.collarMap
 invFun := L.symm.collarMap
 left_inv x := L.symm.collarMap_inv x
 right_inv x := L.collarMap_inv x
 contMDiff_toFun := L.collarMap_local.contMDiff
 contMDiff_invFun := L.symm.collarMap_local.contMDiff

def straightening : Data P Q t where
 f := L.diffeo
 collarDiffeo := ⟨L.collarDiffeo, fun _ => rfl⟩
 map_shortCollar := L.map_collarMap

lemma map_midpoint (x : A.X) :
    L.diffeo (shortCollar t P (x, mid t)) = shortCollar t Q (L.straightening.boundaryDiffeo x,
        mid t) :=
  L.map_collarMap _

variable [CompactSpace A.X] [T2Space X]

lemma preservesGerm :
    P.PreservesCollarGerm Q L.straightening.boundaryDiffeo L.straightening.homeomorph :=
  L.straightening.preservesGerm

omit [CompactSpace A.X] [T2Space X]
lemma characterize (x : A.X) (y : K.X) :
    L.diffeo (shortCollar t P (x, mid t)) = shortCollar t Q (y, mid t) ↔
      L.straightening.boundaryDiffeo x = y := by
 rw [L.map_midpoint]; exact (isOpenEmbedding_shortCollar t).injective.eq_iff.trans (show ((L.straightening.boundaryDiffeo x, mid t)) = (y, mid t) ↔ _ from
   ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩)

end InnerEquiv

variable {K : OpenManifold n} {Q : CollaredManifold Y K}

structure ManifoldEquiv (P : CollaredManifold X A) (Q : CollaredManifold Y K) (t : OpenUnit) where
 f : X≃ₜY
 innerMap : P.inner.domain.X → Q.inner.domain.X
 map_innerMap (x) : Q.inner.f (innerMap x) = f (P.inner.f x)
 innerMap_local : P.inner.domain.atlas.LocalDiffeo Q.inner.domain.atlas innerMap
 inner_onto y : ∃ x, f (P.inner.f x) = Q.inner.f y
 map_level : ∀ x : A.X × Interval t, ∃ y, f (P.collar.map (x.1, toHalf (incl t x.2))) = Q.collar.map (y, toHalf (incl t x.2))
 symm_map_level : ∀ x : K.X × Interval t, ∃ y, f.symm (Q.collar.map (x.1, toHalf (incl t x.2))) = P.collar.map (y, toHalf (incl t x.2))

namespace ManifoldEquiv
variable (F : ManifoldEquiv P Q t)

def innerDiffeo : P.inner.domain.atlas.Diffeo Q.inner.domain.atlas :=
 IsLocalDiffeomorph.diffeomorphOfBijective F.innerMap_local ⟨
   fun x y k => P.inner.open_emb.injective (F.f.injective
       (by rw [← F.map_innerMap, ← F.map_innerMap, k])),
   fun x => by
    obtain ⟨x', h⟩ := F.inner_onto x; exact ⟨x', Q.inner.open_emb.injective ((F.map_innerMap _).trans h)⟩⟩

lemma map_innerDiffeo (x) : Q.inner.f (F.innerDiffeo x) = F.f (P.inner.f x) := F.map_innerMap x

def toInnerEquiv : InnerEquiv P Q t where
 diffeo := F.innerDiffeo
 map_level x := by
   obtain ⟨v, h⟩ := F.map_level x
   refine ⟨v, Q.inner.open_emb.injective ?_⟩
   exact ((F.map_innerDiffeo _).trans (congrArg F.f (P.map_innerCollar _))).trans
     (h.trans (Q.map_innerCollar (v, incl t x.2)).symm)
 symm_map_level x := by
   obtain ⟨v, h⟩ := F.symm_map_level x
   refine ⟨v, F.innerDiffeo.injective (Q.inner.open_emb.injective ?_)⟩
   change Q.inner.f (F.innerDiffeo (F.innerDiffeo.symm _)) = Q.inner.f (F.innerDiffeo _)
   rw [Diffeomorph.apply_symm_apply, F.map_innerDiffeo]
   change Q.inner.f (Q.innerCollar _) = F.f (P.inner.f (P.innerCollar _))
   rw [P.map_innerCollar, Q.map_innerCollar, ]
   exact ((F.f.apply_symm_apply _).symm.trans (congrArg F.f h))

variable [CompactSpace A.X] [T2Space X]

lemma preservesGerm :
    P.PreservesCollarGerm Q F.toInnerEquiv.straightening.boundaryDiffeo
      F.toInnerEquiv.straightening.homeomorph :=
  F.toInnerEquiv.preservesGerm

end ManifoldEquiv
end

end OAI.Geometry.Manifold.Gluing.TransverseCut.HeightPreserving

namespace OAI.Geometry.Manifold.Gluing.OctantChart

open Function Set _root_.Topology TopologicalSpace _root_.Manifold Filter
open scoped Filter ContDiff

open Rounding
noncomputable section
abbrev Octant := ↥Half × ↥Half × ↥Half

abbrev Interior := ↥OpenUnit × ↥OpenUnit × ↥OpenUnit

abbrev innerAtlas := unitIntervalAtlas.prod (unitIntervalAtlas.prod unitIntervalAtlas)

abbrev includeInterior (w : Interior) := (toHalf w.1, toHalf w.2.1, toHalf w.2.2)

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
 {m n : ℕ} {K D : OpenManifold n} {P : CollaredManifold X K}

structure InnerChart (P : CollaredManifold X K) (R : SmoothStructure T m)
    (base : T × Octant → X) where
 chart : T × Interior → P.inner.domain.X
 localDiffeo : (R.prod innerAtlas).LocalDiffeo P.inner.domain.atlas chart
 map_chart u : P.inner.f (chart u) = base (u.1, includeInterior u.2)
 mem_inner_iff u : base u ∈ range P.inner.f ↔ u.2 ∈ range includeInterior

def maxHeight (x : Octant) := max x.1 (max x.2.1 x.2.2)

structure HeightCorrection (high low : Octant → Half) where
 homeomorph : Octant ≃ₜ Octant
 supportBound : {c : Half // ∀ x : Octant, c ≤ maxHeight x → homeomorph x = x}
 preserves_levels : ∀ᶠ t : Half in 𝓝 0, ∀ x : Octant, low (homeomorph x) = t ↔ high x = t
 innerDiffeo : innerAtlas.Diffeo innerAtlas
 map_innerDiffeo (x : Interior) : includeInterior (innerDiffeo x) = homeomorph (includeInterior x)

-- Stretch smoothing invariants^^ no metric for T compact yet.
namespace HeightCorrection
variable {high low : Octant→Half} (Γ : HeightCorrection high low)
variable {R : SmoothStructure T m} {base : T × Octant → X} (E : IsOpenEmbedding base)

def extend (base : T × Octant → X) (L : Octant → Octant) (x : X) := by
 classical
 exact if H : x ∈ range base then base (H.choose.1, L H.choose.2) else x

variable (base)

def forward := extend base Γ.homeomorph

def inverse := extend base Γ.homeomorph.symm

variable {base}
include E
lemma extend_apply (L : Octant→Octant) (x : T× Octant) :
    extend base L (base x) = base (x.1, L x.2) := by
 unfold extend; rw [dite_eq_left (mem_range_self _), E.injective (mem_range_self _).choose_spec]

lemma forward_apply (x y) : Γ.forward base (base (x, y)) = base (x, Γ.homeomorph y) :=
  extend_apply E ..

omit E in
omit [TopologicalSpace X] [TopologicalSpace T] in
lemma extend_off (L : Octant→Octant) {x : X} (h : x ∉ range base) : extend base L x = x := by
  rw [extend, dite_eq_right h]

lemma left_inv (x) : Γ.inverse base (Γ.forward base x) = x := by
 by_cases H : x ∈ range base
 · obtain ⟨⟨u, v⟩, rfl⟩ := H; rw [inverse, forward, extend_apply E, extend_apply E, Prod.fst, Prod.snd, Prod.fst, Prod.snd]; exact congrArg (fun y => base (u, y)) (Homeomorph.symm_apply_apply ..)
 unfold inverse forward; rw [extend_off _ H, extend_off _ H]

lemma right_inv (x) : Γ.forward base (Γ.inverse base x) = x := by
 by_cases H : x ∈ range base
 · obtain ⟨⟨u, v⟩, rfl⟩ := H; rw [inverse, forward, extend_apply E, extend_apply E, Prod.fst, Prod.snd, Prod.fst, Prod.snd]; exact congrArg (fun y => base (u, y)) (Homeomorph.apply_symm_apply ..)
 unfold forward inverse; rw [extend_off _ H, extend_off _ H]

variable [CompactSpace T] [T2Space X]

def truncation (base : T × Octant→X) (c:Half) := base '' ((univ: Set T) ×ˢ {y| maxHeight y ≤ c})

omit E in
lemma isCompact_Iic (c : Half) : IsCompact (Iic c) := by
 apply (show IsEmbedding (Subtype.val : Half→ℝ) from IsEmbedding.subtypeVal).isCompact_iff.mpr
 rw [show Subtype.val '' Iic c = Icc 0 c.val by
    ext x; constructor
    · rintro ⟨y, q, rfl⟩; exact ⟨y.2.1, q⟩
    intro H; exact ⟨⟨x, H.1, H.2.trans_lt c.prop.2⟩, H.2, rfl⟩]; exact isCompact_Icc

lemma isClosed_truncation (c) : IsClosed (truncation base c) := by
 have u : {x | maxHeight x ≤ c} = Set.Iic c ×ˢ Set.Iic c ×ˢ Set.Iic c := by
   ext x
   change max x.1 (max x.2.1 x.2.2) ≤ c ↔ x.1 ≤ c ∧ x.2.1 ≤ c ∧ x.2.2 ≤ c
   rw [max_le_iff, max_le_iff]
 rw [truncation, u]
 exact ((isCompact_univ.prod ((isCompact_Iic c).prod ((isCompact_Iic c).prod
         (isCompact_Iic c)))).image E.continuous).isClosed

variable {c : Half}

omit [CompactSpace T] [T2Space X] in
lemma extend_off_truncation (L : Octant→Octant) (l : ∀ y, c ≤ maxHeight y → L y = y)
 {x} (k : x ∉ truncation base c) : extend base L x = x := by
  by_cases h : x ∈ range base
  · obtain ⟨⟨x, y⟩, rfl⟩ := h; rw [extend_apply E, Prod.fst, Prod.snd, l y ?_]
    exact lt_of_not_ge (fun h => k ⟨_, ⟨mem_univ _, h⟩, rfl⟩) |>.le
  exact extend_off _ h

lemma extend_germ (L : Octant→Octant) (l : ∀ y, c ≤ maxHeight y → L y = y) {x}
    (k : x ∉ truncation base c) :
    extend base L =ᶠ[𝓝 x] id := by
 filter_upwards [(isClosed_truncation E c).isOpen_compl.mem_nhds k] with y p; exact extend_off_truncation E L l p

lemma continuous_extend (L : Octant→Octant) (g : Continuous L) (l : ∀ y, c ≤ maxHeight y → L y =
      y) :
    Continuous (extend base L) := by
 apply continuous_iff_continuousAt.mpr; intro x; by_cases k : x ∈ range base
 · obtain ⟨x, rfl⟩ := k; apply (IsOpenEmbedding.continuousAt_iff E).1
   rw [show extend base L ∘ base = base ∘ Prod.map id L from funext (extend_apply E L)]
   exact (E.continuous.comp (continuous_id.prodMap g)).continuousAt
 exact ContinuousAt.congr_of_eventuallyEq continuousAt_id (extend_germ E L l
     (fun ⟨x, _, e⟩ => k ⟨_, e⟩))

def extendedHomeomorph : X≃ₜX where
 toFun := Γ.forward base
 invFun := Γ.inverse base
 continuous_toFun := continuous_extend E _ Γ.homeomorph.continuous Γ.supportBound.2
 continuous_invFun := continuous_extend E _ Γ.homeomorph.symm.continuous (c := Γ.supportBound.1) fun y h =>
    Γ.homeomorph.injective ((Homeomorph.apply_symm_apply ..).trans (Γ.supportBound.2 y h).symm)
 left_inv := Γ.left_inv E
 right_inv := Γ.right_inv E

end HeightCorrection
end

end OAI.Geometry.Manifold.Gluing.OctantChart

/-! ## Triple collars -/

namespace OAI.Geometry.Manifold.Gluing.TripleRounding

open Function Set Filter _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]
 {M N R : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace R]
 {n : ℕ} {K : OpenManifold n} {A : CollaredManifold X K} {B : CollaredManifold Y K}
   {C : CollaredManifold Z K}
variable (FA : Corner M A B) (FB : Corner N C A) (FC : Corner R B C)

/-- Three collars of faces *with their actual heights*. -/
structure TripleCorner (W : Type) [TopologicalSpace W] where
  first : Collar M W
  second : Collar N W
  third : Collar R W
  overlap_first_second (x y t u) : first.map (x,t)=second.map (y,u) ↔ ∃ z, FA.red.map (z,u)=x ∧ FB.blue.map (z,t)=y
  overlap_second_third (x y t u) : second.map (x, t) = third.map (y, u) ↔ ∃ z, FB.red.map (z, u) = x ∧ FC.blue.map (z, t) = y
  overlap_third_first (x y t u) : third.map (x,t)=first.map (y,u) ↔ ∃ z, FC.red.map (z,u)=x ∧ FA.blue.map (z,t)=y
  core : Patch W (n+3)
  range_eq : range core.f=(range first.boundary∪range second.boundary∪range third.boundary)ᶜ

end

end OAI.Geometry.Manifold.Gluing.TripleRounding

namespace OAI.Geometry.Manifold.Gluing.TripleRounding.TripleCorner

open Set Function Filter Metric _root_.Manifold OctantChart TopologicalSpace _root_.Topology
open scoped Filter ContDiff
noncomputable section
variable {n : ℕ}
 {X Y Z W M N R : Type} [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace M]
 [TopologicalSpace N] [TopologicalSpace R]
 {K : OpenManifold n} {A : CollaredManifold X K} {B : CollaredManifold Y K}
   {C : CollaredManifold Z K}
 {FA : Corner M A B} {FB : Corner N C A} {FC : Corner R B C}
 (D : TripleCorner FA FB FC W)
variable (S : Rounding.CornerMap)

variable {Q V : OpenManifold (n+2)} {P : CollaredManifold W Q} {R' : CollaredManifold W V}
variable {S}

variable (S)

def leftHeight (z : Octant) := (S.map ((S.map (z.1, z.2.1)).2, z.2.2)).2

def rightHeight (z : Octant) := (S.map (z.1, (S.map (z.2.1, z.2.2)).2)).2

end

end OAI.Geometry.Manifold.Gluing.TripleRounding.TripleCorner

namespace OAI.Geometry.Manifold.Gluing.OctantChart.Rescale

open Function Set Filter Metric _root_.Manifold _root_.Topology TopologicalSpace
open scoped Filter ContDiff _root_.Topology NNReal
open TripleRounding.TripleCorner Rounding
noncomputable section
abbrev halfEquiv := Rounding.halfEquiv

abbrev height (x y : Half) := (Rounding.standard.map (x, y)).2

lemma map_height (x y : Half) :
    Rescale.halfEquiv (height x y) = (Rounding.roundQuadrant (Rescale.halfEquiv x,
          Rescale.halfEquiv y)).2 := by
  exact congrArg Prod.snd (rectEquiv.apply_symm_apply (Rounding.roundQuadrant (Rescale.halfEquiv x,
          Rescale.halfEquiv y)))

def octantEquiv : Octant≃ₜOctantHeights.Octant :=
  Rounding.halfEquiv.prodCongr (Rounding.halfEquiv.prodCongr Rounding.halfEquiv)

lemma map_leftHeight (x) :
    Rescale.halfEquiv (leftHeight Rounding.standard x) =
      (OctantHeights.roundLeft (octantEquiv x)).2.2 := by
 change Rescale.halfEquiv (height (height _ _) _) = _
 rw [map_height, map_height, OctantHeights.roundLeft_apply]; rfl

lemma map_rightHeight (x) :
    Rescale.halfEquiv (rightHeight Rounding.standard x) =
      (OctantHeights.roundRight (octantEquiv x)).2.2 := by
 change Rescale.halfEquiv (height x.1 (height _ _)) = _
 rw [map_height, map_height, OctantHeights.roundRight_apply]; rfl

open OctantHeights (rayAtlas positiveRay)

def ofPositive (t : OctantHeights.positiveRay) : ℝ≥0 := ⟨t.val, t.2.le⟩

lemma ofPositive_pos (x : positiveRay) : 0 < ofPositive x := x.prop

def toRay (t : OpenUnit) : OctantHeights.positiveRay :=
  ⟨(Rescale.halfEquiv (toHalf t) : ℝ), show (0 : ℝ) < (Rescale.halfEquiv (toHalf t) :
        ℝ) from (halfEquiv_pos_iff _).2 (toHalf_ne_zero _)⟩

lemma smooth_toRay : unitIntervalAtlas.SmoothMap rayAtlas toRay := by
 intro x
 exact SmoothStructure.contMDiffAt_cancel_left (SmoothStructure.localDiffeoAt_inclusion
     (A := realLine) positiveRay (toRay x)) Subtype.val_injective
   ((widen_smooth x.val (show x.val ∈ Gluing.Band from (Band.pos (toHalf x)).prop)).contMDiffAt.comp x
    ((localDiffeo_val _ _ x).contMDiffAt))

private lemma exists_preimage (x : positiveRay) : ∃ y, toHalf y = Rescale.halfEquiv.symm (ofPositive x) := Band.exists_toHalf <|
 by intro k
    apply (ofPositive_pos x).ne'
    rw [← Rescale.halfEquiv.apply_symm_apply (ofPositive x), k, halfEquiv_zero]

def fromRay (x : positiveRay) := Classical.choose (exists_preimage x)

lemma fromRay_eq (x) : toHalf (fromRay x) = Rescale.halfEquiv.symm (ofPositive x) :=
  Classical.choose_spec (exists_preimage x)

lemma map_fromRay (x : positiveRay) : Rescale.halfEquiv (toHalf (fromRay x)) = ofPositive x := by
  rw [fromRay_eq, Homeomorph.apply_symm_apply]

lemma smooth_fromRay : rayAtlas.SmoothMap unitIntervalAtlas fromRay := by
 intro x
 apply SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val 0 1 _) Subtype.val_injective
 rw [show Subtype.val ∘ fromRay = compress ∘ (Subtype.val : positiveRay→ℝ) by
      funext x; exact congrArg Subtype.val (fromRay_eq x)]
 exact (compress_smooth.contMDiff x.val).comp x (SmoothStructure.localDiffeoAt_inclusion
     (A := realLine) positiveRay x).contMDiffAt

def rayDiffeo : unitIntervalAtlas.Diffeo rayAtlas where
 toFun := toRay
 invFun := fromRay
 left_inv x := isOpenEmbedding_toHalf.injective (Rescale.halfEquiv.injective ((map_fromRay (toRay x)).trans rfl))
 right_inv x := Subtype.ext (congrArg NNReal.toReal (map_fromRay x))
 contMDiff_toFun := smooth_toRay
 contMDiff_invFun := smooth_fromRay

def innerDiffeo : innerAtlas.Diffeo (rayAtlas.prod (rayAtlas.prod rayAtlas)) := by
 let f := SmoothStructure.prodCongr rayDiffeo (SmoothStructure.prodCongr rayDiffeo rayDiffeo)
 exact f

lemma maxHeight_eq (x) :
    max (octantEquiv x).1 (max (octantEquiv x).2.1 (octantEquiv x).2.2) = Rescale.halfEquiv
      (maxHeight x) := by
 change _ = Rescale.halfEquiv (max ..)
 rw [monotone_halfEquiv.map_max, monotone_halfEquiv.map_max]; rfl

variable (D : OctantHeights.HeightMatch)

def rescaled := octantEquiv.trans (D.homeomorph.trans octantEquiv.symm)

lemma map_rescaled (x) : octantEquiv (rescaled D x) = D.homeomorph (octantEquiv x) :=
  octantEquiv.apply_symm_apply _

lemma bounded_support :
    ∃ c : Half, ∀ x : OctantChart.Octant, c ≤ maxHeight x → rescaled D x = x := by
 obtain ⟨a, h⟩ := D.bounded_support
 obtain ⟨b, k⟩ := exists_gt a
 refine ⟨Rescale.halfEquiv.symm b, fun x e => octantEquiv.injective ?_⟩
 rw [map_rescaled]; apply h
 rw [maxHeight_eq]; have T := monotone_halfEquiv e; erw [Rescale.halfEquiv.apply_symm_apply] at T; exact k.trans_le T

lemma preserves_levels :
    ∀ᶠ t : Half in 𝓝 0, ∀ x, TripleRounding.TripleCorner.rightHeight Rounding.standard
      (rescaled D x) = t ↔ TripleRounding.TripleCorner.leftHeight Rounding.standard x = t := by
 have U : ∀ᶠ t : Half in 𝓝 0, Rescale.halfEquiv t < D.ε :=
   Rounding.halfEquiv.continuous.continuousAt (x := (0 : Half))
     (isOpen_Iio.mem_nhds (show Rounding.halfEquiv 0 < D.ε from halfEquiv_zero.symm ▸ D.positive))
 filter_upwards [U] with t ht x
 rw [← show Rescale.halfEquiv (TripleRounding.TripleCorner.rightHeight Rounding.standard
       (rescaled D x)) = Rescale.halfEquiv t ↔ _ from Rescale.halfEquiv.injective.eq_iff,
   ← show Rescale.halfEquiv (TripleRounding.TripleCorner.leftHeight Rounding.standard x) = Rescale.halfEquiv t ↔ _ from Rescale.halfEquiv.injective.eq_iff, map_leftHeight, map_rightHeight, map_rescaled]
 by_cases k : ((OctantHeights.roundLeft (octantEquiv x)).2.2) ≤ D.ε
 · rw [D.matches_near _ k]
 refine iff_of_false ?_ ?_
 · exact (ne_of_gt (ht.trans_le (D.beyond (octantEquiv x) (le_of_not_ge k))))
 exact ne_of_gt (ht.trans_le (le_of_not_ge k))

lemma map_inner (x : Interior) :
    octantEquiv (OctantChart.includeInterior x) = OctantHeights.includeInterior
      (Rescale.innerDiffeo x) := rfl

lemma map_innerDiffeo (x : Interior) :
    OctantChart.includeInterior (((Rescale.innerDiffeo.trans D.lift).trans Rescale.innerDiffeo.symm)
        x) = rescaled D (OctantChart.includeInterior x) := by
 apply octantEquiv.injective
 rw [map_rescaled, map_inner x, D.map_lift, map_inner]
 congr 1
 exact (Diffeomorph.apply_symm_apply Rescale.innerDiffeo (D.lift (Rescale.innerDiffeo x)))

def correction :
    OctantChart.HeightCorrection (TripleRounding.TripleCorner.leftHeight Rounding.standard)
      (TripleRounding.TripleCorner.rightHeight Rounding.standard) :=
 ⟨rescaled D, ⟨_, (bounded_support D).choose_spec⟩, preserves_levels D,
     (Rescale.innerDiffeo.trans D.lift).trans Rescale.innerDiffeo.symm, map_innerDiffeo D⟩

end

end OAI.Geometry.Manifold.Gluing.OctantChart.Rescale
