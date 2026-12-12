import OAI.Geometry.Manifold.Collars.CornerMaps
import OAI.Geometry.Manifold.TorusGluing

/-!
Gluing along part of a collared boundary is described by embeddings of both pieces and a bicollar of
their common face.
-/

/-! Used with cone axes. -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting
open Set Function Filter _root_.Topology

variable {n : ℕ}
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {a b c : OpenManifold n}

/-- Whole-body closed embedding and local diffeo on interior. -/
structure BodyEmbedding (A : CollaredManifold X a) (B : CollaredManifold Y b) where
  point : X → Y
  emb : IsClosedEmbedding point
  inside : A.inner.domain.X → B.inner.domain.X
  reg : A.inner.domain.atlas.LocalDiffeo B.inner.domain.atlas inside
  formula : ∀ x, B.inner.f (inside x) = point (A.inner.f x)

namespace BodyEmbedding
variable {A : CollaredManifold X a} {B : CollaredManifold Y b}

def refl (A : CollaredManifold X a) : BodyEmbedding A A :=
  ⟨id, .id, id, A.inner.domain.atlas.id_local, fun _ => rfl⟩

lemma inj (i : BodyEmbedding A B) : Injective i.inside := by
  intro x y h
  apply A.inner.open_emb.injective
  apply i.emb.injective
  rw [← i.formula, ← i.formula, h]

lemma openEmb (i : BodyEmbedding A B) : IsOpenEmbedding i.inside :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding i.reg i.inj

end BodyEmbedding

structure BodyFilling (A : CollaredManifold X a) (B : CollaredManifold Y b)
    (C : CollaredManifold Z c)
    (u : b.X → a.X) where
  reg : b.atlas.LocalDiffeo a.atlas u
  emb : IsClosedEmbedding u
  base : BodyEmbedding A C
  cap : BodyEmbedding B C
  weld : ∀ x y, base.point x = cap.point y ↔
    ∃ t, A.collar.boundary (u t) = x ∧ B.collar.boundary t = y
  cover : ∀ z, z ∈ range base.point ∨ z ∈ range cap.point
  bicollar : b.X × Band → C.inner.domain.X
  local_bicollar : (b.atlas.prod bandAtlas).LocalDiffeo C.inner.domain.atlas bicollar
  emb_bicollar : IsOpenEmbedding bicollar
  base_bicollar : ∀ x t, C.inner.f (bicollar (x, Band.pos t)) =
    base.point (A.collar.map (u x, t))
  cap_bicollar : ∀ x t, C.inner.f (bicollar (x, Band.neg t)) =
    cap.point (B.collar.map (x, t))

namespace BodyFilling
variable {A : CollaredManifold X a} {B : CollaredManifold Y b} {C : CollaredManifold Z c}
  {u : b.X → a.X}
variable (g : BodyFilling A B C u)

lemma bicollar_upper (x) (t : OpenUnit) :
    g.bicollar (positiveSide (x, t)) = g.base.inside (A.innerCollar (u x, t)) := by
  apply C.inner.open_emb.injective
  rw [g.base.formula, A.map_innerCollar]
  exact g.base_bicollar x (toHalf t)

lemma bicollar_under (x) (t : OpenUnit) :
    g.bicollar (negativeSide (x, t)) = g.cap.inside (B.innerCollar (x, t)) := by
  apply C.inner.open_emb.injective
  rw [g.cap.formula, B.map_innerCollar]
  exact g.cap_bicollar x (toHalf t)

open Sum (inl inr)
variable {T : OpenManifold n} {K : BoundaryPairing (a.sum b) T c}
variable {f : X ⊕ Y → Z}

/-- Extract the filled atlas, also allowing a re-marking of the cap. -/
def ofGluing
    (h : K.SmoothGluing (A.sum B) C f)
    (ur : b.atlas.LocalDiffeo a.atlas u) (ue : IsClosedEmbedding u)
    {d} {r} (s : B.PreservesCollar B d r)
    (e : b.atlas.Diffeo T.atlas)
    (reverse : Bool)
    (mold : ∀ x, (cond reverse K.left K.right) (e x) = inl (u x))
    (land : ∀ x, (cond reverse K.right K.left) (e x) = inr (d x)) :
    BodyFilling A B C u := by
  let σ : bandAtlas.Diffeo bandAtlas := cond reverse reflection (Diffeomorph.refl ..)
  let zipper := h.tube ∘ Prod.map e σ
  have plus x t :
      C.inner.f (h.tube (x, Band.pos t)) =
        f ((A.sum B).collar.map (K.right x, t)) :=
    (h.map_tube _).trans ((K.collars (A.sum B)).pos h.model (x, t))
  have minus x t :
      C.inner.f (h.tube (x, Band.neg t)) =
        f ((A.sum B).collar.map (K.left x, t)) :=
    (h.map_tube _).trans ((K.collars (A.sum B)).neg (x, t))
  have up x t : C.inner.f (zipper (x, Band.pos t)) = f (inl (A.collar.map (u x, t))) := by
    have r : (e x, σ (Band.pos t)) = (e x, cond reverse (Band.neg t) (Band.pos t)) := by
      cases reverse <;> rfl
    change C.inner.f (h.tube (e x, _)) = _
    rw [r]
    specialize mold x
    cases reverse
    · rw [Bool.cond_false] at *
      rw [plus, mold]
      rfl
    rw [Bool.cond_true] at *
    rw [minus, mold]
    rfl
  have low x t : C.inner.f (zipper (x, Band.neg t)) = f (inr (r (B.collar.map (x, t)))) := by
    have r : (e x, σ (Band.neg t)) = (e x, cond reverse (Band.pos t) (Band.neg t)) := by
      cases reverse
      · rfl
      exact Prod.ext rfl (Subtype.ext (neg_neg _))
    change C.inner.f (h.tube (e x, _)) = _
    rw [r, s.map_collar]
    specialize land x
    cases reverse
    · rw [Bool.cond_false] at *
      rw [minus, land]
      rfl
    rw [Bool.cond_true] at *
    rw [plus, land]
    rfl
  have pairs x y (eq : f x = f y) :
      let cross a b := ∃ t, inl (A.collar.boundary (u t)) = a ∧ inr (r (B.collar.boundary t)) = b
      x = y ∨ cross x y ∨ cross y x := by
    intro cross
    let sn := (K.collars (A.sum B)).embeddings
    have both t : cross (sn.p t) (sn.q t) ∨ cross (sn.q t) (sn.p t) := by
      obtain ⟨t, rfl⟩ := e.surjective t
      change cross ((A.sum B).collar.boundary (K.left (e t))) ((A.sum B).collar.boundary
          (K.right (e t))) ∨
             cross ((A.sum B).collar.boundary (K.right (e t))) ((A.sum B).collar.boundary (K.left (e t)))
      specialize mold t; specialize land t
      cases reverse
      · rw [Bool.cond_false] at mold land
        rw [mold, land]
        exact Or.inr ⟨t, rfl, congrArg inr (s.map_collar t 0)⟩
      rw [Bool.cond_true] at mold land
      rw [mold, land]
      exact Or.inl ⟨t, rfl, congrArg inr (s.map_collar t 0)⟩
    cases (h.model.eq_iff x y).mp eq with
    | refl => exact Or.inl rfl
    | forward t => exact Or.inr (both t)
    | backward t => exact Or.inr (both t).symm
  have ileft : Injective (f ∘ inl) := by
    intro x y e
    rcases pairs _ _ e with h | ⟨_,_,h⟩ | ⟨_,_,h⟩
    · exact Sum.inl_injective h
    · cases h
    · cases h
  have iright : Injective (f ∘ inr) := by
    intro x y e
    rcases pairs _ _ e with h | ⟨_,h,_⟩ | ⟨_,h,_⟩
    · exact Sum.inr_injective h
    · cases h
    · cases h
  let L : BodyEmbedding A C := {
    point := f ∘ inl
    emb := .of_continuous_injective_isClosedMap
      (h.model.quotientMap.continuous.comp continuous_inl)
      ileft (h.model.closed.comp IsClosedEmbedding.inl.isClosedMap)
    inside := h.innerMap ∘ inl
    reg := SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl _ _) h.innerMap_local
    formula := fun x => h.map_innerMap (inl x) }
  let R : BodyEmbedding B C := {
    point := f ∘ inr ∘ r
    emb := (IsClosedEmbedding.of_continuous_injective_isClosedMap
      (h.model.quotientMap.continuous.comp continuous_inr)
      iright (h.model.closed.comp IsClosedEmbedding.inr.isClosedMap)).comp r.isClosedEmbedding
    inside := h.innerMap ∘ inr ∘ s.exists_innerDiffeo.choose
    reg := SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.LocalDiffeo.comp s.exists_innerDiffeo.choose.isLocalDiffeomorph (SmoothStructure.localDiffeo_inr _ _)) h.innerMap_local
    formula := fun x => (h.map_innerMap (inr _)).trans
      (congrArg (f ∘ inr) (s.exists_innerDiffeo.choose_spec x)) }
  have ilink : Injective h.tube := fun x y eq =>
    ((K.collars (A.sum B)).isOpenEmbedding_tube h.model).injective
      (by rw [← h.map_tube, ← h.map_tube, eq])
  refine ⟨ur, ue, L, R, ?_, ?_, zipper,
    SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod e.isLocalDiffeomorph σ.isLocalDiffeomorph) h.tube_local,
    (SmoothStructure.LocalDiffeo.isOpenEmbedding h.tube_local ilink).comp
      (e.toHomeomorph.isOpenEmbedding.prodMap σ.toHomeomorph.isOpenEmbedding),
    up, low⟩
  · intro x y
    constructor
    · intro e
      rcases pairs (inl x) (inr (r y)) e with h | ⟨t,h,k⟩ | ⟨t,h,k⟩
      · cases h
      · exact ⟨t, Sum.inl_injective h, r.injective (Sum.inr_injective k)⟩
      · cases h
    · rintro ⟨t, rfl, rfl⟩
      have q := up t 0
      rw [Band.pos_zero, ← Band.neg_zero, low] at q
      exact q.symm
  · intro z
    rcases h.model.quotientMap.surjective z with ⟨x|y,rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · obtain ⟨y, rfl⟩ := r.surjective y
      exact Or.inr ⟨y, rfl⟩

end BodyFilling

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cylinder

open Gluing Cutting
open Set Function Filter _root_.Topology

open TorusGluing

def reverseInterval : Bool → ClosedBand ≃ₜ ClosedBand
| false => .refl _
| true => ClosedBand.neg

def reverseInterior : Bool → bandAtlas.Diffeo bandAtlas
| false => Diffeomorph.refl ..
| true => reflection

variable {n : ℕ} {T U : OpenManifold n}

/-- Apply map to slices and optionally reverse height. -/
def cylinderInclusion {f} (h : T.atlas.LocalDiffeo U.atlas f) (b : Bool) :
    BodyMap (Cylinder.manifold T) (Cylinder.manifold U) where
  point := Prod.map f (reverseInterval b)
  edge := Sum.elim ((cond b Sum.inr Sum.inl) ∘ f) ((cond b Sum.inl Sum.inr) ∘ f)
  inside := Prod.map f (reverseInterior b)
  localDiffeo := by
    apply SmoothStructure.localDiffeo_of_sum
    · cases b
      · exact SmoothStructure.LocalDiffeo.comp h (SmoothStructure.localDiffeo_inl _ _)
      · exact SmoothStructure.LocalDiffeo.comp h (SmoothStructure.localDiffeo_inr _ _)
    · cases b
      · exact SmoothStructure.LocalDiffeo.comp h (SmoothStructure.localDiffeo_inr _ _)
      · exact SmoothStructure.LocalDiffeo.comp h (SmoothStructure.localDiffeo_inl _ _)
  regular := SmoothStructure.LocalDiffeo.prod h (reverseInterior b).isLocalDiffeomorph
  collar := by
    cases b <;> rintro (x|x) t
    · rfl
    · rfl
    · rfl
    · exact Prod.ext rfl (Subtype.ext (neg_neg _))
  formula := by cases b <;> exact fun _ => rfl

variable {R V : OpenManifold 2} {ι κ : Type}
variable [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace κ] [DiscreteTopology κ]

def relabel (P : Parametrization V ι) (e : κ ≃ ι) : Parametrization V κ := by
  refine Parametrization.install (P.chart ∘ e) (fun i => P.chart_local _) ?_ ?_
  · intro i j x y h
    exact Prod.ext (e.injective (P.chart_eq_iff.mp h).1) (P.chart_eq_iff.mp h).2
  · intro x
    obtain ⟨i, w, rfl⟩ := P.chart_cover x
    obtain ⟨i, rfl⟩ := e.surjective i
    exact ⟨i, w, rfl⟩

namespace Tube
variable (C : BoundaryPairing R V (OpenManifold.empty 2)) (P : Parametrization V ι) (b : ι → Bool)

def incl (i : ι) : BodyMap (Cylinder.manifold smoothTorus) (PairedCylinder.manifold C) :=
  (cylinderInclusion (P.chart_local i) (b i)).trans (.suit (PairedCylinder.preservesCollar C))

lemma foot (i : ι) (x) :
    (incl C P b i).edge (Sum.inl x) = (cond (b i) C.right C.left) (P.chart i x) := by
  change PairedCylinder.boundaryDiffeo C ((cond (b i) Sum.inr Sum.inl) (P.chart i x)) = _
  cases b i <;> rfl

lemma head (i : ι) (x) :
    (incl C P b i).edge (Sum.inr x) = (cond (b i) C.left C.right) (P.chart i x) := by
  change PairedCylinder.boundaryDiffeo C ((cond (b i) Sum.inl Sum.inr) (P.chart i x)) = _
  cases b i <;> rfl

lemma union :
    Bijective (fun z : ι × Cylinder.Space smoothTorus => (incl C P b z.1).point z.2) := by
  constructor
  · rintro ⟨i, x, t⟩ ⟨j, y, u⟩ e
    obtain ⟨rfl, rfl⟩ := P.chart_eq_iff.mp (congrArg Prod.fst e)
    exact Prod.ext rfl (Prod.ext rfl ((reverseInterval _).injective (congrArg Prod.snd e)))
  · rintro ⟨x, t⟩
    obtain ⟨i, x, rfl⟩ := P.chart_cover x
    obtain ⟨t, rfl⟩ := (reverseInterval (b i)).surjective t
    exact ⟨(i, x, t), rfl⟩

end Tube

end Cylinder
end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting
open Set Function Filter _root_.Topology
open Sum (inl inr)

variable {n : ℕ}
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {a b c t : OpenManifold n} {A : CollaredManifold X a} {B : CollaredManifold Y b}
  {C : CollaredManifold Z c}
variable {s : t.X → a.X} {u : t.X → b.X}

def BodyEmbedding.compose (i : BodyEmbedding A B) (j : BodyEmbedding B C) : BodyEmbedding A C where
  point := j.point ∘ i.point
  emb := j.emb.comp i.emb
  inside := j.inside ∘ i.inside
  reg := i.reg.comp j.reg
  formula x := (j.formula _).trans (congrArg _ (i.formula x))

def BodyEmbedding.ofCollarEquiv {d r} (i : A.PreservesCollar B d r) : BodyEmbedding A B where
  point := r
  emb := r.isClosedEmbedding
  inside := i.exists_innerDiffeo.choose
  reg := i.exists_innerDiffeo.choose.isLocalDiffeomorph
  formula := i.exists_innerDiffeo.choose_spec

def BodyEmbedding.includeLeft (A : CollaredManifold X a) (B : CollaredManifold Y b) :
    BodyEmbedding A (A.sum B) where
  point := inl
  emb := .inl
  inside := inl
  reg := SmoothStructure.localDiffeo_inl _ _
  formula _ := rfl

def BodyEmbedding.includeRight (A : CollaredManifold X a) (B : CollaredManifold Y b) :
    BodyEmbedding B (A.sum B) where
  point := inr
  emb := .inr
  inside := inr
  reg := SmoothStructure.localDiffeo_inr _ _
  formula _ := rfl

structure Gluing (A : CollaredManifold X a) (B : CollaredManifold Y b) (C : CollaredManifold Z c)
    (t : OpenManifold n) (s : t.X → a.X) (u : t.X → b.X) where
  srcLoc : t.atlas.LocalDiffeo a.atlas s
  srcEmb : IsClosedEmbedding s
  dstLoc : t.atlas.LocalDiffeo b.atlas u
  dstEmb : IsClosedEmbedding u
  L : BodyEmbedding A C
  R : BodyEmbedding B C
  intersect_iff : ∀ x y, L.point x = R.point y ↔
    ∃ z, A.collar.boundary (s z) = x ∧ B.collar.boundary (u z) = y
  cover : ∀ z, z ∈ range L.point ∨ z ∈ range R.point
  bicollar : t.X × Band → C.inner.domain.X
  bicollarLoc : (t.atlas.prod bandAtlas).LocalDiffeo C.inner.domain.atlas bicollar
  bicollarEmb : IsOpenEmbedding bicollar
  neg : ∀ x h, C.inner.f (bicollar (x, Band.neg h)) = L.point (A.collar.map (s x, h))
  pos : ∀ x h, C.inner.f (bicollar (x, Band.pos h)) = R.point (B.collar.map (u x, h))

namespace Gluing
variable (w : Collars.Gluing A B C t s u)

def span (w : Collars.Gluing A B C t s u) : ClosedSpan t.X X Y :=
  ⟨A.collar.boundary ∘ s, B.collar.boundary ∘ u, A.collar.isClosedEmbedding_boundary.comp w.srcEmb,
      B.collar.isClosedEmbedding_boundary.comp w.dstEmb⟩

lemma gluing : w.span.IsPushout w.L.point w.R.point := ⟨w.L.emb, w.R.emb, w.intersect_iff, w.cover⟩

lemma bicollar_upper (x) (h : OpenUnit) :
    w.bicollar (positiveSide (x, h)) = w.R.inside (B.innerCollar (u x, h)) := by
  apply C.inner.open_emb.injective
  rw [w.R.formula, B.map_innerCollar]
  exact w.pos x (toHalf h)

lemma bicollar_under (x) (h : OpenUnit) :
    w.bicollar (negativeSide (x, h)) = w.L.inside (A.innerCollar (s x, h)) := by
  apply C.inner.open_emb.injective
  rw [w.L.formula, A.map_innerCollar]
  exact w.neg x (toHalf h)

def transport (w : Collars.Gluing A B C t s u) {Z' : Type} [TopologicalSpace Z']
    {c' : OpenManifold n} {C' : CollaredManifold Z' c'}
    {d r} (i : C.PreservesCollar C' d r) : Collars.Gluing A B C' t s u where
  srcLoc := w.srcLoc
  srcEmb := w.srcEmb
  dstLoc := w.dstLoc
  dstEmb := w.dstEmb
  L := BodyEmbedding.compose w.L (BodyEmbedding.ofCollarEquiv i)
  R := BodyEmbedding.compose w.R (BodyEmbedding.ofCollarEquiv i)
  intersect_iff x y := r.injective.eq_iff.trans (w.intersect_iff x y)
  cover z := by
    obtain ⟨z, rfl⟩ := r.surjective z
    rcases w.cover z with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  bicollar := (BodyEmbedding.ofCollarEquiv i).inside ∘ w.bicollar
  bicollarLoc := w.bicollarLoc.comp (BodyEmbedding.ofCollarEquiv i).reg
  bicollarEmb := (BodyEmbedding.ofCollarEquiv i).openEmb.comp w.bicollarEmb
  neg x h := ((BodyEmbedding.ofCollarEquiv i).formula _).trans (congrArg _ (w.neg x h))
  pos x h := ((BodyEmbedding.ofCollarEquiv i).formula _).trans (congrArg _ (w.pos x h))

variable {t' : OpenManifold n} {K : BoundaryPairing (a.sum b) t' c}

def ofGluing {f} (h : K.SmoothGluing (A.sum B) C f) (e : t.atlas.Diffeo t'.atlas)
    (rev : Bool)
    (ep : ∀ x, (cond rev K.right K.left) (e x) = inl (s x))
    (eq : ∀ x, (cond rev K.left K.right) (e x) = inr (u x)) :
    Collars.Gluing A B C t s u := by
  let σ : bandAtlas.Diffeo bandAtlas := cond rev reflection (Diffeomorph.refl ..)
  let zipper := h.tube ∘ Prod.map e σ
  have plus x t :
      C.inner.f (h.tube (x, Band.pos t)) =
        f ((A.sum B).collar.map (K.right x, t)) :=
    (h.map_tube _).trans ((K.collars (A.sum B)).pos h.model (x, t))
  have minus x t :
      C.inner.f (h.tube (x, Band.neg t)) =
        f ((A.sum B).collar.map (K.left x, t)) :=
    (h.map_tube _).trans ((K.collars (A.sum B)).neg (x, t))

  have up x t : C.inner.f (zipper (x, Band.pos t)) = f (inr (B.collar.map (u x, t))) := by
    have r : (e x, σ (Band.pos t)) = (e x, cond rev (Band.neg t) (Band.pos t)) := by
      cases rev <;> rfl
    change C.inner.f (h.tube (e x, _)) = _
    rw [r]
    specialize eq x
    cases rev
    · rw [Bool.cond_false] at *
      rw [plus, eq]
      rfl
    rw [Bool.cond_true] at *
    rw [minus, eq]
    rfl
  have low x t : C.inner.f (zipper (x, Band.neg t)) = f (inl (A.collar.map (s x, t))) := by
    have r : (e x, σ (Band.neg t)) = (e x, cond rev (Band.pos t) (Band.neg t)) := by
      cases rev
      · rfl
      exact Prod.ext rfl (Subtype.ext (neg_neg _))
    change C.inner.f (h.tube (e x, _)) = _
    rw [r]
    specialize ep x
    cases rev
    · rw [Bool.cond_false] at *
      rw [minus, ep]
      rfl
    rw [Bool.cond_true] at *
    rw [plus, ep]
    rfl

  have pairs x y (E : f x = f y) :
      let cross a b := ∃ t, inl (A.collar.boundary (s t)) = a ∧ inr (B.collar.boundary (u t)) = b
      x = y ∨ cross x y ∨ cross y x := by
    intro cross
    let sn := (K.collars (A.sum B)).embeddings
    have both t : cross (sn.p t) (sn.q t) ∨ cross (sn.q t) (sn.p t) := by
      obtain ⟨t, rfl⟩ := e.surjective t
      change cross ((A.sum B).collar.boundary (K.left (e t))) ((A.sum B).collar.boundary
          (K.right (e t))) ∨
             cross ((A.sum B).collar.boundary (K.right (e t))) ((A.sum B).collar.boundary (K.left (e t)))
      specialize ep t; specialize eq t
      cases rev
      · rw [Bool.cond_false] at ep eq
        rw [ep, eq]
        exact Or.inl ⟨t, rfl, rfl⟩
      rw [Bool.cond_true] at ep eq
      rw [ep, eq]
      exact Or.inr ⟨t, rfl, rfl⟩
    cases (h.model.eq_iff x y).mp E with
    | refl => exact Or.inl rfl
    | forward t => exact Or.inr (both t)
    | backward t => exact Or.inr (both t).symm
  have ileft : Injective (f ∘ inl) := by
    intro x y e
    rcases pairs _ _ e with h | ⟨_,_,h⟩ | ⟨_,_,h⟩
    · exact Sum.inl_injective h
    · cases h
    · cases h
  have iright : Injective (f ∘ inr) := by
    intro x y e
    rcases pairs _ _ e with h | ⟨_,h,_⟩ | ⟨_,h,_⟩
    · exact Sum.inr_injective h
    · cases h
    · cases h
  let L : BodyEmbedding A C := {
    point := f ∘ inl
    emb := .of_continuous_injective_isClosedMap
      (h.model.quotientMap.continuous.comp continuous_inl)
      ileft (h.model.closed.comp IsClosedEmbedding.inl.isClosedMap)
    inside := h.innerMap ∘ inl
    reg := SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl _ _) h.innerMap_local
    formula := fun x => h.map_innerMap (inl x) }
  let R : BodyEmbedding B C := {
    point := f ∘ inr
    emb := .of_continuous_injective_isClosedMap
      (h.model.quotientMap.continuous.comp continuous_inr)
      iright (h.model.closed.comp IsClosedEmbedding.inr.isClosedMap)
    inside := h.innerMap ∘ inr
    reg := SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr _ _) h.innerMap_local
    formula := fun x => h.map_innerMap (inr x) }
  have ilink : Injective h.tube := fun x y eq =>
    ((K.collars (A.sum B)).isOpenEmbedding_tube h.model).injective
      (by rw [← h.map_tube, ← h.map_tube, eq])

  have ep' : inl ∘ s = (cond rev K.right K.left) ∘ e := (funext ep).symm
  have eq' : inr ∘ u = (cond rev K.left K.right) ∘ e := (funext eq).symm
  have sp' : t.atlas.LocalDiffeo (a.sum b).atlas (inl ∘ s) := by
    rw [ep']
    apply SmoothStructure.LocalDiffeo.comp e.isLocalDiffeomorph
    cases rev
    · exact K.left_local
    · exact K.right_local
  have sq' : t.atlas.LocalDiffeo (a.sum b).atlas (inr ∘ u) := by
    rw [eq']
    apply SmoothStructure.LocalDiffeo.comp e.isLocalDiffeomorph
    cases rev
    · exact K.right_local
    · exact K.left_local
  have sp : t.atlas.LocalDiffeo a.atlas s := fun x =>
    SmoothStructure.cancel_left (SmoothStructure.localDiffeo_inl _ _ _) Sum.inl_injective (sp' x)
  have sq : t.atlas.LocalDiffeo b.atlas u := fun x =>
    SmoothStructure.cancel_left (SmoothStructure.localDiffeo_inr _ _ _) Sum.inr_injective (sq' x)
  have cp : IsClosedEmbedding s := by
    have : IsClosedEmbedding ((inl : _ → _ ⊕ b.X) ∘ s) := by
      rw [ep']
      apply IsClosedEmbedding.comp _ e.toHomeomorph.isClosedEmbedding
      cases rev
      · exact K.closed_left
      · exact K.closed_right
    exact this.of_comp IsClosedEmbedding.inl.isEmbedding
  have cq : IsClosedEmbedding u := by
    have : IsClosedEmbedding ((inr : _ → a.X ⊕ _) ∘ u) := by
      rw [eq']
      apply IsClosedEmbedding.comp _ e.toHomeomorph.isClosedEmbedding
      cases rev
      · exact K.closed_right
      · exact K.closed_left
    exact this.of_comp IsClosedEmbedding.inr.isEmbedding
  refine ⟨sp, cp, sq, cq, L, R, ?_, ?_, zipper,
    SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod e.isLocalDiffeomorph σ.isLocalDiffeomorph) h.tube_local,
    (SmoothStructure.LocalDiffeo.isOpenEmbedding h.tube_local ilink).comp
      (e.toHomeomorph.isOpenEmbedding.prodMap σ.toHomeomorph.isOpenEmbedding),
    low, up⟩
  · intro x y
    constructor
    · intro e
      rcases pairs (inl x) (inr y) e with h | ⟨t,h,k⟩ | ⟨t,h,k⟩
      · cases h
      · exact ⟨t, Sum.inl_injective h, Sum.inr_injective k⟩
      · cases h
    · rintro ⟨t, rfl, rfl⟩
      have q := up t 0
      rw [Band.pos_zero, ← Band.neg_zero, low] at q
      exact q
  · intro z
    rcases h.model.quotientMap.surjective z with ⟨x|y,rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

end Gluing

end

end OAI.Geometry.Manifold.Collars
