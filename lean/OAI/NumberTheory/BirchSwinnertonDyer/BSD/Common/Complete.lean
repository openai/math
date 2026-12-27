module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CharacterClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Universal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

/-!
## The point-class homomorphism and its completeness

If a biextension P on abelian varieties A and B separates B-points
(over all rings) and exhausts primitive line bundles (over algebraically
closed fields), then it classifies families of primitive bundles on A
over any reduced parameter scheme, and in particular P is universal.
-/

variable {R : Type} [CommRing R]
  {S T : Type} [CommRing S] [CommRing T] {f : R →+* S}
variable {K L : Type} [Field K] [Field L]

namespace Sch

lemma ClosedCondition.congr {X : Sch R} {P Q : X.PtPred} (h : ClosedCondition P)
    (e : ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f), P x ↔ Q x) :
    ClosedCondition Q := by
  intro S _ f x
  obtain ⟨I,hI⟩ := h x
  exact ⟨I,fun g => (e _).symm.trans (hI g)⟩

/-- Graph criterion. -/
lemma ClosedCondition.exists_graph {X Y : Sch R}
    [AlgebraicGeometry.IsReduced X.scheme.left] [IsProper Y.scheme.hom]
    {P : (X.prod Y).PtPred} (h : ClosedCondition P)
    (uniq : ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) (y z : Y.pt f),
      P (x,y) → P (x,z) → y = z)
    (ex : ∀ {L : Type} [Field L] [IsAlgClosed L] {f : R →+* L} (x : X.pt f),
      ∃ y, P (x,y)) :
    ∃ u : X ⟶ Y, ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f), P (x,u.app f x) := by
  let j := h.ι ≫ prodFst X Y
  have ci : IsClosedImmersion j.scheme.left := by
    rw [IsClosedImmersion.iff_isProper_and_mono, mono_scheme_iff, mono_iff_app]
    refine ⟨?_, ?_⟩
    · simp only [j, scheme_comp, Over.comp_left]
      have : IsProper (prodFst X Y).scheme.left := prodFst_prop _ inferInstance
      infer_instance
    · rintro S _ f ⟨⟨x,y⟩,hy⟩ ⟨⟨w,z⟩,hz⟩ (e : x = w)
      subst w
      obtain rfl := uniq x y z hy hz
      rfl
  have surj := surjective_of_ac j (fun _ x =>
    (ex x).elim fun y e => ⟨⟨(x,y),e⟩,rfl⟩)
  have := (isIso_scheme_iff j).mp (isIso_of_isClosedImmersion_of_surjective _)
  refine ⟨inv j ≫ h.ι ≫ prodSnd X Y, ?_⟩
  intro S _ f x
  let z := (inv j).app f x
  change P (x,z.1.2)
  have e : j.app f z = x := by simp [z,← comp_app]
  rw [← e]
  exact z.2

variable {X Y Z W : Sch R}

lemma sliceCls_fst (p : X.Pics) (y : Y.pt f) :
    sliceCls X y ((prodFst X Y).pullCls p) = X.bcCls f p := by
  induction p using Pics.induction; rfl

lemma sliceCls_cross_left (p : (X.prod Y).Pics) (u : Z ⟶ X) (y : Y.pt f) :
    sliceCls Z y ((cross u (𝟙 Y)).pullCls p) =
      (u.bc f).pullCls (sliceCls X y p) := by
  induction p using Pics.induction; rfl

def Normalized (o : X.Const) (p : (X.prod Y).Pics) : Prop :=
  (o.left Y).pullCls p = 0

namespace Normalized

variable {o : X.Const} {p q : (X.prod Y).Pics}

lemma sub (h : Normalized o p) (k : Normalized o q) : Normalized o (p-q) := by
  unfold Normalized
  rw [map_sub,h,k,sub_self]

lemma pull (h : Normalized o p) (u : Z ⟶ Y) :
    Normalized o ((cross (𝟙 X) u).pullCls p) := by
  rw [Normalized,pullCls_pullCls, show (o.left Z ≫ cross (𝟙 X) u) = u ≫ o.left Y from rfl,
    ← pullCls_pullCls,h,map_zero]

end Normalized

namespace SeeSaw

variable {A B C D : Sch K} {o : A.Const} {p q : (A.prod B).Pics}
variable (ha : A.SeeSaw)
include ha

theorem ext_slices (hp : Normalized o p) (hq : Normalized o q)
    (e : ∀ {S : Type} [CommRing S] {f : K →+* S} (y : B.pt f), A.sliceCls y p = A.sliceCls y q) :
    p = q := sub_eq_zero.mp ((ha.trivial_iff (hp.sub hq)).mpr fun y => by rw [map_sub,e,sub_self])

lemma closed_eq (hp : Normalized o p) (hq : Normalized o q) :
    ClosedCondition (fun y => A.sliceCls y p = A.sliceCls y q) :=
  @ClosedCondition.congr _ _ _ _ _ (@SeeSaw.closed _ _ _ _ ha _ _ (hp.sub hq)) (fun y => by rw [map_sub,sub_eq_zero])

lemma closed_eq_pull {r : (A.prod C).Pics}
    (hp : Normalized o p) (hr : Normalized o r) (u : D ⟶ B) (v : D ⟶ C) :
    ClosedCondition (fun d => A.sliceCls (u.app _ d) p = A.sliceCls (v.app _ d) r) :=
  @ClosedCondition.congr _ _ _ _ _
    (@closed_eq _ _ _ _ _ _ _ ha (hp.pull u) (hr.pull v)) (fun _ => by rw [sliceCls_cross,sliceCls_cross])

end SeeSaw
end Sch

namespace Biext

open Sch

variable {G H G' H' : GS R} (P : Biext G H)

/-- The point-class homomorphism on S-points. -/
def clPt (f : R →+* S) : H.pt f →+ (G.space.bc f).Pics := (P.bc f).pointClass

lemma slice_line (y : H.pt f) :
    G.space.sliceCls (Y := H.space) y P.line.cl = P.clPt f y := rfl

lemma primitive_clPt (y : H.pt f) : (G.bc f).Primitive (P.clPt f y) :=
  (P.bc f).primitive_pointClass y

lemma bc_clPt (y : H.pt f) (i : S →+* T) :
    (G.space.bc f).bcCls i (P.clPt f y) = P.clPt (i.comp f) (H.map i rfl y) :=
  bc_sliceCls (Y := H.space) P.line.cl y i

lemma normalized : Normalized G.originConst P.line.cl := P.biPrimitive.left.leftZero

structure Faithful : Prop where
  inj : ∀ {S : Type} [CommRing S] (f : R →+* S), Function.Injective (P.clPt f)

variable {P} {Q : Biext G' H'} {u : G ⟶ G'} {v : H' ⟶ H}

lemma Faithful.bc (h : P.Faithful) (f : R →+* S) : (P.bc f).Faithful := by
  constructor; intro _ _ i; exact h.inj (i.comp f)

lemma IsAdjoint.clPt (h : P.IsAdjoint Q u v) (y : H'.pt f) :
    P.clPt f (v.app f y) = (u.space.bc f).pullCls (Q.clPt f y) :=
  (h.bc f).pointClass y

lemma IsAdjoint.clPt_id {Q : Biext G H'} (h : P.IsAdjoint Q (𝟙 _) v) (y : H'.pt f) :
    P.clPt f (v.app f y) = Q.clPt f y :=
  (h.clPt y).trans (id_pullCls _)

lemma normalized_left (Q : Biext G' H') (u : G ⟶ G') :
    Normalized G.originConst ((cross u.space (𝟙 _)).pullCls Q.line.cl) := by
  have e : G.originConst.left H'.space ≫ cross u.space (𝟙 _) =
      G'.originConst.left H'.space := by
    ext S _ f x
    exact Prod.ext (map_zero (u.app f)) rfl
  rw [Normalized,pullCls_pullCls,e]
  exact Q.normalized

end Biext

namespace Biext
open Sch

variable {A B C D : AV K} {P : Biext A.toGS B.toGS} {Q : Biext C.toGS D.toGS}
variable {u : A.Hom C} {v : D.Hom B}

/-- Adjunction over abelian varieties is equivalent to agreement on point classes. -/
lemma isAdjoint_iff_pt :
    P.IsAdjoint Q u v ↔ ∀ {S : Type} [CommRing S] {f : K →+* S} (y : D.pt f),
      P.clPt f (v.app f y) = (u.space.bc f).pullCls (Q.clPt f y) := by
  refine ⟨fun h => fun y => h.clPt y, fun h => isAdjoint_iff.mpr ?_⟩
  apply A.seeSaw.ext_slices (P.normalized.pull v.space) (Q.normalized_left u)
  intro _ _ _ y
  rw [sliceCls_cross,sliceCls_cross_left]
  exact h y

/-- Complete: separates points and exhausts primitive classes over
algebraically closed fields. -/
structure Complete (P : Biext A.toGS B.toGS) : Prop where
  faithful : P.Faithful
  full : ∀ {L : Type} [Field L] [IsAlgClosed L] {i : K →+* L} {p : (A.space.bc i).Pics},
    (A.bc i).Primitive p → ∃ y, P.clPt i y = p

namespace Complete

variable (h : P.Complete)
include h

lemma bc (i : K →+* L) :
    Complete (A := A.bc i) (B := B.bc i) (P.bc i) where
  faithful := h.faithful.bc i
  full := by intro _ _ _ j _; exact h.full (i := j.comp i)

variable {Y : Sch K} [AlgebraicGeometry.IsReduced Y.scheme.left]
variable {p : (A.space.prod Y).Pics} (hp : Normalized A.originConst p)
  (prim : ∀ {L : Type} [Field L] [IsAlgClosed L] {i : K →+* L} (y : Y.pt i),
    (A.bc i).Primitive (A.space.sliceCls y p))

include hp prim in
lemma classify_pt :
    ∃ v : Y ⟶ B.space, ∀ {S : Type} [CommRing S] {f : K →+* S} (y : Y.pt f),
      P.clPt f (v.app f y) = A.space.sliceCls y p := by
  let d : (Y.prod B.space).PtPred := fun z =>
    P.clPt _ z.2 = A.space.sliceCls z.1 p
  have hd : ClosedCondition d :=
    A.seeSaw.closed_eq_pull P.normalized hp (prodSnd Y _) (prodFst _ _)
  exact hd.exists_graph (fun _ _ _ e e' => h.faithful.inj _ (e.trans e'.symm))
    (fun y => h.full (prim y))

include hp prim in
/-- Classification of normalized families over reduced parameter schemes. -/
theorem classify : ∃! v : Y ⟶ B.space,
    (cross (𝟙 A.space) v).pullCls P.line.cl = p := by
  obtain ⟨v,hv⟩ := h.classify_pt hp prim
  refine ⟨v, A.seeSaw.ext_slices (P.normalized.pull _) hp (fun y => ?_), ?_⟩
  · rw [sliceCls_cross]
    exact hv y
  · intro w hw
    ext S _ f y
    apply h.faithful.inj f
    rw [hv,← hw,sliceCls_cross]
    rfl

lemma surj {p : A.space.Pics} (hp : A.Primitive p) : ∃ y, P.pointClass y = p := by
  have hn : Normalized A.originConst ((prodFst A.space A.space).pullCls p) := by
    rw [Normalized,pullCls_pullCls]
    exact hp.zero_pull (X := A.space)
  have := A.integral_space
  obtain ⟨v,hv⟩ := h.classify_pt hn (fun y => by rw [sliceCls_fst]; exact hp.bc _)
  refine ⟨v.app (.id K) (0 : A.pt _), (hv (0 : A.pt (.id K))).trans ?_⟩
  rw [sliceCls_fst]
  exact id_bcCls p

lemma lift (Q : Biext C.toGS D.toGS) (u : A.Hom C) :
    ∃! v : D.Hom B, P.IsAdjoint Q u v := by
  have := D.integral_space
  obtain ⟨w,hw⟩ := h.classify_pt (Q.normalized_left u)
    (fun y => by rw [sliceCls_cross_left]; exact GS.Primitive.pull (Q.primitive_clPt y) (u.bc _))
  have hw' {S : Type} [CommRing S] {f : K →+* S} (y : D.pt f) :
      P.clPt f (w.app f y) = (u.space.bc f).pullCls (Q.clPt f y) := by
    rw [hw,sliceCls_cross_left]
    rfl
  let v : D.Hom B :=
    ⟨fun f => AddMonoidHom.mk' (w.app f) (fun y z => h.faithful.inj f (by
        rw [map_add,hw',hw',hw',map_add,map_add])),
     w.naturality⟩
  refine ⟨v,isAdjoint_iff_pt.mpr (fun y => hw' y),fun v' hv' => ?_⟩
  ext S _ f y
  exact h.faithful.inj f ((hv'.clPt y).trans (hw' y).symm)

theorem universal : P.Universal :=
  by intro _ _ i _ _ Q u; exact (h.bc i).lift Q u

lemma of_iso {Q : Biext A.toGS D.toGS} {v : D.Hom B} [IsIso v]
    (e : P.IsAdjoint Q (𝟙 _) v) : Q.Complete where
  faithful := by
    constructor
    intro _ _ f y z he
    apply ((GS.isIso_iff_app v).mp inferInstance f).1
    apply h.faithful.inj f
    rwa [e.clPt_id,e.clPt_id]
  full := by
    intro _ _ _ i p hp
    obtain ⟨y,rfl⟩ := h.full hp
    obtain ⟨z,rfl⟩ := ((GS.isIso_iff_app v).mp inferInstance i).2 y
    exact ⟨z,(e.clPt_id z).symm⟩

theorem of_universal {Q : Biext A.toGS D.toGS} (e : Q.Universal) : Q.Complete :=
  h.of_iso (Universal.compare_inv h.universal e)

end Complete
end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
