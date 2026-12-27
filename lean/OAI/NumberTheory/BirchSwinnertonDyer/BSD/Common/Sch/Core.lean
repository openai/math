module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Recognizing restriction of scalars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Sch

open Weil

variable {R A S T : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] [CommRing T] {Y Z : Sch R} {X : Sch A}

local notation "η" => algebraMap R A

variable {f : R →+* S} {g : R →+* T}

section Points

variable (A)

/-- Extension of a point over base change. -/
@[instance_reducible]
def resBCPoint (y : Y.pt f) : (Y.bc η).pt (BC.left A f) :=
  Y.map _ (BC.push A f).comm.symm y

lemma resBCPoint_desc {i : A →+* T} {j : S →+* T} (h : i.comp η = j.comp f) (y : Y.pt f) :
    (Y.bc η).map ((BC.push A f).desc _ _ h) (BC.push ..).desc_left (resBCPoint A y) =
      Y.map j h.symm y :=
  Y.map_map_eq (BC.push A f).desc_right _

variable (Y)

lemma resBCPoint_map (i : S →+* T) (h : i.comp f = g) (y : Y.pt f) :
    resBCPoint A (Y.map i h y) = (Y.bc η).map (BC.map A i h) (BC.map_left A) (resBCPoint A y) := by
  change Y.map _ _ _ = Y.map _ _ (Y.map _ _ _)
  rw [map_map, map_map]
  exact Y.map_congr (BC.map_right A).symm _

variable {Y}

lemma resBCPoint_app (u : Y ⟶ Z) (y : Y.pt f) :
    resBCPoint A (u.app f y) = (u.bc η).app (BC.left A f) (resBCPoint A y) :=
  (u.naturality _ _ _).symm

variable {A}

@[instance_reducible]
def resApp (u : Y.bc η ⟶ X) (y : Y.pt f) : X.pt (BC.left A f) :=
  u.app _ (resBCPoint A y)

lemma resApp_map (u : Y.bc η ⟶ X) (i : S →+* T) (h : i.comp f = g) (y : Y.pt f) :
    resApp u (Y.map i h y) = X.map (BC.map A i h) (BC.map_left A) (resApp u y) := by
  rw [resApp, resBCPoint_map, u.naturality]
  rfl

lemma resApp_comp (u : Y.bc η ⟶ X) (v : Z ⟶ Y) (z : Z.pt f) :
    resApp (v.bc η ≫ u) z = resApp u (v.app f z) := by
  rw [resApp, resApp, resBCPoint_app]
  rfl

lemma resApp_desc (u : Y.bc η ⟶ X) {i : A →+* T} {j : S →+* T}
    (h : i.comp η = j.comp f) (y : Y.pt f) :
    X.map ((BC.push A f).desc _ _ h) (BC.push ..).desc_left (resApp u y) =
      u.app i (Y.map j h.symm y) := by
  rw [resApp, ← u.naturality, resBCPoint_desc]

lemma resApp_formula (u : Y.bc η ⟶ X) {i : A →+* S} (y : (Y.bc η).pt i) :
    u.app i y = X.map ((BC.push A (i.comp η)).desc i (.id _) rfl)
      (BC.push ..).desc_left (resApp (f := i.comp η) u y) := by
  rw [resApp_desc, map_id]

lemma hom_ext_res {u v : Y.bc η ⟶ X}
    (h : ∀ {S} [CommRing S] {f : R →+* S} (y : Y.pt f), resApp u y = resApp v y) :
    u = v := by
  ext S _ i y
  rw [resApp_formula u, resApp_formula v, h]

lemma exists_resApp_spec (x : X.pt (BC.left A f)) :
    ∃ u : (spec f).bc η ⟶ X, resApp u (specId f) = x := by
  let d {T} [CommRing T] (i : A →+* T) (s : ((spec f).bc η).pt i) :=
    (BC.push A f).desc i s.val s.property.symm
  have d₁ {T} [CommRing T] (i : A →+* T) (s) : (d i s).comp (BC.left A f) = i :=
    RingPushout.desc_left _
  have d₂ {T} [CommRing T] (i : A →+* T) (s) : (d i s).comp (BC.right A f) = s.val :=
    RingPushout.desc_right _
  refine ⟨⟨fun i s => X.map _ (d₁ i s) x, ?_⟩, ?_⟩
  · intro T U _ _ i j k hk s
    refine (X.map_map_eq ((BC.push A f).ext ?_ ?_) x).symm
    · rw [RingHom.comp_assoc, d₁, d₁, hk]
    · rw [RingHom.comp_assoc, d₂, d₂]
      rfl
  · change X.map (d _ _) _ x = x
    refine Eq.trans ?_ (X.map_id x)
    refine X.map_congr ((BC.push A f).ext ?_ ?_) x
    · rw [d₁]; rfl
    · rw [d₂]; rfl

lemma resApp_eval [X.HasRes R] (x : (X.res R).pt f) :
    resApp (X.resEval R) x = x := by
  change X.resPt _ (BC.push A f).comm x = _
  rw [resPt_eq_map]
  exact (X.map_congr ((BC.push A f).ext (BC.push ..).desc_left (BC.push ..).desc_right) x).trans
    (X.map_id x)

def ResBijective (u : Y.bc η ⟶ X) : Prop :=
  ∀ {S} [CommRing S] (f : R →+* S), Function.Bijective (resApp (f := f) u)

variable {u : Y.bc (algebraMap R A) ⟶ X}

lemma ResBijective.hasRes (h : ResBijective u) : X.HasRes R := by
  let e {S} [CommRing S] (f : R →+* S) :=
    Equiv.ofBijective (resApp (f := f) u) (h f)
  refine ⟨⟨modelVia Y (fun f => (e f).symm) ?_⟩⟩
  intro S T _ _ f g i hi x
  obtain ⟨y,rfl⟩ := (e f).surjective x
  apply (e g).injective
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  exact (resApp_map ..).symm

def ResBijective.iso [X.HasRes R] (h : ResBijective u) :
    Y ≅ X.res R :=
  isoOfBijective (resLift u) h

lemma ResBijective.exists (h : ResBijective u) (v : Z.bc η ⟶ X) :
    ∃ w : Z ⟶ Y, w.bc η ≫ u = v := by
  let := h.hasRes
  let w : Z ⟶ Y := resLift v ≫ h.iso.inv
  have hw : w ≫ h.iso.hom = resLift v := by simp [w]
  refine ⟨w, hom_ext_res fun z => ?_⟩
  rw [resApp_comp]
  exact congr($(hw).app _ z)

end Points

lemma isPullback_resBCPoint (A : Type) [CommRing A] [Algebra R A] (y : Y.pt f) :
    IsPullback ((Y.bc (algebraMap R A)).probe (resBCPoint A y)) (spMap (BC.right A f))
      (Y.bcProj (algebraMap R A)) (Y.probe y) := by
  refine .of_right ?_ ?_ (Y.isPullback_bc _).flip
  · rw [probe_over, probe_over]
    exact ((BC.push A f).isPushout.op.map Scheme.Spec).flip
  · rw [probe_bc]
    exact probe_map _ _ _

lemma finite_bcProj (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A] (Y : Sch R) :
    IsFinite (Y.bcProj (algebraMap R A)) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (Y.isPullback_bc _).flip
    ((IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance))

namespace OpenSub

variable [Module.Finite R A]

/-- Largest open whose base change is contained in the given open. -/
@[instance_reducible]
def resCore (P : (Y.bc η).OpenSub) : Y.OpenSub where
  contains y := P.contains (resBCPoint A y)
  definesOpen := by
    have := finite_bcProj A Y
    refine ⟨⟨_, ((Y.bcProj η).isClosedMap _ P.opens.isOpen.isClosed_compl).isOpen_compl⟩, ?_⟩
    intro S _ f y
    refine (P.contains_iff (resBCPoint A y)).trans ?_
    change _ ↔ Set.range _ ⊆ ((Y.bcProj η) '' (P.opens : Set _)ᶜ)ᶜ
    have h := isPullback_resBCPoint A y
    constructor
    · rintro h₁ _ ⟨s,rfl⟩ ⟨y',hy',e⟩
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback h y' s e
      exact hy' (h₁ ⟨z,hz⟩)
    · rintro h₁ _ ⟨z,rfl⟩
      by_contra h₂
      exact (h₁ ⟨_,rfl⟩) ⟨_,h₂,congr($(h.w) z)⟩

/-- Open locus where the adjoint point lands in P. -/
@[instance_reducible]
def resLocus (P : X.OpenSub) (u : Y.bc η ⟶ X) : Y.OpenSub :=
  (P.pull u).resCore

variable (P : X.OpenSub)

lemma resLocus_contains (u : Y.bc η ⟶ X) (y : Y.pt f) :
    (P.resLocus u).contains y ↔ P.contains (resApp u y) := .rfl

/-- The restriction of u to the locus, landing in P. -/
@[instance_reducible]
def resLocusMap (u : Y.bc η ⟶ X) :
    (P.resLocus u).obj.bc η ⟶ P.obj :=
  P.lift ((P.resLocus u).ι.bc η ≫ u) (by
    intro S _ i y
    change P.contains (u.app i y.val)
    rw [resApp_formula]
    exact P.contains_map y.property _ _)

lemma resLocusMap_resApp (u : Y.bc η ⟶ X) (y : (P.resLocus u).obj.pt f) :
    (resApp (P.resLocusMap u) y).val = resApp u y.val :=
  resApp_comp u (P.resLocus u).ι y

lemma resBijective_locus {u : Y.bc η ⟶ X} (h : ResBijective u) :
    ResBijective (P.resLocusMap u) := by
  intro S _ f
  constructor
  · intro y z he
    refine Subtype.ext ((h f).injective ?_)
    rw [← resLocusMap_resApp, ← resLocusMap_resApp, he]
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := (h f).surjective x
    exact ⟨⟨y,hx⟩, Subtype.ext (resLocusMap_resApp ..)⟩

end OpenSub

section Gluing

variable {I : Type} (P : I → X.OpenSub) (R)

/-- Family covering field points of the restriction. -/
def ResFamily : Prop :=
  ∀ {K} [Field K] (f : R →+* K) (x : X.pt (BC.left A f)), ∃ i, (P i).contains x

variable {P R} [Module.Finite R A]

lemma ResFamily.covers (h : ResFamily R P) (u : Y.bc η ⟶ X) :
    IsCover (fun i => ((P i).resLocus u).ι) :=
  .of_field (fun _ => inferInstance) (by
    intro K _ f y
    obtain ⟨i,hi⟩ := h f (resApp u y)
    exact ⟨i,⟨y,hi⟩,rfl⟩)

variable [∀ i, (P i).obj.HasRes R]

private lemma atlas_data (P : I → X.OpenSub) [∀ i, (P i).obj.HasRes R] :
    ∃ (Y : Sch R) (u : Y.bc η ⟶ X) (v : ∀ i, (P i).obj.res R ⟶ Y),
      IsCover v ∧
      (∀ i {S} [CommRing S] (f : R →+* S) (x), resApp u ((v i).app f x) = x.val) ∧
      (∀ i j {S} [CommRing S] (f : R →+* S) (x : ((P i).obj.res R).pt f)
        (y : ((P j).obj.res R).pt f), x.val = y.val → (v i).app f x = (v j).app f y) := by
  let W i := (P i).obj.res R
  let e i : (W i).bc η ⟶ X := (P i).obj.resEval R ≫ (P i).ι
  have he i {S} [CommRing S] (f : R →+* S) (x : (W i).pt f) :
      resApp (e i) x = x.val :=
    congrArg ((P i).ι.app _) (resApp_eval x)
  let D : AtlasRel W := {
    rel := fun x y => x.val = y.val
    same := ⟨Subtype.ext, fun h => by rw [h]⟩
    symm := Eq.symm
    trans := Eq.trans
    map := fun h _ _ => congrArg (X.map _ _) h
    domain := by
      intro i j
      obtain ⟨V,hV⟩ := ((P j).resLocus (e i)).definesOpen
      refine ⟨V, ?_⟩
      intro S _ f x
      rw [← hV]
      change _ ↔ (P j).contains (resApp (e i) x)
      rw [he]
      constructor
      · rintro ⟨y,hy⟩
        exact hy.symm ▸ y.property
      · exact fun hx => ⟨⟨_,hx⟩, rfl⟩ }
  obtain ⟨Y,v,hv,hw⟩ := D.exists_glue
  obtain ⟨u,hu⟩ := (hv.bc η).exists_glue e (by
    intro i j S _ a x y hxy
    have t : x.val = y.val := hw.mpr hxy
    rw [resApp_formula (e i), resApp_formula (e j), he, he, t])
  refine ⟨Y,u,v,hv, ?_, fun _ _ _ _ _ _ _ => hw.mp⟩
  intro i S _ f x
  rw [← resApp_comp, hu]
  exact he i f x

lemma ResFamily.hasRes (h : ResFamily R P) : X.HasRes R := by
  obtain ⟨Y,u,v,hv,he,hj⟩ := atlas_data (R := R) P
  refine ResBijective.hasRes (u := u) ?_
  intro S _ f
  constructor
  · intro a b hab
    apply pt_ext_local
    intro T _ _ j
    obtain ⟨i,x,hx⟩ := hv.exists_lift (Y.map (g := j.comp f) j rfl a)
    obtain ⟨k,y,hy⟩ := hv.exists_lift (Y.map (g := j.comp f) j rfl b)
    rw [← hx, ← hy]
    apply hj
    rw [← he, ← he, hx, hy, resApp_map, resApp_map, hab]
  · intro x
    obtain ⟨g,hg⟩ := exists_resApp_spec x
    let Q i := (P i).resLocus g
    let l i : (Q i).obj ⟶ (P i).obj.res R := resLift ((P i).resLocusMap g)
    have hl i {T} [CommRing T] (b : R →+* T) (z) :
        ((l i).app b z).val = resApp g z.val :=
      (P i).resLocusMap_resApp _ _
    have c : IsCover (fun i => (Q i).ι) := h.covers g
    obtain ⟨a,ha⟩ := c.exists_glue (fun i => l i ≫ v i) (by
      intro i j T _ b z w hzw
      change z.val = w.val at hzw
      exact hj i j b _ _ (by rw [hl, hl, hzw]))
    have : a.bc η ≫ u = g := by
      apply (c.bc η).hom_ext
      intro i
      apply hom_ext_res
      intro T _ b z
      rw [resApp_comp, resApp_comp, resApp_comp]
      have ha' : a.app b ((Q i).ι.app b z) = (v i).app b ((l i).app b z) :=
        congr($(ha i).app b z)
      rw [ha', he, hl]
      rfl
    exact ⟨a.app f (specId f), by rw [← resApp_comp, this, hg]⟩

end Gluing

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
