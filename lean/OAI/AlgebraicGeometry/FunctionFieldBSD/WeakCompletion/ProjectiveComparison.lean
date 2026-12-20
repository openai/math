module

import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Regions
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.TwistAcyclic
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Charts


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

open Scaling

variable {p : ℕ} {k : Kit} {s t u v : Face k.ι}

open CategoryTheory _root_.AlgebraicGeometry Limits

open DaggerRing (unit)
open scoped TensorProduct

lemma isBC_weak {A B : Type} [CommRing A] [CommRing B] (h : DagFinite p (DaggerRing p A))
    (q : A →+* B) (hq : Function.Surjective q) :
    letI := q.toAlgebra
    letI := (DaggerRing.map p q).toAlgebra
    IsBC (unit p A) (unit p B) := by
  let := q.toAlgebra
  let := (DaggerRing.map p q).toAlgebra
  let W := DaggerRing p A
  let T := W ⊗[A] B
  let l := algebraMap W T
  let r : B →+* T := Algebra.TensorProduct.includeRight.toRingHom

  have sur : Function.Surjective l := Algebra.TensorProduct.includeLeft_surjective W W (R := A) hq
  have wc := (h.of_surjective l sur).wc
  let g := wc.lift r
  have gl : g.comp (DaggerRing.map p q) = l := by
    refine wc.hom_ext (fun x => ?_)
    rw [RingHom.comp_apply,DaggerRing.map_unit, show g _ = _ from wc.lift_unit _ _]
    change 1 ⊗ₜ[A] algebraMap A B x = algebraMap A W x ⊗ₜ[A] 1
    simpa only [Algebra.smul_def,mul_one] using
      (TensorProduct.smul_tmul (R := A) x (1:W) (1:B)).symm
  let j : B →ₛₗ[unit p A] DaggerRing p B :=
    { unit p B with
      map_smul' := fun a b => by
        change unit p B (q a * b) = DaggerRing.map p q (unit p A a) * unit p B b
        rw [map_mul,DaggerRing.map_unit] }
  have bc : IsBC (unit p A) r := IsBC.tensor ..
  have jl (x) : bc.lift j (l x) = DaggerRing.map p q x := by
    rw [show l x = x • r 1 by rw [Algebra.smul_def,map_one,mul_one],
      map_smul, bc.lift_apply]
    change _ * unit p B 1 = _
    rw [map_one,mul_one]
  refine (bc.iff_lift_bijective j).mpr ⟨Function.LeftInverse.injective (g := g) ?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := sur x
    rw [jl]
    exact RingHom.congr_fun gl _
  · intro y
    obtain ⟨x,rfl⟩ := DaggerRing.surjective_map p q hq y
    exact ⟨l x,jl x⟩

section Ambient

open Scaling.Kit

variable {B : k.Ambient} {X : Scheme.{0}} (f : X ⟶ B.space) [IsClosedImmersion f]

local notation "g" => f ≫ B.π1

omit [IsClosedImmersion f] in
lemma region_eq (s : Face k.ι) :
    region (g) s = f ⁻¹ᵁ B.region s :=
  SetLike.ext (fun x => (QC.Cech.mem_inter _).trans (QC.Cech.mem_inter B.chart (x := f x)).symm)

omit [IsClosedImmersion f] in
lemma inside (s : Face k.ι) : B.In ((region (g) s).ι ≫ f) s :=
  fun x => show x.val ∈ f ⁻¹ᵁ B.region s by rw [← region_eq]; exact x.prop

lemma inside_closed (s : Face k.ι) : IsClosedImmersion (inside f s).eval :=
  Ambient.closed_eval _ (region_eq f s) (inside f s)

lemma affine (s : Face k.ι) : IsAffineOpen (region (g) s.val) :=
  have := inside_closed f s
  isAffine_of_isAffineHom (inside f s).eval

lemma insideSpec (s : Face k.ι) : B.In ((affine f s).fromSpec ≫ f) s :=
  fun x => inside f s ((affine f s).isoSpec.inv x)

def q (s : Face k.ι) : k.R s →+* O (g) s :=
  Sp.pre (insideSpec f s).eval

lemma map_q (s : Face k.ι) :
    Sp.map (q f s) = (insideSpec f s).eval := Sp.map_pre _

lemma res_q (a : s ≤ t) :
    (res (g) (s := s.val) (u := t.val) a).comp (q f s) = (q f t).comp (k.r a) := by
  apply Function.LeftInverse.injective («g» := Sp.pre) Sp.pre_map
  rw [Sp.map_comp,Sp.map_comp,map_q,map_q]
  refine (insideSpec f s).nat (insideSpec f t) a _ ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ f) ((affine f s).map_fromSpec (affine f t) _)

omit [IsClosedImmersion f] in
private lemma surj_closed {R S : CommRingCat} (φ : R ⟶ S) [IsClosedImmersion (Spec.map φ)] :
    Function.Surjective φ.hom := by
  intro y
  obtain ⟨z,h⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).hom).2 y
  obtain ⟨x,rfl⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map φ)).2 z
  exact ⟨(Scheme.ΓSpecIso R).hom x,
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality φ).symm x).trans h⟩

lemma q_surjective (s : Face k.ι) : Function.Surjective (q f s) := by
  refine @surj_closed _ _ (CommRingCat.ofHom (q f s)) ?_
  change IsClosedImmersion (Sp.map (q f s))
  have e := (inside f s).nat (insideSpec f s) le_rfl (affine f s).isoSpec.inv
    (by rw [← Category.assoc]; rfl)
  rw [k.r_id,Sp.map_id,Category.comp_id] at e
  rw [map_q, ← e]
  have := inside_closed f s
  infer_instance

lemma basic_mem (s : Face k.ι) (x : X) (hx : x ∈ region (g) s) (i : k.ι) :
    x ∈ X.basicOpen (q f s (k.ratio s i)) ↔ x ∈ chart (g) i := by
  obtain ⟨y,rfl⟩ : x ∈ Set.range (affine f s).fromSpec := by
    rw [IsAffineOpen.range_fromSpec]
    exact hx
  have e := (insideSpec f s).ratio_unit i y
  rw [← map_q,Scheme.Hom.spCoord_def,Scheme.Hom.isUnit_rawMap,Sp.raw_unit_iff] at e
  change y ∈ (affine f s).fromSpec ⁻¹ᵁ X.basicOpen (q f s (k.ratio s i)) ↔ _
  rw [IsAffineOpen.fromSpec_preimage_basicOpen]
  exact e

lemma localization {i : k.ι} (a : k.Adds i s t) :
    letI := (res (g) (s := s.val) (u := t.val) a.le).toAlgebra
    IsLocalization.Away (q f s (k.ratio s i)) (O (g) t) := by
  apply (affine f s).isLocalization_of_eq_basicOpen _ (homOfLE (region_anti _ a.le))
  apply SetLike.ext; intro x
  by_cases hx : x ∈ region (g) s
  · rw [basic_mem f s x hx]
    have p := (QC.Cech.mem_inter _).mp hx
    exact (QC.Cech.mem_inter _).trans ⟨fun h => h i a.mem, fun h j b =>
      (a.extra _ b).elim (p j) (fun e => e ▸ h)⟩
  · exact iff_of_false (fun h => hx (region_anti _ a.le h))
      (fun h => hx (X.basicOpen_le _ h))

def chartMod : k.Mod where
  M s := O (g) s
  module_ s := (q f s).toModule
  res {s t} e :=
    letI := (q f s).toModule
    letI := (q f t).toModule
    { (res (g) (s := s.val) (u := t.val) e) with
      map_smul' := fun a b => by
        change res (g) _ (q f s a * b) = q f t (k.r e a) * _
        rw [map_mul, ← RingHom.comp_apply _ (q f s),res_q]
        rfl }
  id x := RingHom.congr_fun (res_id _ _) x
  comp e d x := RingHom.congr_fun (res_comp _ e d) x

lemma chartQC : (chartMod f).QC where
  clears {i s t} a y := by
    let := (res (g) (s := s.val) (u := t.val) a.le).toAlgebra
    have := localization f a
    let v : O (g) t := y
    obtain ⟨n,x,e⟩ := IsLocalization.Away.surj (q f s (k.ratio s i)) v
    refine ⟨n,x, ?_⟩
    change res (g) _ x = q f t (k.r _ (k.ratio s i) ^ n) * v
    rw [map_pow, ← RingHom.comp_apply, ← res_q]
    exact e.symm.trans (mul_comm _ _)
  detect {i s t} a x e := by
    let := (res (g) (s := s.val) (u := t.val) a.le).toAlgebra
    have := localization f a
    obtain ⟨n,h⟩ := IsLocalization.Away.exists_of_eq (q f s (k.ratio s i)) (S := O (g) t)
      (a := x) (b := 0) (by rw [map_zero]; exact e)
    exact ⟨n,show q f s (_ ^ n) * _ = 0 by rw [map_pow,h,mul_zero]⟩

def chartEnhanced (h : DagFinite p k.O) : Enhanced p (chartMod f) where
  M s := DaggerRing p (O (g) s)
  module_ s := (DaggerRing.map p (q f s)).toModule
  vert s := (unit p (O (g) s)).toAddMonoidHom
  bc s :=
    letI := (k.τ s).toAlgebra
    have : Algebra.FiniteType k.O (k.R s) := k.finiteType s
    isBC_weak (h.daggerRing_of_ft (k.R s)) (q f s) (q_surjective f s)
  res {s t} e :=
    letI := (DaggerRing.map p (q f s)).toModule
    letI := (DaggerRing.map p (q f t)).toModule
    { (DaggerRing.map p (res (g) (s := s.val) (u := t.val) e)) with
      map_smul' := fun a b => by
        change DaggerRing.map p (res (g) _) (DaggerRing.map p (q f s) a * b) =
          DaggerRing.map p (q f t) (DaggerRing.map p (k.r e) a) * _
        rw [map_mul, ← RingHom.comp_apply, ← DaggerRing.map_comp, res_q, DaggerRing.map_comp]
        rfl }
  res_vert {s t} e x := DaggerRing.map_unit p (res (g) (s := s.val) (u := t.val) e) x

lemma compare_proj [IsEmpty k.ν] (h : DagFinite p k.O) : Comparison p (g) :=
  comparison p (fun _ _ => affine f ⟨_,‹_›⟩)
    ((chartEnhanced f h).acyclic h (chartQC f))

end Ambient

lemma projective {R : Type} [CommRing R] {ι : Type} [LinearOrder ι] [Fintype ι]
    {X : Scheme.{0}} (π : X ⟶ Sp R) (g : X ⟶ PSpace ι)
    (h : IsClosedImmersion (prod.lift π g)) :
    Aff g ∧ ∀ p, DagFinite p R → Comparison p g := by
  let k : Kit := { ι := ι, ν := Empty, d := fun _ => 0, O := R }
  have : IsEmpty k.ν := inferInstanceAs (IsEmpty Empty)
  let B : k.Ambient := {
    space := k.P
    π := 𝟙 _
    coord := isEmptyElim
    reg := isEmptyElim
    universal := fun f _ _ => ⟨f,Category.comp_id _,isEmptyElim⟩
    hom_ext := fun e _ => (cancel_mono _).mp e }
  let f : X ⟶ B.space := prod.lift π g
  have : IsClosedImmersion f := h
  have e : f ≫ B.π1 = g := by
    change prod.lift π g ≫ 𝟙 _ ≫ prod.snd = g
    rw [Category.id_comp, prod.lift_snd]
  rw [← e]
  exact ⟨fun s hs => affine f ⟨s,hs⟩, fun _ => compare_proj f⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA
