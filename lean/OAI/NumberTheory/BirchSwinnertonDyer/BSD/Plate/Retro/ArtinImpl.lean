module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Moving

/-!
# Construction of Artin neighborhoods
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

open Sch _root_.Topology Topology Polynomial

namespace BSD.Plate.Retro

private lemma via_range {A B C' : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C'] (h : ArtinSpace B) {i : A → C'} {j : B → C'}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (e : Set.range i = Set.range j) :
    ArtinSpace A :=
  h.of_homeomorph (hi.toHomeomorph.trans ((Homeomorph.setCongr e).trans hj.toHomeomorph.symm))

variable {R S : Type} [CommRing R] [CommRing S] {k : Type} [Field k]

lemma loc_change {a : k →+* R} {b : k →+* S}
    (e : R ≃+* S) (he : e.toRingHom.comp a = b)
    (σ : k →+* ℂ) (d : R)
    (h : ArtinSpace ((loc b (e d)).pt σ)) :
    ArtinSpace ((loc a d).pt σ) := by
  obtain ⟨i,s⟩ := emb_specMap_equiv e he σ
  apply via_range h (emb_locProj a d σ).isEmbedding
    (i.isEmbedding.comp (emb_locProj b (e d) σ).isEmbedding)
  rw [Set.range_comp]
  ext x
  obtain ⟨y,rfl⟩ := s x
  simp only [Set.mem_image, i.injective.eq_iff, exists_eq_right, range_locProj]
  rfl

lemma loc_plane {a : k →+* R} {d : R} {σ : k →+* ℂ}
    (h : ArtinSpace ((loc a d).pt σ)) {f P : R[X]}
    (hm : P.Monic) (hs : (P.map (algebraMap R (Localization.Away d))).Separable)
    (hp : ∀ x : R[X] →+* ℂ, IsUnit (x f) ↔ IsUnit (x P)) :
    ArtinSpace ((loc (C.comp a) (f * C d)).pt σ) := by
  let i := algebraMap R (Localization.Away d)
  let b := i.comp a
  let Q := P.map i
  let p := (rootProj b Q).app σ
  let z := rootCoord b Q σ
  have := isSeparated_spec_hom b
  have D : ArtinSpace (Moving.domain p z) :=
    Moving.artin h ((rootProj_cover _ _ (hm.map i) hs).top σ)
      (continuous_rootCoord b Q σ) (fun _ _ => root_ext b Q σ)
  let g := (locProj a d).app σ
  let j := (polyHomeo a σ).symm ∘ Prod.map g id
  have hj : IsEmbedding j := (polyHomeo a σ).symm.isEmbedding.comp
    ((emb_locProj a d σ).isEmbedding.prodMap .id)
  have mem (y : (loc a d).pt σ) (t : ℂ) :
      (y,t) ∈ Moving.domain p z ↔ IsUnit ((j (y,t)).1 f) := by
    rw [hp]
    change (¬∃ x, (rootProj b Q).app σ x = y ∧ rootCoord b Q σ x = t) ↔ _
    erw [root_exists]
    rw [eval_map,eval₂_map,isUnit_iff_ne_zero]
    rfl
  apply via_range D (emb_locProj _ _ _).isEmbedding (hj.comp .subtypeVal)
  ext x
  rw [range_locProj,map_mul,IsUnit.mul_iff]
  change _ ∧ IsUnit (((polyHomeo a σ) x).1.1 d) ↔ _
  rw [← range_locProj a d]
  constructor
  · rintro ⟨hx,y,e⟩
    let t := ((polyHomeo a σ) x).2
    have eq : j (y,t) = x :=
      (polyHomeo a σ).symm_apply_eq.mpr (Prod.ext e rfl)
    exact ⟨⟨_,(mem y t).mpr (by rw [eq]; exact hx)⟩,eq⟩
  · rintro ⟨⟨⟨y,t⟩,hy⟩,rfl⟩
    exact ⟨(mem y t).mp hy,y,
      congrArg Prod.fst ((polyHomeo a σ).apply_symm_apply (g y,t)).symm⟩

variable [CharZero k]

/-- Refine a basic open through the origin, with Artin type uniformly in σ. -/
theorem artin_base (n : ℕ) (c : MvPolynomial (Fin n) k)
    (hc : MvPolynomial.eval 0 c ≠ 0) :
    ∃ d, c ∣ d ∧ MvPolynomial.eval 0 d ≠ 0 ∧
      ∀ σ : k →+* ℂ, ArtinSpace ((base d).pt σ) := by
  induction n with
  | zero =>
    refine ⟨c,dvd_refl _,hc,fun σ => ?_⟩
    have := (emb_baseCoord c σ).injective.subsingleton
    exact .point
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    have ec (r) : e (MvPolynomial.C r) = C (MvPolynomial.C r) :=
      (MvPolynomial.finSuccEquiv k n).commutes r
    have e0 (g) : atPair 0 0 (e g) = MvPolynomial.eval 0 g := by
      suffices (atPair 0 0).comp e.toRingHom = MvPolynomial.eval 0 from DFunLike.congr_fun this g
      apply MvPolynomial.ringHom_ext
      · intro r
        change atPair 0 0 (e _) = _
        rw [ec]; simp [atPair]
      · intro i
        cases i using Fin.cases <;> simp [e,atPair,MvPolynomial.finSuccEquiv_X_succ,
          MvPolynomial.finSuccEquiv_X_zero]
    obtain ⟨F,h,hf⟩ := shearInput_of_away (e c) ((e0 c).symm ▸ hc)
    obtain ⟨v,P,t,ha,hm,ht,hg⟩ := h.exists_good
    obtain ⟨d,hd,hd0,hdA⟩ := ih t ht
    let E := e.trans (shear 0 0 v)
    have hw : E.toRingHom.comp MvPolynomial.C = C.comp MvPolynomial.C :=
      DFunLike.ext _ _ fun r => by
        change shear 0 0 v (e _) = _
        rw [ec,shear_C]
        rfl
    refine ⟨c * E.symm (C d),dvd_mul_right _ _,?_,fun σ => ?_⟩
    · rw [map_mul]
      apply mul_ne_zero hc
      have E0 (g) : atPair 0 0 (E g) = MvPolynomial.eval 0 g :=
        (shear_atPair _ _ v (e g)).trans (e0 g)
      rw [← E0,E.apply_symm_apply]
      simpa [atPair] using hd0
    · apply loc_change E hw
      rw [map_mul,E.apply_symm_apply]
      refine loc_plane (hdA σ) hm ?_ (fun x =>
        (hf (x.comp (shear 0 0 v).toRingHom)).trans (ha.map x).isUnit_iff)
      exact (hg _ (isUnit_of_dvd_unit (map_dvd _ hd)
        (IsLocalization.Away.algebraMap_isUnit d))).1

theorem exists_artin [IsAlgClosed k]
    (Z : Sch k) [Smooth Z.scheme.hom] (x : Z.scheme.left) :
    ∃ (Y : Sch k) (j : Y ⟶ Z), IsOpenImmersion j.scheme.left ∧
      x ∈ Set.range j.scheme.left ∧ IsAffine Y.scheme.left ∧
      ∀ σ : k →+* ℂ, ArtinSpace (Y.pt σ) := by
  have := LocallyOfFiniteType.jacobsonSpace Z.scheme.hom
  have h : (closure ({x} : Set Z.scheme.left) ∩ closedPoints Z.scheme.left).Nonempty := by
    rw [← closure_nonempty_iff, closure_inter_closedPoints isClosed_closure, closure_nonempty_iff]
    exact Set.singleton_nonempty _
  rw [← range_support] at h
  obtain ⟨_,hx,y,rfl⟩ := h
  obtain ⟨n,c,hc,proj⟩ := project y
  obtain ⟨d,dvd,hd,art⟩ := artin_base n c hc
  obtain ⟨u,p,hy,hp⟩ := proj d dvd hd
  have : IsSeparated (base d).scheme.hom := isSeparated_spec_hom _
  refine ⟨_,u.hom,inferInstance,?_,affine_spec u.a,
    fun σ => .finite _ (hp.top σ) (art σ)⟩
  rw [u.range_hom]
  obtain ⟨_,hm,rfl⟩ := mem_closure_iff.mp hx _ u.opens.2 ((u.contains_iff y).mp hy)
  exact hm

end BSD.Plate.Retro

end OAI.NumberTheory.BirchSwinnertonDyer
