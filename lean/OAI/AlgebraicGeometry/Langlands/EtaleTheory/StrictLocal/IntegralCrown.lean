module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictCrown
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Crown.CrownTools
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Integral morphisms over strict local rings -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open CategoryTheory NumberTheory.Langlands.AG Space Site Function IsLocalRing

variable {R : Type} [CommRing R] {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Spc}

public lemma integral_affine {f : X ⟶ spec R} (hf : IntegralMap f) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B),
      Algebra.IsIntegral R B ∧ ∃ i : X ≅ spec B, i.hom ≫ sp (algebraMap R B) = f := by
  obtain ⟨B,_,⟨i⟩⟩ := spec.aff (hf.affine.isAffine (.spec _))
  obtain ⟨r,e⟩ := spec.sp_surjective (i.hom ≫ f)
  let := r.toAlgebra
  refine ⟨B,_,r.toAlgebra,?_,i.symm, ?_⟩
  · rw [← algebraMap_isIntegral_iff]
    apply (integralMap_spec (ofRingMap (A := aff R) (B := aff B) r)).mp
    rw [← sp_eq_ofRingMap, e]
    exact IntegralMap.comp (.of_isIso _) hf
  · change i.inv ≫ sp r = f
    rw [e,i.inv_hom_id_assoc]

omit [IsAlgClosed K] in
private lemma maximal {B : Type} [CommRing B] [Algebra K B] [Algebra.IsIntegral K B]
    (P : Ideal B) [P.IsPrime] : P.IsMaximal := by
  rw [max_iff (R := K), Ideal.map_le_iff_le_comap]
  rw [show maximalIdeal K = ⊥ from congrArg PrimeSpectrum.asIdeal (Subsingleton.elim (closedPoint K) ⊥)]
  exact bot_le

public lemma geometric_crown [Concrete] [AffineLimitLaw] {g : X ⟶ spec K}
    (hg : IntegralMap g) : etale.Crown (X := X) Set.univ := by
  obtain ⟨B,_,_,_,i,e⟩ := integral_affine hg
  have := field K
  have h := (crown K).iso i
  have eq : closedPts B = Set.univ := Set.eq_univ_of_forall fun x => maximal (K := K) _
  rw [eq] at h; exact h

private lemma affine_sections {B : Type} [CommRing B] [Algebra K B] [Algebra.IsIntegral K B]
    (t : (spec K).Pt) (x : (spec B).Pt) :
    ∃! a, a ≫ sp (algebraMap K B) = 𝟙 _ ∧ ptMap a t = x := by
  let P := (ptSpec (aff B) x).asIdeal
  have := maximal (K := K) P
  let := Ideal.Quotient.field P
  let e : B ⧸ P →ₐ[K] K := IsAlgClosed.lift
  let z := (e.comp (Ideal.Quotient.mkₐ K P)).toRingHom
  have ker : RingHom.ker z = P := by
    ext b
    change e.toRingHom (Ideal.Quotient.mk P b) = 0 ↔ _
    rw [← map_zero e.toRingHom,e.injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem]
  have comp : z.comp (algebraMap K B) = RingHom.id K := RingHom.ext (AlgHom.commutes _)
  refine ⟨sp z, ⟨by rw [← sp_comp,comp,sp_id],
    (ptSpec _).injective (PrimeSpectrum.ext ((ker_sp z t).trans ker))⟩, ?_⟩
  rintro a ⟨h,hx⟩
  obtain ⟨w,rfl⟩ := spec.sp_surjective a
  have := field K
  refine congrArg sp (field_hom_unique (RingHom.id K) w z ?_ comp ?_)
  · exact spec.sp_injective (by rw [sp_comp,h,sp_id])
  · rw [ker, ← ker_sp w t,hx]

public lemma geometric_sections {g : X ⟶ spec K}
    (hg : IntegralMap g) (t : (spec K).Pt) (x : X.Pt) :
    ∃! a, a ≫ g = 𝟙 _ ∧ ptMap a t = x := by
  obtain ⟨B,_,_,_,i,rfl⟩ := integral_affine hg
  obtain ⟨a,⟨ha,e⟩,uniq⟩ := affine_sections t (ptMap i.hom x)
  refine ⟨a ≫ i.inv, ⟨by rw [Category.assoc,i.inv_hom_id_assoc,ha], ?_⟩, ?_⟩
  · rw [ptMap_comp,e,← ptMap_comp,i.hom_inv_id,ptMap_id]
  · rintro b ⟨hb,he⟩
    rw [← uniq (b ≫ i.hom) ⟨hb, by rw [ptMap_comp,he]⟩,
      Category.assoc, i.hom_inv_id, Category.comp_id]

public lemma integral_compare [IsLocalRing R] [StrictLocal R]
    [Concrete] [AffineLimitLaw]
    (z : R →+* K) [IsLocalHom z]
    {f : X ⟶ spec R} (hf : IntegralMap f)
    {v : Y ⟶ X} {g : Y ⟶ spec K} (sq : IsPullback v g f (sp z))
    (A : Sh etale X) (n) :
    Bijective (A.pullH v n) := by
  obtain ⟨B,_,_,_,i,rfl⟩ := integral_affine hf
  have sq' : IsPullback (v ≫ i.hom) g (sp (algebraMap R B)) (sp z) :=
    sq.of_iso (Iso.refl _) i (Iso.refl _) (Iso.refl _) rfl rfl rfl rfl
  apply ((crown R).iso i).compare_H A (geometric_crown (hf.base sq))
  have b := bij_closedFiber z sq'
  refine ⟨fun y hy => ?_, fun y hy t ht e => ?_, fun x hx => ?_⟩
  · change ptMap i.hom (ptMap v y) ∈ closedPts B
    exact ptMap_comp v i.hom y ▸ b.mapsTo hy
  · exact b.injOn hy ht (by rw [ptMap_comp,ptMap_comp,e])
  · obtain ⟨y,hy,e⟩ := b.surjOn hx
    rw [ptMap_comp] at e
    exact ⟨y,hy,(ptHomeo i).injective e⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal
