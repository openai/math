module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictNeighborhood
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Crown
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.ClosedFiber
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Profinite crowns over strict local rings -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open CategoryTheory NumberTheory.Langlands.AG Space IsLocalRing Site

variable (R : Type) [CommRing R] [IsLocalRing R] [StrictLocal R]
    {B : Type} [CommRing B] [Algebra R B] [Algebra.IsIntegral R B]

private abbrev ideal (x : (spec B).Pt) := (ptSpec (aff B) x).asIdeal

include R

private lemma cut {x : (spec B).Pt} (hx : x ∈ closedPts B)
    {s : B} (hs : s ∉ ideal x) :
    ∃ V, IsClopen V ∧ x ∈ V ∧ ∀ y ∈ V, s ∉ ideal y := by
  obtain ⟨e,he,⟨t,h⟩,h'⟩ := clopen_cut R s
  refine ⟨{y | e ∉ ideal y}, ?_, mt (h' _ hx).mpr hs, ?_⟩
  · exact (PrimeSpectrum.isClopen_basicOpen_of_mul_add e (1-e)
      (by rw [mul_sub,mul_one,he,sub_self]) (by simp)).preimage (ptSpec (aff B)).continuous
  · intro y hy hs
    exact hy (show e ∈ ideal y by rw [h]; exact Ideal.mul_mem_right _ _ hs)

public lemma crown [Concrete] [AffineLimitLaw] : etale.Crown (closedPts B) where
  compact := by
    let I := Ideal.map (algebraMap R B) (maximalIdeal R)
    have e : closedPts B = ptSpec (aff B) ⁻¹' PrimeSpectrum.zeroLocus I :=
      Set.ext fun _ => max_iff _
    rw [e]
    have : CompactSpace (Spec (aff B)).Pt := (ptSpec _).symm.compactSpace
    exact ((PrimeSpectrum.isClosed_zeroLocus _).preimage
      (ptSpec (aff B)).continuous).isCompact
  detect V ho sub x := by
    let E := ptSpec (aff B)
    obtain ⟨P,hP,le⟩ := Ideal.exists_le_maximal _ (E x).isPrime.ne_top
    have h := ((PrimeSpectrum.le_iff_specializes (E x) ⟨P,hP.isPrime⟩).mp le).map
      E.symm.continuous
    rw [E.symm_apply_apply] at h
    exact h.mem_open ho (sub (by
      change (E (E.symm _)).asIdeal.IsMaximal
      rw [E.apply_symm_apply]; exact hP))
  sep {x y} hx hy e := by
    have h : ¬ ideal y ≤ ideal x := by
      intro le
      exact e ((ptSpec _).injective (PrimeSpectrum.ext
        (Ideal.IsMaximal.eq_of_le hy (PrimeSpectrum.isPrime _).ne_top le).symm))
    obtain ⟨s,hy,hx'⟩ := SetLike.not_le_iff_exists.mp h
    obtain ⟨V,hV,m,n⟩ := cut R hx hx'
    exact ⟨V,hV,m,fun hm => n y hm hy⟩
  refine {U u} hu := by
    rintro ⟨K,t⟩ hx
    change GeoFld at K
    let p : etale.Pt (spec B) := ⟨K,t ≫ u⟩
    obtain ⟨z,ez⟩ := spec.sp_surjective (S := K) p.x
    have ker : ideal p.loc = RingHom.ker z := by
      rw [Pt.loc_eq p ((ptSpec (aff K)).symm ⊥), ← ez]
      exact ker_sp z _
    have hm : (RingHom.ker z).IsMaximal := by rw [← ker]; exact hx
    have := loc_strict R (RingHom.ker z) (Localization.AtPrime (RingHom.ker z))
    obtain ⟨i,g,a,hg,ha⟩ := through_open z (Concrete.et hu) t ez.symm
    have hs : i.x ∉ ideal p.loc := by rw [ker]; exact i.mem
    obtain ⟨V,hV,m,n⟩ := cut R hx hs
    let v := (spec B).onSet V
    obtain ⟨h,hh⟩ := (Localize.openImm i).exists_lift v.ι (by
      rw [range_ptMap_onSet]
      exact fun x hx => (Localize.range i _).mpr (n x hx))
    obtain ⟨q,hq⟩ := (openImm_onSet hV.2).exists_lift p.x (by
      rw [range_ptMap_onSet]
      rintro _ ⟨x,rfl⟩; rwa [← Pt.loc_eq])
    refine ⟨V,hV,h ≫ g,⟨K,q⟩,by rw [Category.assoc,hg,hh], ?_⟩
    have := (Localize.openImm i).mono
    have qa : q ≫ h = a := by
      rw [← cancel_mono (Localize.b i), Category.assoc, hh, hq, ← hg, ← Category.assoc, ha]
    exact congrArg (Site.Pt.mk (S := etale) K) ((congrArg (· ≫ g) qa).trans ha)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal
