module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocalization
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSplit
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

/-! # Closed probes over a strict local ring -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open CategoryTheory Site NumberTheory.Langlands.AG Space IsLocalRing

variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K]

lemma split_point [StrictLocal R] [Concrete] [IsAlgClosed K] (p : R →+* K) [IsLocalHom p] :
    (⟨GeoFld.of K, sp p⟩ : etale.Pt (spec R)).Split :=
  fun N => split p (Concrete.et N.chart) N.t N.w

lemma local_iff [IsAlgClosed K] (p : R →+* K) :
    IsLocalHom p ↔
      ptSpec (.of ℤ R) (⟨GeoFld.of K, sp p⟩ : etale.Pt (spec R)).loc = closedPoint R := by
  rw [Pt.loc_eq _ ((ptSpec (.of ℤ K)).symm (closedPoint K))]
  change _ ↔ ptSpec _ (ptMap (Spec.map _) _) = _
  rw [ptSpec_ptMap, Homeomorph.apply_symm_apply]
  change _ ↔ PrimeSpectrum.comap p (closedPoint K) = closedPoint R
  constructor
  · intro; exact comap_closedPoint p
  · exact fun h => ((local_hom_TFAE p).out 1 5).mpr (congrArg PrimeSpectrum.asIdeal h)

lemma split_closed [StrictLocal R] [Concrete] (q : etale.Pt (spec R))
    (h : ptSpec (.of ℤ R) q.loc = closedPoint R) :
    q.Split := by
  obtain ⟨F, f⟩ := q
  change GeoFld at F
  obtain ⟨p, rfl⟩ := spec.sp_surjective (show spec F ⟶ spec R from f)
  have := (local_iff p).mpr h
  exact split_point p

lemma exists_split [StrictLocal R] [Concrete] :
    ∃ q : etale.Pt (spec R), q.Split := by
  obtain ⟨q, h⟩ := etale.loc_surjective (spec R)
    ((ptSpec (.of ℤ R)).symm (closedPoint R))
  exact ⟨q, split_closed q (by rw [h, Homeomorph.apply_symm_apply])⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal
