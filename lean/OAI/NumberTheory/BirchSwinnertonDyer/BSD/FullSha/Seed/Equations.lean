module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Geo.Coefficients
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Presents

/-!
# Homogeneous equations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


namespace Seed

open AlgebraicGeometry CategoryTheory Geo MvPolynomial

variable (X : Surface)


private lemma raw_equations :
    ∃ s : Finset (MvPolynomial X.I X.K), ∀ v : X.I → Qbar, v ≠ 0 →
      ((∀ p ∈ s, ev v p = 0) ↔ ∃ x, X.Coords x v) := by
  obtain ⟨E,h⟩ := (LineBundle.Generated.presents_iff X.gen).mpr X.closed
  obtain ⟨s,_,hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp
    (IsNoetherian.noetherian (Ideal.span E))
  refine ⟨s,fun v hv => ?_⟩
  have H : (∀ p ∈ s, ev v p = 0) ↔ ∀ p ∈ E, ev v p = 0 := by
    simpa only [Submodule.span_le,Set.subset_def,SetLike.mem_coe,RingHom.mem_ker] using
      iff_of_eq (congrArg (· ≤ RingHom.ker (ev v)) hs.symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have span : Ideal.span (Set.range v) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self _))
      (isUnit_iff_ne_zero.mpr hi)
  have c := PS.Point.coords_mkPts v span
  refine H.trans ((h.mem_range (f:=algebraMap X.K Qbar) c).symm.trans ?_)
  change (∃ x, X.image x = _) ↔ _
  exact exists_congr fun x => ⟨fun e => by unfold Surface.Coords; rw [e]; exact c,
    fun h => h.unique c⟩


lemma equations_impl : Nonempty (Equations X) := by
  obtain ⟨s,h⟩ := raw_equations X
  obtain ⟨d,hd,g⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr fun j : X.I × s =>
    homogen j.1 j.2.val)).exists
  choose p hp e using g
  obtain ⟨a,ha,sm⟩ := clear_scale _ (Set.finite_range p)
  refine ⟨⟨d,hd,_,Set.finite_range (scale a ∘ p),?_,?_,?_,?_⟩⟩
  · rintro _ ⟨_,rfl⟩
    exact scale_hom _ (hp _)
  · rintro _ ⟨_,rfl⟩
    exact scale_based _ _
  · rintro _ ⟨_,rfl⟩
    exact sm _ (Set.mem_range_self _)
  intro v hv
  simp only [Set.forall_mem_range, Function.comp_apply,scale_eval,mul_eq_zero,ha,false_or]

  change (∀ i, ev v (p i) = 0) ↔ _
  simp_rw [e]
  have b (i) (hi : v i ≠ 0) : (v i)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero hi) hv
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at hi
    obtain ⟨x,hx⟩ := (h _ (b i hi)).mp (fun p hp =>
      (mul_eq_zero.mp (hz (i,⟨p,hp⟩))).resolve_left (pow_ne_zero _ hi))
    have c := hx.smul hi
    rw [smul_inv_smul₀ hi] at c
    exact ⟨x,c⟩
  · rintro ⟨x,hx⟩ j
    by_cases hv : v j.1 = 0
    · rw [hv,zero_pow hd.ne',zero_mul]
    · rw [(h _ (b _ hv)).mpr ⟨_,hx.smul (inv_ne_zero hv)⟩ _ j.2.property, mul_zero]

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
