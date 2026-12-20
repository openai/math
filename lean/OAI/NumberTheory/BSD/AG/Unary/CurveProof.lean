module
public import OAI.NumberTheory.BSD.AG.Unary.CurveDefs
public import OAI.NumberTheory.BSD.AG.Curve.Monomial
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI

/-!
# Proof of unary comparison on curves

In monomial bases the map is just extension of coefficients.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG.Curve
open RankCircuits RankCircuits.EC ShaFiniteness Module

variable [CoordAPI] [PtAPI]
variable (E : Geo) (A : Type) [CommRing A] [Algebra A ℂ]

private theorem coords (P) :
    Z E (ofPt E P) = sigmaS P ∧ X E (ofPt E P) = xS E P ∧ Y E (ofPt E P) = yS E P := by
  rcases eq_or_ne P 0 with rfl | h
  · simp [sigmaS, xS, yS]
  simpa [sigmaS, xS, yS, h] using coords_ofPt E h

public theorem toSF_monOver {n} (i : Weight n) :
    toSF E A (monOver E (Spec A) n i) = (basisS E n i).val := by
  funext P
  obtain ⟨h1,h2,h3⟩ := coords E P
  rw [toSF_apply, monOver_apply, mon_apply, h1, h2, h3, basisS_apply]
  rfl

variable [MonomialAPI] [Smooth E A] {n : ℕ}

public theorem toSF_expansion (c : Weight n → A) :
    toSF E A ((monBasis E A n).equivFun.symm c).val =
      ((basisS E n).equivFun.symm (fun i => algebraMap A ℂ (c i))).val := by
  rw [Basis.equivFun_symm_apply, monBasis_sum, Basis.equivFun_symm_apply,
    Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, toSF_monOver, Submodule.coe_smul_of_tower, algebraMap_smul]

private theorem expansion (s : (n • θOver E (Spec A)).Γ) :
    toSF E A s.val =
      ((basisS E n).equivFun.symm
        (fun i => algebraMap A ℂ ((monBasis E A n).equivFun s i))).val := by
  rw [← toSF_expansion, LinearEquiv.symm_apply_apply]

private theorem range_iff (f : Sects E 1 n) :
    (∃ s, (n • θOver E (Spec A)).Section s ∧ toSF E A s = f.val) ↔
      ∀ i, ∃ a, algebraMap A ℂ a = (basisS E n).repr f i := by
  constructor
  · rintro ⟨s,hs,h⟩ i
    have h' := Subtype.ext ((expansion E A ⟨s,hs⟩).symm.trans h)
    exact ⟨_, congrFun ((basisS E n).equivFun.symm_apply_eq.mp h') i⟩
  · intro h
    choose c hc using h
    refine ⟨_, ((monBasis E A n).equivFun.symm c).property, ?_⟩
    rw [toSF_expansion]
    exact congrArg Subtype.val ((basisS E n).equivFun.symm_apply_eq.mpr (funext hc))

public theorem toSFAPI : ToSFAPI where
  toSF_Z E _ := funext fun P => (coords E P).1
  toSF_X E _ := funext fun P => (coords E P).2.1
  toSF_Y E _ := funext fun P => (coords E P).2.2
  sect_spec {E A _ _ _ _ s} hs := by
    simp only [show toSF E A s = _ from expansion E A ⟨s,hs⟩]
    exact Subtype.property _
  inj {E A _ _ _} ha {n s t} hs ht h := by
    have e := (expansion E A ⟨s,hs⟩).symm.trans (h.trans (expansion E A ⟨t,ht⟩))
    have e' := (basisS E n).equivFun.symm.injective (Subtype.ext e)
    exact congrArg Subtype.val ((monBasis E A n).equivFun.injective (funext (fun i =>
      ha (congrFun e' i))))
  complex {E n f} hf := (range_iff E ℂ ⟨f,hf⟩).mpr (fun _ => ⟨_,rfl⟩)
  cov {E} F {n f} hf := by
    lift f to Sects E 1 n using hf
    rw [basisS_covariant_iff, range_iff]
    exact forall_congr' fun i =>
      ⟨fun h => ⟨⟨_,h⟩, rfl⟩, fun ⟨a,ha⟩ => ha ▸ a.property⟩

end OAI.NumberTheory.BSD.AG.Curve
