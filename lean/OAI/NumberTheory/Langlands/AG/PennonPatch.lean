module

public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import OAI.NumberTheory.Langlands.AG.SpacePatch
public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Closedness via specialization over perfect local domains
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

open IsLocalRing
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

private lemma valuation_perfect (A : CommAlgCat.{0} k) [IsDomain A] [ValuationRing A]
    [IsAlgClosed (FractionRing A)] :
    PerfectRing A p := by
  have := ZeroCast.charP (R := A) p
  apply PerfectRing.ofSurjective
  intro x
  have pos : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨u,e⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap A (FractionRing A) x) pos
  obtain ⟨y,rfl⟩ : ∃ y, algebraMap A (FractionRing A) y = u := by
    rcases (ValuationRing.iff_isInteger_or_isInteger A (FractionRing A)).mp inferInstance u
      with h | ⟨b,h⟩
    · exact h
    by_cases hu : u = 0
    · exact ⟨0, by rw [map_zero,hu]⟩
    refine ⟨x*b^(p-1),?_⟩
    rw [map_mul,map_pow,← e,h,inv_pow,← div_eq_mul_inv]
    exact (div_eq_iff (pow_ne_zero _ hu)).mpr
      (by rw [← pow_succ',Nat.sub_add_cancel pos])
  exact ⟨y,IsFractionRing.injective A (FractionRing A) ((map_pow _ y p).trans e)⟩

lemma closed_of_perfect_local {s : Set X.Pt}
    (patch : ∀ ⦃A⦄ (x : X A), PatchClosed (point x ⁻¹' s))
    (localize : ∀ ⦃A : CommAlgCat.{0} k⦄ [IsDomain A] [IsLocalRing A] [PerfectRing A p]
      (x : X A), point x ⊥ ∈ s → point x (closedPoint _) ∈ s) :
    IsClosed s := by
  refine (pt_isClosed _).mpr fun {A} x => (patch x).closed_of_stable ?_
  intro v w h hw
  obtain ⟨V,_,_,_,φ,e,d⟩ := exists_valuation (h.map (ptSpec A).symm.continuous)
  have := valuation_perfect p V
  have t := localize (X.map φ x)
  erw [point_map,← ptSpec_point,e,point_map,← ptSpec_point,d,
    (ptSpec A).apply_symm_apply,(ptSpec A).apply_symm_apply] at t
  exact t hw

end OAI.NumberTheory.Langlands.AG
