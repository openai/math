module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Descent
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Fixed
import Mathlib.RingTheory.Valuation.Integral

/-! # Trapping orbits -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

variable {L M : Type} [Field L] [Field M] [Algebra L M] [CharZero L] [IsAlgClosed M]

open Polynomial


variable {I : Type} [Fintype I]

omit [IsAlgClosed M] in
private lemma coeff_criterion (x : I → M) (v : ValuationSubring M) :
    (∀ n, (∏ i, (X - C (x i))).coeff n ∈ v.toSubring) ↔ (∀ i, x i ∈ v.toSubring) := by
  constructor
  · intro h i
    let R := v.valuation.integer
    obtain ⟨F,e⟩ := (lifts_iff_coeff_lifts (f := algebraMap R M)
      (∏ i, (X - C (x i)))).mpr (fun n => ⟨⟨_,v_le.mp (h n)⟩,rfl⟩)
    change F.map (algebraMap R M) = _ at e
    rw [v_le, ← (Valuation.integer.integers _).isIntegral_iff_v_le_one]
    refine ⟨F,monic_of_injective (f := algebraMap R M) Subtype.val_injective ?_,?_⟩
    · rw [e]; exact monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    · rw [← eval_map,e,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  · intro h n
    let y (i) : v.toSubring := ⟨_,h i⟩
    have e : (∏ i, (X - C (y i))).map v.toSubring.subtype = ∏ i, (X - C (x i)) := by
      simp [Polynomial.map_prod, y]
    rw [← e,coeff_map]
    exact Subtype.property _

lemma witnesses (L : Type) [Field L] [Algebra L M] [CharZero L] (x : I → M)
    (h : ∀ g : Gal(M/L), ∃ e : Equiv.Perm I, ∀ i, g (x i) = x (e i)) :
    ∃ s : Set L, s.Finite ∧ ∀ v : ValuationSubring M,
      (s ⊆ v.comap (algebraMap L M) ↔ ∀ i, x i ∈ v.toSubring) := by
  let F := ∏ i, (X - C (x i))
  have r (n) : F.coeff n ∈ Set.range (algebraMap L M) := by
    apply fixed
    intro g
    obtain ⟨e,he⟩ := h g
    have eq : F.map (g : M →+* M) = F := by
      change ∀ i, (g : M →+* M) (x i) = _ at he
      simp only [F,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,he]
      exact Equiv.prod_comp e (fun i => X - C (x i))
    exact (coeff_map ..).symm.trans (congrArg (coeff · n) eq)
  choose c hc using r
  refine ⟨c '' F.support, (Finset.finite_toSet _).image _, fun v => ?_⟩
  rw [← coeff_criterion]
  constructor
  · intro m n
    by_cases k : F.coeff n = 0
    · exact k.symm ▸ v.toSubring.zero_mem
    rw [show _ = _ from (hc n).symm]
    exact m ⟨_,mem_support_iff.mpr k,rfl⟩
  · rintro m _ ⟨n,_,rfl⟩
    change algebraMap L M (c n) ∈ v
    rw [hc]; exact m n

lemma trappable {S : Subring L} {A : Deck M}
    (k : A.Covers (S.map (algebraMap L M))) (x : A.I → I → M)
    (patch : ∀ j, A j = adj (S.map (algebraMap L M)) (Set.range (x j)))
    (h : ∀ j (g : Gal(M/L)), ∃ e : Equiv.Perm I, ∀ i, g (x j i) = x j (e i)) :
    Trappable (algebraMap L M) S A := by
  intro v m
  obtain ⟨u,rfl⟩ := prolong (algebraMap L M) v
  obtain ⟨j,g⟩ := k.hit _ (Subring.map_le_iff_le_comap.mpr m)
  rw [patch] at g
  obtain ⟨s,f,e⟩ := witnesses L _ (h j)
  refine ⟨adj S s, adj_le m ((e u).mpr (fun i => g (adj_gens ⟨_,rfl⟩))),
    ⟨_,f,rfl⟩, j, fun w l => ?_⟩
  rw [patch]
  refine adj_le (Subring.map_le_iff_le_comap.mpr (adj_base.trans l)) ?_
  rintro _ ⟨i,rfl⟩
  exact (e w).mp (fun _ hx => l (adj_gens hx)) i

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
