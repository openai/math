module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map
import OAI.NumberTheory.BirchSwinnertonDyer.Classes

/-!
# Finite group order clears positive cohomology

By contracting with every possible first vertex and summing.
Works with continuous cochains, no discreteness assumptions.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

open _root_.CategoryTheory CategoryTheory Simplex

local notation "ι" => ContinuousMonoidHom.id G

private lemma clear_amb [Fintype G]
    (M : CRep R G) (n : ℕ)
    (x : M.Amb ι (n+1)) (hx : M.ambD ι _ x = 0) :
    ∃ y, M.ambD ι n y = Nat.card G • x := by
  let f (g : G) (t : Fin (n+1) → G) := x.1 (Fin.cons g t)
  let y : C(Fin (n+1) → G, M) := ⟨fun t => ∑ g, f g t, by unfold f; fun_prop⟩
  have hy : y ∈ M.ambModule ι n := by
    intro t h
    change ∑ g, f g (fun i => t i * h) = M.ρ h⁻¹ (∑ g, f g t)
    rw [← Equiv.sum_comp (Equiv.mulRight h), map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold f
    rw [← x.equivariance]
    congr 1
    funext i
    cases i using Fin.cases <;> simp
  refine ⟨⟨y, hy⟩, ?_⟩
  ext t
  have step (g) : δ (f g) t = x.1 t := by
    have hz : δ x.1 (Fin.cons g t) = 0 := congrArg (fun z : M.Amb ι _ => z.1 _) hx
    rw [δ_cons, sub_eq_zero] at hz
    exact hz.symm
  calc
    _ = ∑ g, δ (f g) t := by
      change δ (fun t => ∑ g, f g t) t = _
      simp only [δ, Finset.smul_sum]
      rw [Finset.sum_comm]
    _ = Nat.card G • x.1 t := by simp [step, Nat.card_eq_fintype_card]
    _ = _ := rfl

open HomologicalComplex

lemma card_smul_H [Finite G] [IsTopologicalGroup G]
    (M : CRep R G) {i : ℤ} (hi : 0 < i) (x : M.H i) :
    Nat.card G • x = 0 := by
  obtain ⟨n, h⟩ : ∃ n : ℕ, i = ↑(n+1) := ⟨(i-1).toNat, by omega⟩
  subst i
  let e := (homologyMapIso M.homogeneousIso (↑(n+1))).toLinearEquiv
  apply e.injective
  rw [map_zero, map_nsmul]
  obtain ⟨f, hf, he⟩ := (M.ambient ι).exists_cls _ (e x)
  rw [← he, ← Nat.cast_smul_eq_nsmul R, ← CochainComplex.cls_smul,
    CochainComplex.cls_eq_zero_iff' _ _ (n:ℤ) (by simp), Nat.cast_smul_eq_nsmul, ambient_d]
  let := Fintype.ofFinite G
  apply M.clear_amb
  change (M.ambient ι).d (↑(n+1)) (↑(n+1+1)) f = 0 at hf
  rw [ambient_d] at hf
  exact hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
