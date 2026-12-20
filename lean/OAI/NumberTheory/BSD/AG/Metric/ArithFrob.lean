module

public import OAI.NumberTheory.BSD.AG.Metric.ArithFrobCore
public import OAI.NumberTheory.BSD.Dyad
public import OAI.NumberTheory.RankCircuits.EC.Atlas

/-!
## Frobenius permutation of dyadic labels

Reduction properties and independence from choices at good primes
are treated separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits RankCircuits.EC ShaFiniteness

lemma map_mem_dyad (f : Pt →+ Pt) {P : Pt} (h : P ∈ dyad) : f P ∈ dyad := by
  obtain ⟨n,hn⟩ := h
  rw [mem_grid] at hn
  refine ⟨n, ?_⟩
  rw [mem_grid, ← map_nsmul, hn, map_zero]

/-- Dyadic permutation induced by arithmetic Frobenius on the
ambient field. -/
def dyadFrob (E : Geo) {p : Nat.Primes} (e : Pad p) : Dyad ≃+ Dyad where
  toFun P := ⟨_, map_mem_dyad (E.auto (arithFrob e)).toAddMonoidHom P.2⟩
  invFun P := ⟨_, map_mem_dyad (E.auto (arithFrob e)).symm.toAddMonoidHom P.2⟩
  left_inv P := Subtype.ext ((E.auto _).symm_apply_apply P)
  right_inv P := Subtype.ext ((E.auto _).apply_symm_apply P)
  map_add' P Q := Subtype.ext (map_add (E.auto _) (P : Pt) (Q : Pt))

lemma coe_dyadFrob (E : Geo) {p : Nat.Primes} (e : Pad p) (P : Dyad) :
    (dyadFrob E e P : Pt) = E.auto (arithFrob e) P := rfl

end OAI.NumberTheory.BSD
