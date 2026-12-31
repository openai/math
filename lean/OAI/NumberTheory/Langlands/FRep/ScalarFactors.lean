module

public import OAI.NumberTheory.Langlands.FRep.FRepFactors
public import OAI.NumberTheory.Langlands.FRep.ScalarClassSimple
public import OAI.NumberTheory.Langlands.ScalarRestrict
import OAI.NumberTheory.Langlands.FRep.RestrictSplit
import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FRep.ScalarHom
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-!
# Composition factors and semisimplification under scalar change

Semisimplification commutes with extension of scalars from a perfect field, or
with restriction of scalars. We give formulas for the factor multisets, notably
if extending from an algebraically closed field. In that case this also gives
descent of simple subquotients.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type*} [Field k] [Field l] [Group G]
  (σ : k →+* l)
  (X Y : FRep k G)

theorem factors_map_eq_bind :
    (X.map σ).factors = X.factors.bind fun i => (i.out.map σ).factors :=
  X.factors_map_of_exact _ (SES.map σ)

variable (l) in
theorem factors_baseChange_eq_bind [Algebra k l] :
    (X.baseChange l).factors = X.factors.bind fun i => (i.out.baseChange l).factors :=
  X.factors_map_of_exact _ (SES.baseChange l)

theorem factors_map [IsAlgClosed k] :
    (X.map σ).factors = X.factors.map (Irr.map σ) := by
  rw [factors_map_eq_bind, ← Multiset.bind_singleton]
  refine Multiset.bind_congr fun i _ => ?_
  rw [← Class.factors_cl, cl_map, i.cl_out, ← Irr.val_map, Class.factors_irr]

variable (l) in
theorem factors_baseChange [IsAlgClosed k] [Algebra k l] :
    (X.baseChange l).factors = X.factors.map (Irr.map (algebraMap k l)) := by
  rw [← map_algebraMap, factors_map]

theorem map_ss [PerfectField k] : (X.ss.map σ).Iso (X.map σ).ss := by
  apply ((X.semisimple_ss.map σ).factors_inj (X.map σ).semisimple_ss).mp
  rw [factors_ss, factors_map_eq_bind, factors_map_eq_bind, factors_ss]

variable (l) in
theorem baseChange_ss [PerfectField k] [Algebra k l] :
    (X.ss.baseChange l).Iso (X.baseChange l).ss := by
  simp only [← map_algebraMap]
  exact map_ss ..

theorem factors_map_le_iff [PerfectField k] [Infinite k] :
    (X.map σ).factors ≤ (Y.map σ).factors ↔ X.factors ≤ Y.factors := by
  have h (Z : FRep k G) : (Z.ss.map σ).factors = (Z.map σ).factors := by
    rw [map_ss σ Z |>.factors, factors_ss]
  rw [← h X, ← h Y, ← (X.semisimple_ss.map σ).embeds_iff (Y.semisimple_ss.map σ),
    embeds_map_iff, X.semisimple_ss.embeds_iff Y.semisimple_ss, factors_ss, factors_ss]

theorem factors_map_eq_iff [PerfectField k] [Infinite k] :
    (X.map σ).factors = (Y.map σ).factors ↔ X.factors = Y.factors := by
  simp only [le_antisymm_iff, factors_map_le_iff]

variable (k) in
theorem factors_restrictScalars [Algebra k l] [FiniteDimensional k l] (Y : FRep l G) :
    (Y.restrictScalars k).factors = Y.factors.bind fun i => (i.out.restrictScalars k).factors :=
  Y.factors_map_of_exact _ (SES.restrictScalars k)

variable (k) in
theorem restrictScalars_ss [Algebra k l] [FiniteDimensional k l] (Y : FRep l G) :
    (Y.ss.restrictScalars k).Iso (Y.restrictScalars k).ss := by
  apply ((Y.semisimple_ss.restrictScalars k).factors_inj (Y.restrictScalars k).semisimple_ss).mp
  rw [factors_ss, factors_restrictScalars, factors_restrictScalars, factors_ss]

namespace Class

variable (x : Class k G)

theorem factors_map_eq_bind :
    (x.map σ).factors = x.factors.bind fun i => (i.val.map σ).factors := by
  simp only [map, factors_cl]
  exact x.out.factors_map_eq_bind σ

theorem factors_map [IsAlgClosed k] :
    (x.map σ).factors = x.factors.map (Irr.map σ) :=
  (factors_cl _).trans (x.out.factors_map σ)

theorem map_ss [PerfectField k] : x.ss.map σ = (x.map σ).ss := by
  cases x
  simp only [← cl_ss, ← cl_map]
  exact (FRep.map_ss ..).cl

end Class

variable {σ X} [IsAlgClosed k] {Z : FRep l G}

/-- Simple subquotients descend up to isomorphism. -/
theorem Simple.exists_of_isSubquotient_map (hZ : Z.Simple) (h : Z.IsSubquotient (X.map σ)) :
    ∃ Y : FRep k G, Y.Simple ∧ Y.IsSubquotient X ∧ (Y.map σ).Iso Z := by
  have hmem := ((X.map σ).irr_mem_factors hZ).mpr h
  rw [factors_map, Multiset.mem_map] at hmem
  obtain ⟨i, hi, hi'⟩ := hmem
  refine ⟨i.out, i.simple.out, (X.mem_factors i).mp hi, ?_⟩
  rw [← cl_eq_iff, cl_map, i.cl_out, ← Irr.val_map, hi']
  rfl

/-- Semisimple subquotients admit models over the base field. -/
theorem Semisimple.exists_of_isSubquotient_map (hZ : Z.Semisimple) :
    Z.IsSubquotient (X.map σ) → ∃ Y : FRep k G, (Y.map σ).Iso Z :=
  hZ.induction (P := fun Z => Z.IsSubquotient (X.map σ) → ∃ Y : FRep k G, (Y.map σ).Iso Z)
    (fun _ _ e ih h => by
      obtain ⟨Y, hY⟩ := ih (e.isSubquotient.trans h)
      exact ⟨Y, hY.trans e⟩)
    (fun _ => ⟨0, map_zero_iso _⟩)
    (fun A B hA _ ih h => by
      obtain ⟨A', _, _, e⟩ := hA.exists_of_isSubquotient_map
        ((A.ses_prod B).isSubquotient_left.trans h)
      obtain ⟨B', d⟩ := ih ((A.ses_prod B).isSubquotient_right.trans h)
      exact ⟨A'.prod B', (map_prod_iso ..).trans (e.prod d)⟩)

/-- Semisimple subobjects descend up to isomorphism (not as embedded subspaces). -/
theorem Semisimple.exists_of_embeds_map (hZ : Z.Semisimple) (h : Z.Embeds (X.map σ)) :
    ∃ Y : FRep k G, Y.Embeds X ∧ (Y.map σ).Iso Z := by
  obtain ⟨Y, e⟩ := hZ.exists_of_isSubquotient_map h.isSubquotient
  exact ⟨Y, (embeds_map_iff ..).mp (e.embeds.trans h), e⟩

end OAI.NumberTheory.Langlands.FRep
