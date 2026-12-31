module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# An algebraic Kummer argument

General trace trick and a lemma on algebraic constants in a rational function field.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.FieldTheory.Langlands.PeriodConstruction

open Polynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Trace

variable {G : Type} [Group G] [MulSemiringAction G K]

private def restrict (E : IntermediateField k K)
    (h : ∀ g : G, ∀ x ∈ E, g • x ∈ E)
    (g : G) : E ≃+* E where
  toFun x := ⟨g • x.val, h g _ x.property⟩
  invFun x := ⟨g⁻¹ • x.val, h g⁻¹ _ x.property⟩
  left_inv _ := Subtype.ext (inv_smul_smul g _)
  right_inv _ := Subtype.ext (smul_inv_smul g _)
  map_mul' _ _ := Subtype.ext (smul_mul' g _ _)
  map_add' _ _ := Subtype.ext (smul_add g _ _)

public theorem trace_argument [CharZero K] (E : IntermediateField k K)
    (hE : ∀ g : G, ∀ y ∈ E, g • y ∈ E)
    (hi : ∀ y, (∀ g : G, g • y = y) → y ∈ E)
    (x : K) (hx : ∀ g : G, g • x - x ∈ E) (ha : IsAlgebraic E x) : x ∈ E := by
  let L := IntermediateField.adjoin E ({x} : Set K)
  let y : L := ⟨x, IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)⟩
  have : FiniteDimensional E L := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  have hEL (z) (hz : z ∈ E) : z ∈ L := L.algebraMap_mem ⟨z, hz⟩
  have hL (g : G) (z) (hz : z ∈ L) : g • z ∈ L := by
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      have : z = x := hz
      subst z
      exact sub_add_cancel (g • x) x ▸ L.add_mem (hEL _ (hx g)) y.property
    | algebraMap a => exact hEL _ (hE g _ a.property)
    | add _ _ _ _ hz hw => rw [smul_add]; exact L.add_mem hz hw
    | inv _ _ hz => rw [smul_inv'']; exact L.inv_mem hz
    | mul _ _ _ _ hz hw => rw [smul_mul']; exact L.mul_mem hz hw
  let w := Algebra.trace E L y
  let n := Module.finrank E L
  have hw : (w : K) - n • x ∈ E := by
    apply hi
    intro g
    let c : E := ⟨g • x - x, hx g⟩
    have he : restrict L hL g y = algebraMap E L c + y := Subtype.ext (sub_add_cancel _ x).symm
    have e := Algebra.trace_eq_of_equiv_equiv (restrict E hE g) (restrict L hL g)
      (RingHom.ext fun _ => rfl) y
    rw [he, map_add, Algebra.trace_algebraMap] at e
    have hwg : restrict E hE g w = n • c + w := by
      change w = _ at e
      exact (congrArg (restrict E hE g) e).trans ((restrict E hE g).apply_symm_apply _)
    have : g • (w : K) = n • (g • x - x) + (w : K) := congrArg Subtype.val hwg
    rw [smul_sub, smul_comm g n, this, smul_sub, add_comm, add_sub_assoc, sub_right_comm,
      sub_self, zero_sub, ← sub_eq_add_neg]
  have hm : (n : K) * x ∈ E := by
    rw [← nsmul_eq_mul]
    exact sub_sub_cancel (w : K) (n • x) ▸ E.sub_mem w.property hw
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  exact inv_mul_cancel_left₀ hn x ▸ E.mul_mem (E.inv_mem (E.natCast_mem n)) hm

end Trace

open IntermediateField

public theorem algebraic_constant {z x : K} (hz : Transcendental k z)
    (hx : IsAlgebraic k x) (hm : x ∈ k⟮z⟯) : ∃ a : k, algebraMap _ _ a = x := by
  obtain ⟨f,g,h⟩ := (mem_adjoin_simple_iff _ _).mp hm
  by_cases h0 : aeval z g = 0
  · exact ⟨0, by rw [h, h0, div_zero, map_zero]⟩
  let L := algebraicClosure k K
  let y : L := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  have e : C y * g.map (algebraMap k L) = f.map (algebraMap k L) := by
    apply transcendental_iff_injective.mp hz.algebraicClosure
    rw [_root_.map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap]
    exact (eq_div_iff h0).mp h
  let i := g.natDegree
  have hg : g.coeff i ≠ 0 :=
    leadingCoeff_ne_zero.mpr (fun he => h0 (by rw [he, map_zero]))
  have ec := congrArg (·.coeff i) e
  rw [coeff_C_mul, coeff_map, coeff_map] at ec
  refine ⟨f.coeff i / g.coeff i, ?_⟩
  rw [map_div₀, div_eq_iff ((_root_.map_ne_zero (algebraMap k K)).mpr hg)]
  exact congrArg Subtype.val ec.symm

end OAI.FieldTheory.Langlands.PeriodConstruction
