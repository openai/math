module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Dimension

/-!
# The variety corresponding to a scheme point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

attribute [local instance high] zar

variable {X : Type} [Var X] {ξ η : (model X).X} {s : Set X}

def carrier (ξ : (model X).X) : Set X := supp ⁻¹' closure {ξ}

lemma zc_carrier : ZC (carrier ξ) := isClosed_closure.preimage supp_isEmbedding.continuous

lemma schClosure_carrier : schClosure (carrier ξ) = closure {ξ} := by
  rw [← zc_carrier.sch_eq]
  exact sch_preimage_supp (constr_closed isClosed_closure)

lemma zi_carrier : ZI (carrier ξ) := by
  rw [← isIrreducible_schClosure, schClosure_carrier]
  exact isIrreducible_singleton.closure

lemma zcl_image_carrier {Y : Type} [Var Y] {f : X → Y} (hf : Morph f) :
    zcl (f '' carrier ξ) = carrier (hf.arrow.hom ξ) := by
  rw [← preimage_schClosure, schClosure_image hf, schClosure_carrier,
    closure_image_closure hf.arrow.hom.continuous, image_singleton]
  rfl

lemma ZI.carrier_eta (hs : ZI s) : carrier hs.eta = AG.zcl s := by
  rw [carrier, hs.generic.def, preimage_schClosure]

lemma eta_carrier : (zi_carrier (ξ := ξ)).eta = ξ :=
  zi_carrier.generic.eq schClosure_carrier.symm

lemma height_carrier : Order.height ξ = dimZ (carrier ξ) :=
  (congrArg _ eta_carrier.symm).trans zi_carrier.height_eta

lemma carrier_subset : carrier ξ ⊆ carrier η ↔ ξ ≤ η :=
  (preimage_supp_subset_iff (constr_closed isClosed_closure)
    (constr_closed isClosed_closure)).trans specializes_iff_closure_subset.symm

lemma carrier_ssubset : carrier ξ ⊂ carrier η ↔ ξ < η :=
  (and_congr carrier_subset (not_congr carrier_subset)).trans lt_iff_le_not_ge.symm

lemma mem_schClosure_iff_carrier : ξ ∈ schClosure s ↔ carrier ξ ⊆ zcl s := by
  rw [← preimage_schClosure, carrier, preimage_supp_subset_iff (constr_closed isClosed_closure)
    (constr_closed isClosed_schClosure)]
  exact ⟨fun h => closure_minimal (singleton_subset_iff.mpr h) isClosed_schClosure,
    fun h => h (subset_closure rfl)⟩

/-- Upper bound for dimension from any rank function. -/
lemma dimZ_le_of_rank (d : Set X → ℕ)
    (h : ∀ {u v}, ZC u → ZI u → ZC v → ZI v → u ⊂ v → d u < d v)
    {n : ℕ} (k : ∀ {u}, ZC u → ZI u → u ⊆ zcl s → d u ≤ n) :
    dimZ s ≤ n := by
  have g : StrictMono (fun ξ => d (carrier ξ)) :=
    fun _ _ l => h zc_carrier zi_carrier zc_carrier zi_carrier (carrier_ssubset.mpr l)
  rw [dimZ_le_iff]
  exact fun ξ l => (Order.height_le_height_apply_of_strictMono _ g ξ).trans
    ((Order.height_nat _).le.trans (Nat.cast_le.mpr
      (k zc_carrier zi_carrier (mem_schClosure_iff_carrier.mp l))))

end OAI.AlgebraicGeometry.ZilberPink.AG
