module

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceComponent

/-!
# Identity component and maps from compact groups
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace

variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : Subgroup (GL n ℂ)} {x : GL n ℂ}

/-- If `x` belongs to the component, a Zariski cut has `g` and `g * x`
on the same side (translate). -/
private theorem translate (hx : x ∈ componentSet M) {g : GL n ℂ} (hg : g ∈ M)
    {A B : Set (GL n ℂ)} (hA : ZClosed A) (hB : ZClosed B)
    (hc : (M : Set (GL n ℂ)) ⊆ A ∪ B) (hd : ∀ y ∈ M, y ∈ A → y ∈ B → False)
    (ha : g ∈ A) : g * x ∈ A :=
  hx.2 _ _ (hA.preimage_mul_left g) (hB.preimage_mul_left g)
    (fun _ hz => hc (M.mul_mem hg hz)) (fun _ hz => hd _ (M.mul_mem hg hz))
    (by simpa using ha)

theorem mem_component : x ∈ component M ↔ x ∈ componentSet M := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem => assumption
  | one => exact ⟨M.one_mem, fun _ _ _ _ _ _ ha => ha⟩
  | mul x y _ _ hx hy =>
    refine ⟨M.mul_mem hx.1 hy.1, fun A B hA hB hc hd ha => ?_⟩
    exact translate hy hx.1 hA hB hc hd (hx.2 A B hA hB hc hd ha)
  | inv x _ hx =>
    have hx' := M.inv_mem hx.1
    refine ⟨hx', fun A B hA hB hc hd ha => ?_⟩
    rcases hc hx' with h | h
    · exact h
    · have := translate hx hx' hB hA (by rwa [Set.union_comm]) (fun _ hy b a => hd _ hy a b) h
      rw [inv_mul_cancel] at this
      exact (hd 1 M.one_mem ha this).elim

theorem component_le (M : Subgroup (GL n ℂ)) : component M ≤ M :=
  fun _ hx => (mem_component.mp hx).1

end BSDSpec.Trace

namespace BSDSpec.Trace.Monodromy

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G : Type} [Group G] {M : Subgroup (GL n ℂ)}

/-- A closed subgroup of the ambient GL giving a clopen cut on `M`
(with complement also given by an ambient closed set disjoint from the subgroup). -/
def Cut (M A : Subgroup (GL n ℂ)) : Prop :=
  ZClosed (A : Set (GL n ℂ)) ∧
    ∃ B : Set (GL n ℂ), ZClosed B ∧ (M : Set (GL n ℂ)) ⊆ (A : Set (GL n ℂ)) ∪ B ∧
      Disjoint (A : Set (GL n ℂ)) B

lemma Cut.le {A} (h : Cut M A) : component M ≤ A := by
  obtain ⟨hA, B, hB, hc, hd⟩ := h
  intro x hx
  exact (mem_component.mp hx).2 _ B hA hB hc (fun _ _ ha => Set.disjoint_left.mp hd ha) A.one_mem

private lemma zclosed_biUnion {ι : Type} (s : Finset ι) {t : ι → Set (GL n ℂ)}
    (ht : ∀ i, ZClosed (t i)) : ZClosed (⋃ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ZClosed.empty (n := n)
  | @insert i s _ ih => simpa using (ht i).union ih

section
variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-- Dense homomorphism and source-open subgroup: the Zariski closure
of the subgroup image gives a clopen cut and so contains the component. -/
lemma cut_of_dense (d : G →* GL n ℂ) (hd : (M : Set (GL n ℂ)) ⊆ zclosure (Set.range d))
    (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    Cut M (zcl (H.map d)) := by
  classical
  let A := zcl (H.map d)
  have hA : ZClosed (A : Set (GL n ℂ)) := zclosed_zcl
  let u (g : G) : Set G := (g * ·) ⁻¹' H
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover u
    (fun g => ho.preimage (continuous_const.mul continuous_id'))
    (fun x _ => Set.mem_iUnion.mpr ⟨x⁻¹, by show x⁻¹ * x ∈ H; simp⟩)
  let t := s.filter fun g => d g ∉ A
  let B := ⋃ g ∈ t, (d g * ·) ⁻¹' (A : Set (GL n ℂ))
  have hB : ZClosed B := zclosed_biUnion _ fun g => hA.preimage_mul_left (d g)
  refine ⟨hA, B, hB, hd.trans (zclosure_minimal ?_ (hA.union hB)), ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨g, hg, h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    have hx : d g * d x ∈ A := by rw [← map_mul]; exact le_zcl ⟨g * x, h, rfl⟩
    by_cases ha : d g ∈ A
    · exact .inl ((A.mul_mem_cancel_left ha).mp hx)
    · exact .inr (Set.mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, ha⟩, hx⟩)
  · refine Set.disjoint_left.mpr fun x hx h => ?_
    obtain ⟨g, hg, hx'⟩ := Set.mem_iUnion₂.mp h
    exact (Finset.mem_filter.mp hg).2 ((A.mul_mem_cancel_right hx).mp hx')

end

/-! ## Soft coefficients and pullback of closed sets -/

open scoped BSDSpec.Abelian
variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    {ρ : G →* GL n ℂ} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

lemma soft_reg (h : Soft ℓ (Rho.ofGL ρ))
    {f : GL n ℂ → ℂ} (hf : f ∈ regGL n) : Weak ℓ (fun x => f (ρ x)) := by
  have entry (i j : n) : Weak ℓ (fun x => (ρ x).val i j) :=
    let b := Pi.basisFun ℂ n
    (h (b j) (b.coord i)).congr fun x => by
      rw [← Rho.toMatrix_ofGL, LinearMap.toMatrix_apply]
      rfl
  induction hf using regAlong_induction with
  | entry => exact entry _ _
  | invEntry i j =>
    exact ((entry i j).comp continuous_inv).congr fun x => by simp
  | const => exact Weak.const _
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

lemma soft_closed (h : Soft ℓ (Rho.ofGL ρ))
    {A : Set (GL n ℂ)} (hc : ZClosed A) : IsClosed (ρ ⁻¹' A) := by
  apply isClosed_of_closure_subset
  intro g hg
  apply hc
  intro f hf hv
  exact closure_minimal (fun x hx => hv (ρ x) hx) ((soft_reg h hf).isClosed_eq (Weak.const 0)) hg

end BSDSpec.Trace.Monodromy

end OAI.NumberTheory.BirchSwinnertonDyer
