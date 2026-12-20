module
public import OAI.NumberTheory.EllipticRank.Particle.Ledger

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset
open scoped Classical

namespace Desk

variable {X : Type} {D : Desk X} {L : Ledger X}

def Pins (D : Desk X) (L : Ledger X) (s : Finset X) (v : Point X) :=
  D.Ded L 1 (fun x => ∀ f ∈ s, x f = v f)

theorem pin {s : Finset X} {n} (h : D.Viable L ((s.card+1)*n)) :
    ∃ M, L ⊆ M ∧ D.Viable M n ∧ ∃ v, D.Pins M s v := by
  let p : Point X →ₗ[ℝ] (s → ℝ) :=
    ⟨⟨fun x i => x i, fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have cp : Continuous p := continuous_pi (fun i => continuous_apply _)
  let T := {t : Finset (Cell X) // ↑t ⊆ L ∧ t.card ≤ n}
  let F (t : T) := p '' D.locus t.val
  have : (⋂ t, F t).Nonempty := by
    refine Convex.helly_theorem_compact'
      (fun _ => (D.convex_locus _).linear_image p)
      (fun _ => (D.compact_locus _).image cp) ?_
    intro I w
    replace w : I.card ≤ s.card + 1 := by simpa using w
    let a := I.biUnion Subtype.val
    obtain ⟨x,hx⟩ := h.here (s := a)
      (fun _ hc =>
        let ⟨t,_,g⟩ := mem_biUnion.mp hc
        t.property.1 g)
      ((card_biUnion_le_card_mul _ _ _ (fun t _ => t.property.2)).trans
        (Nat.mul_le_mul_right _ w))

    exact ⟨p x,Set.mem_iInter₂.mpr (fun t ht =>
      ⟨x,D.locus_anti (subset_biUnion_of_mem _ ht) hx,rfl⟩)⟩
  obtain ⟨v,hv⟩ := this
  let c : Cell X :=
    ⟨p ⁻¹' {v},isClosed_singleton.preimage cp,(convex_singleton _).linear_preimage p⟩
  obtain ⟨z,_,ez⟩ := Set.mem_iInter.mp hv ⟨∅,by simp, by simp⟩
  refine ⟨insert c L,Set.subset_insert _ _,?_,z,?_⟩
  · by_contra no
    obtain ⟨t,m,w,g⟩ := fail_one no
    obtain ⟨x,hx,e⟩ := Set.mem_iInter.mp hv ⟨t,m,w⟩
    exact g x hx e
  · exact (ax (Set.mem_insert c L)).implies fun x e f hf =>
      congrFun ((show p x = v from e).trans ez.symm) ⟨f,hf⟩
