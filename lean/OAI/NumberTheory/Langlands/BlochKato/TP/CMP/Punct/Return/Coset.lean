module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Rat.Encodable

/-!
# Coset compactness in Stone modules

In the uncountable case we require a countable subfamily with
the same intersection of kernels.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open scoped ENNReal

namespace Return

section coset

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] (hX : E.Stone X)
include hX

theorem countable_cosets {J : Type} [Countable J]
    (K : J → Submodule E.R X) (h : ∀ j, E.Compact (K j : Set X))
    (u : J → X) (finite : ∀ s : Finset J, ∃ x, ∀ j ∈ s, x - u j ∈ K j) :
    ∃ x, ∀ j, x - u j ∈ K j := by
  classical
  let R (s : Finset J) : Set (X × (J → X)) :=
    ⋂ j ∈ s, {p | p.1 - p.2 j ∈ K j}
  have hy : E.Stone (J → X) := Point.Stone.pi (fun _ => hX)
  have hp := hX.prod hy
  have hc (s : Finset J) : E.Compact (R s) := by
    refine hp.iInter fun j => hp.iInter fun _ =>
      hp.preimage hX (f := fun p : X × (J → X) => p.1 - p.2 j) ?_ (h j)
    intro m p
    exact (smul_sub (E.of m) p.1 (p.2 j)).symm
  have hd : Antitone R := by
    intro s t hst p hp'
    simp only [R, Set.mem_iInter] at *
    exact fun j hj => hp' j (hst hj)
  have hu : u ∈ Prod.snd '' (⋂ s, R s) := by
    rw [hp.image_iInter hy Point.equivar_snd hd.directed_ge hc]
    apply Set.mem_iInter.mpr
    intro s
    obtain ⟨x, hx⟩ := finite s
    exact ⟨(x, u), by simpa [R], rfl⟩
  obtain ⟨⟨x, u'⟩, hx, rfl⟩ := hu
  exact ⟨x, fun j => by simpa [R] using Set.mem_iInter.mp hx ({j} : Finset J)⟩

theorem cosets' {J : Type}
    (K : J → Submodule E.R X) (h : ∀ j, E.Compact (K j : Set X))
    (u : J → X)
    (hc : Directed (· ≥ ·) (fun j => {x | x - u j ∈ K j}))
    {T : Type} [Countable T] (g : T → J)
    (eq : (⨅ j, K j) = ⨅ q, K (g q)) :
    ∃ x, ∀ j, x - u j ∈ K j := by
  classical
  cases isEmpty_or_nonempty J
  · exact ⟨0, isEmptyElim⟩
  have cnt (I : Type) [Countable I] (f : I → J) : ∃ x, ∀ i, x - u (f i) ∈ K (f i) := by
    refine countable_cosets hX _ (fun i => h (f i)) _ fun s => ?_
    obtain ⟨j, hj⟩ := hc.finset_le (s.image f)
    exact ⟨u j, fun i hi => hj _ (Finset.mem_image_of_mem f hi) (by simp)⟩
  obtain ⟨x, hx⟩ := cnt T g
  refine ⟨x, fun j => ?_⟩
  obtain ⟨y, hy⟩ := cnt (Option T) (Option.elim · j g)
  have hxy : x - y ∈ ⨅ j, K j := by
    rw [eq, Submodule.mem_iInf]
    intro q
    simpa using (K (g q)).sub_mem (hx q)
      (show y - u (g q) ∈ K (g q) from hy (some q))
  rw [← sub_add_sub_cancel x y (u j)]
  rw [Submodule.mem_iInf] at hxy
  exact (K j).add_mem (hxy j) (hy none)

theorem cosets (hfin : E.length X ≠ ⊤) {J : Type}
    (K : J → Submodule E.R X) (h : ∀ j, E.Compact (K j : Set X))
    (u : J → X)
    (hd : Directed (· ≥ ·) K)
    (hc : Directed (· ≥ ·) (fun j => {x | x - u j ∈ K j})) :
    ∃ x, ∀ j, x - u j ∈ K j := by
  classical
  cases isEmpty_or_nonempty J
  · exact ⟨0, isEmptyElim⟩
  obtain ⟨g, hg⟩ := Point.countable_iSup (fun j => (E.length (K j))⁻¹)
  have eq : (⨅ j, K j) = ⨅ q, K (g q) := by
    refine hX.eq_of_length_le (hX.iInf h)
      (ne_top_of_le_ne_top hfin (E.length_submodule_le _))
      (le_iInf fun q => iInf_le K (g q)) ?_
    have htop : E.length (⊤ : Submodule E.R X) ≠ ⊤ := by simpa
    rw [hX.length_iInf K hd h (fun _ => le_top) htop]
    have := congrArg (·⁻¹) hg
    simp only [ENNReal.inv_iSup, inv_inv] at this
    rw [← this]
    exact le_iInf fun q => E.length_mono (iInf_le _ q)
  exact cosets' hX K h u hc g eq

end coset
end Return
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
