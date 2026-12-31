module

public import OAI.AlgebraicGeometry.Langlands.CFF.ModelBuild
public import OAI.AlgebraicGeometry.Langlands.CFF.View.Draw

/-! # Closure of star model existence -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open Polynomial

variable (p : ℕ) [Fact p.Prime] (h : LocalFinite p k)
include h

omit [IsAlgClosed k] in
theorem LocalFinite.countable : Countable k := by
  classical
  let P (n : ℕ) : k[X] := X ^ (p ^ n) - X
  apply countable_univ_iff.mp
  refine (countable_iUnion (fun n => (P n).roots.toFinset.countable_toSet)).mono ?_
  intro x _
  obtain ⟨n, hn, he⟩ := h x
  have hp : 1 < p ^ n := one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt hn.ne'
  have hP : (P n).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)
  refine mem_iUnion.mpr ⟨n, ?_⟩
  simpa [mem_roots hP.ne_zero] using (show (P n).IsRoot x by simp [IsRoot, P, he])

variable [CharP k p] [IsAlgClosed K]

theorem Frame.Model.full_of_finite {Γ : Frame K S A} (m : Γ.Model R) : Γ.Full R := by
  have := h.countable p
  obtain ⟨V⟩ := View.exists_view m
  exact m.full p V.preconnected

theorem frames_of_finite (hr : Stability.Represents k K) : Frames k K where
  exists_full hs hR := by
    obtain ⟨A, Γ, m⟩ := exists_model hr hs hR
    exact ⟨A, Γ, m.full_of_finite p h⟩

end OAI.AlgebraicGeometry.Langlands.CFF
