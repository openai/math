module

public import OAI.NumberTheory.Langlands.HilbRep.KFinite
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# A small admissibility criterion and some consequences

Applications: working on restriction to a subgroup, i.e., taking G here
to be such a subgroup. V with ι the algebraically selected space of
finite vectors.

* Projection to an algebraic subspace by Hilbert geometry.
* Thus an algebraic Riesz lemma via joint kernel, reducing to
  finite-dimensional Riesz theory.
* An eigenvector lemma for algebraic intertwiners.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AEB.Hilb

open HilbRep
open scoped InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A finite-dimensional space captures all vectors reachable by algebraic
maps respecting action at `x`. -/
def Corner (π : HilbRep G) (x : π) : Prop :=
  ∃ S : Submodule ℂ π, S.FG ∧
    ∀ T : Module.End ℂ π, (∀ g, T (π.ρ g x) = π.ρ g (T x)) → T x ∈ S

namespace Corner

variable {π : HilbRep G} {x : π}


lemma project_commutes {W : Submodule ℂ π} [W.HasOrthogonalProjection]
    (hu : π.Unitary) (hw : π.Stable W) (g : G) (x : π) :
    W.starProjection (π.ρ g x) = π.ρ g (W.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hw g (W.starProjection_apply_mem x))
  intro w hm
  rw [← map_sub, hu.inner_left]
  exact Submodule.starProjection_inner_eq_zero x _ (hw _ hm)

/-- Projection to the closure lands in the space itself. -/
theorem project (h : Corner π x) {W : Submodule ℂ π} (hu : π.Unitary)
    (hw : π.Stable W) (hf : W ≤ π.finitePart) :
    W.topologicalClosure.starProjection x ∈ W := by
  let z := W.topologicalClosure.starProjection x
  have hz := W.topologicalClosure.starProjection_apply_mem x
  obtain ⟨S, hs, hmin⟩ := h
  have := Module.Finite.iff_fg.mpr (hs.of_le (inf_le_right (a := W)))
  have hc : IsClosed ((W ⊓ S : Submodule ℂ π) : Set π) :=
    Submodule.closed_of_finiteDimensional _
  suffices z ∈ (W ⊓ S : Submodule ℂ π) from this.1
  apply hc.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨y, hy : y ∈ W, dy⟩ := Metric.mem_closure_iff.mp hz (ε/2) (half_pos he)
  let F := π.cyclic y
  have := π.finiteDimensional_cyclic (hf hy)
  have s := hmin F.starProjection.toLinearMap
    (fun g => project_commutes hu (π.stable_cyclic y) g _)
  have le : F ≤ W := π.cyclic_le_of_stable hw hy
  refine ⟨F.starProjection x, ⟨le (F.starProjection_apply_mem x), s⟩, ?_⟩
  have walk : F.starProjection z = F.starProjection x :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
      (le.trans W.le_topologicalClosure)) x
  have bound : dist (F.starProjection z) y ≤ dist z y := by
    have a := F.norm_starProjection_apply_le (z - y)
    rwa [map_sub, Submodule.starProjection_eq_self_iff.mpr (π.mem_cyclic y),
      ← dist_eq_norm, ← dist_eq_norm] at a
  change dist z _ < _
  rw [← walk]
  refine lt_of_le_of_lt (dist_triangle z y _) ?_
  rw [dist_comm y]
  change dist z y < _ at dy
  linarith

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ι : V →ₗ[ℂ] π}

/-- Algebraic Riesz lemma under an orbit-finiteness hypothesis:
a finite-dimensional test controls `l` on every orbit. -/
theorem represent (hu : π.Unitary)
    (hi : Function.Injective ι) (hs : π.Stable (LinearMap.range ι))
    (hf : ∀ x, ι x ∈ π.finitePart) (hc : ∀ x, Corner π (ι x))
    (l : V →ₗ[ℂ] ℂ)
    {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (test : V →ₗ[ℂ] D)
    (ht : ∀ x, test x = 0 → ∀ g y, ι y = π.ρ g (ι x) → l y = 0) :
    ∃ y, ∀ x, l x = ⟪ι y, ι x⟫_ℂ := by
  obtain ⟨j, hj⟩ := LinearMap.exists_leftInverse_of_injective ι
    (LinearMap.ker_eq_bot.mpr hi)
  have ji : ∀ x, j (ι x) = x := DFunLike.congr_fun hj

  let S := LinearMap.range ι
  let F := l.comp j
  let W := S ⊓ ⨅ g : G, LinearMap.ker (F.comp (π.ρ g).toLinearMap)
  have le : W ≤ S := inf_le_left
  have mem {x} : x ∈ W ↔ x ∈ S ∧ ∀ g, F (π.ρ g x) = 0 := by simp [W]
  have ws : π.Stable W := by
    intro g x h
    obtain ⟨hx, k⟩ := mem.mp h
    exact mem.mpr ⟨hs g hx, fun a => by simpa using k (a * g)⟩
  have wf : W ≤ π.finitePart := le.trans (by rintro _ ⟨x,rfl⟩; exact hf x)
  have kern (x : π) (hx : x ∈ S) (h : test (j x) = 0) : x ∈ W := by
    refine mem.mpr ⟨hx, fun g => ?_⟩
    obtain ⟨y, e⟩ := hs g hx
    obtain ⟨z, rfl⟩ := hx
    rw [ji] at h
    simpa [← e, F, ji] using ht z h g y e

  let Z := S ⊓ W.topologicalClosureᗮ
  have : FiniteDimensional ℂ Z := by
    refine .of_injective ((test.comp j).domRestrict Z)
      (injective_iff_map_eq_zero _ |>.mpr fun x e => ?_)
    have h := kern x x.property.1 e
    have m := x.property.2 x (W.le_topologicalClosure h)
    exact Subtype.ext (inner_self_eq_zero.mp m)

  let z : Z := (InnerProductSpace.toDual ℂ Z).symm (F.domRestrict Z).toContinuousLinearMap
  obtain ⟨y, e⟩ := z.property.1
  refine ⟨y, fun x => ?_⟩
  let w := W.topologicalClosure.starProjection (ι x)
  have hw : w ∈ W := (hc x).project hu ws wf
  have s : ι x ∈ S := ⟨_, rfl⟩
  let t : Z := ⟨ι x - w, S.sub_mem s (le hw),
    Submodule.sub_starProjection_mem_orthogonal _⟩
  have fw : F w = 0 := by simpa using (mem.mp hw).2 1
  have h : ⟪z.val, ι x - w⟫_ℂ = F (ι x - w) :=
    InnerProductSpace.toDual_symm_apply (x := t)
  have a : ⟪z.val, w⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (z.property.2 w (W.le_topologicalClosure hw))
  rw [inner_sub_right, a, sub_zero, map_sub, fw, sub_zero] at h
  simpa [e, F, ji] using h.symm

/-- Eigenvector finiteness argument. -/
theorem eigen [Nontrivial V] (hi : Function.Injective ι)
    (hs : π.Stable (LinearMap.range ι)) (hc : ∀ x, Corner π (ι x))
    (T : Module.End ℂ V)
    (hT : ∀ g x y, ι y = π.ρ g (ι x) → ι (T y) = π.ρ g (ι (T x))) :
    ∃ (c : ℂ) (v : V), v ≠ 0 ∧ T v = c • v := by
  obtain ⟨j, hj⟩ := LinearMap.exists_leftInverse_of_injective ι
    (LinearMap.ker_eq_bot.mpr hi)
  have ji : ∀ x, j (ι x) = x := DFunLike.congr_fun hj
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨S, hf, h⟩ := hc x
  let Z := Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)
  have mem (n : ℕ) : (T ^ n) x ∈ Z := Submodule.subset_span ⟨n, rfl⟩
  have vz : x ∈ Z := by simpa using mem 0
  have small : Z ≤ S.map j := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨_, ?_, ji _⟩
    let L := ι.comp ((T ^ n).comp j)
    have eq (z : V) : L (ι z) = ι ((T ^ n) z) := by simp [L, ji]
    rw [← eq]
    refine h _ ?_
    intro g
    obtain ⟨y, e⟩ := hs g (LinearMap.mem_range_self ι x)
    rw [← e, eq, eq]
    clear L eq
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ']; exact hT _ _ _ ih
  have := Module.Finite.iff_fg.mpr ((hf.map j).of_le small)
  have : Nontrivial Z := ⟨⟨⟨x, vz⟩, 0, fun h0 => hx (congrArg Subtype.val h0)⟩⟩
  have keep : Z ≤ Z.comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    simpa [pow_succ'] using mem (n + 1)
  let R : Module.End ℂ Z := T.restrict keep
  obtain ⟨c, hc⟩ := R.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  exact ⟨c, v, fun h0 => hv.2 (Subtype.ext h0), congrArg Subtype.val hv.apply_eq_smul⟩

end Corner
end OAI.NumberTheory.Langlands.AEB.Hilb
