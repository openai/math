module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
public import Mathlib.FieldTheory.Perfect
import OAI.LinearAlgebra.Semilinear

/-!
# Spanning sets adapted to Cartier valuations

For an orthogonal frame the Cartier recurrence expresses each filtered piece
of a finite-dimensional Cartier-stable space as the intersection of inverse
images of other pieces. The semilinear finiteness theorem bounds the set of
all such pieces, even as the valuation varies. Taking the union of their bases
gives one finite spanning set adapted to every such valuation.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

-- Adaptation via a general recurrence (g of x is a max of transformed values).
private lemma exists_spanning_set_of_semilinear
    {V : Submodule k K} [Module.Finite k V]
    {σ : k →+* k} (hs : Function.Surjective σ) (hf : {a | σ a = a}.Finite)
    {ι : Type*} [Fintype ι] [Nonempty ι] (C : ι → V →ₛₗ[σ] V) :
    ∃ t : Set K, t.Finite ∧ (∀ x ∈ t, x ∈ V ∧ x ≠ 0) ∧
      ∀ f ∈ V, ∀ g : LogValuation K Γ, g.Trivial k →
        ∀ φ : ι → WithBot Γ → WithBot Γ, (∀ i, Monotone (φ i)) →
          (∀ x : V, g x = Finset.univ.sup (fun i ↦ φ i (g (C i x)))) →
          f ∈ Submodule.span k {x ∈ t | g x ≤ g f} := by
  obtain ⟨P, hfin, hpool⟩ := OAI.LinearAlgebra.Semilinear.exists_finite_cover_of_chains hs hf C
  -- Use a union of bases of the subspaces in the pool.
  have (w : Submodule k V) : Module.Free k w := Module.Free.of_divisionRing k w
  let b (w : Submodule k V) := Module.finBasis k w
  let j (w : Submodule k V) := V.subtype.comp w.subtype
  let t := ⋃ w ∈ P, Set.range (fun a ↦ j w (b w a))
  refine ⟨t, hfin.biUnion (fun _ _ ↦ Set.finite_range _), ?_, ?_⟩
  · intro x hx
    obtain ⟨w, -, a, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨(b w a).val.property, fun he ↦ (b w).ne_zero a (Subtype.ext (Subtype.ext he))⟩
  intro f hmem g hg φ hφ hrec
  have hle (x : V) (i : ι) : φ i (g (C i x)) ≤ g x :=
    (Finset.le_sup (f := fun i ↦ φ i (g (C i x))) (Finset.mem_univ i)).trans_eq (hrec x).symm
  have hbot (i) : φ i ⊥ = ⊥ := by
    simpa only [map_zero, Submodule.coe_zero, g.map_zero, le_bot_iff] using hle 0 i
  -- Each lower cut defines a filtered piece.
  let piece (s : {s : Set (WithBot Γ) // IsLowerSet s ∧ ⊥ ∈ s}) : Submodule k V := {
    carrier := {x : V | g x ∈ s.val}
    zero_mem' := by
      change g 0 ∈ s.val
      rw [g.map_zero]
      exact s.property.2
    add_mem' := fun {x y} hx hy ↦ s.property.1 (g.map_add x y)
      (max_rec (fun _ ↦ hx) (fun _ ↦ hy))
    smul_mem' := fun a x hx ↦ s.property.1 (g.map_smul_le a x) hx }
  have sub : Set.range piece ⊆ P := by
    apply hpool
    · rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ -
      exact (s.property.1.total s'.property.1).imp
        (fun h _ hx ↦ h hx) (fun h _ hx ↦ h hx)
    · -- Pull the cut back along each transformation; these give the successor pieces.
      rintro _ ⟨s, rfl⟩
      let succ (i : ι) := piece ⟨φ i ⁻¹' s.val, s.property.1.preimage (hφ i),
        show φ i ⊥ ∈ s.val from (hbot i).symm ▸ s.property.2⟩
      refine ⟨fun i ↦ ⟨succ i, _, rfl⟩, fun x ↦ ?_⟩
      change g x ∈ s.val ↔ ∀ i, φ i (g (C i x)) ∈ s.val
      refine ⟨fun hx i ↦ s.property.1 (hle x i) hx, fun h ↦ ?_⟩
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty
        (fun i ↦ φ i (g (C i x)))
      rw [hrec, hi]
      exact h i
  -- Use the basis for the piece cut at g(f).
  let w := piece ⟨Set.Iic (g f), isLowerSet_Iic _, Set.mem_Iic.mpr bot_le⟩
  have hw : w ∈ P := sub ⟨_, rfl⟩
  have hspan : ⊤ ≤ (Submodule.span k {x ∈ t | g x ≤ g f}).comap (j w) := by
    rw [← (b w).span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    change j w (b w a) ∈ Submodule.span k _
    exact Submodule.subset_span ⟨Set.mem_iUnion₂.mpr ⟨w, hw, a, rfl⟩, (b w a).property⟩
  exact hspan (show (⟨⟨f, hmem⟩, le_refl (g f)⟩ : w) ∈ (⊤ : Submodule k w) from trivial)

variable [Fact (ringChar k).Prime] [PerfectField k] [CharP K (ringChar k)]
variable {A : Subalgebra k K}

open Polynomial in
/-- For a frame and a finite-dimensional space stable under its Cartier operators,
one finite set spans every valuation sublevel space, simultaneously for all
valuations trivial on the base field for which the frame is orthogonal. -/
theorem exists_adapted_spanning_set (F : CartierFrame A) (V : Submodule k K) [Module.Finite k V]
    (h : ∀ f ∈ V, ∀ i, F.basis.coeff f i ∈ V) :
    ∃ t : Set K, t.Finite ∧ (∀ x ∈ t, x ∈ V ∧ x ≠ 0) ∧
      ∀ f ∈ V, ∀ g : LogValuation K Γ, g.Trivial k → F.Orthogonal g →
        f ∈ Submodule.span k {x ∈ t | g x ≤ g f} := by
  let p := ringChar k
  let σ : k →+* k := (frobeniusEquiv k p).symm
  have hs : Function.Surjective σ := (frobeniusEquiv k p).symm.surjective
  have hσ (a) : (σ a) ^ p = a := frobeniusEquiv_symm_pow_p k p a
  have hf : {a | σ a = a}.Finite := by
    have nz : (X : Polynomial k) ^ p - X ≠ 0 := by
      intro e
      have he := congrArg natDegree (sub_eq_zero.mp e)
      rw [natDegree_X_pow, natDegree_X] at he
      exact (Fact.out : (ringChar k).Prime).ne_one he
    apply (finite_setOfPred_isRoot nz).subset
    intro a ha
    have e := hσ a
    rw [show σ a = a from ha] at e
    change eval a (X ^ p - X) = 0
    rw [eval_sub, eval_pow, eval_X, e, sub_self]
  -- Cartier operators restrict to a σ-semilinear system on V.
  let C (i : Fin (enatTrdeg k K).toNat → Fin (ringChar k)) : V →ₛₗ[σ] V := {
    toFun := fun x ↦ ⟨F.basis.coeff x i, h _ x.property i⟩
    map_add' := fun x y ↦ Subtype.ext (congrFun (F.basis.coeff_add x y) i)
    map_smul' := fun a x ↦ Subtype.ext (by
      change F.basis.coeff (a • (x : K)) i = σ a • F.basis.coeff x i
      have e := F.basis.coeff_pow_mul (algebraMap k K (σ a)) x
      rw [← map_pow, hσ a] at e
      rw [Algebra.smul_def, Algebra.smul_def]
      exact congrFun e i) }
  obtain ⟨t, ht, htV, had⟩ := exists_spanning_set_of_semilinear Γ hs hf C
  refine ⟨t, ht, htV, fun f hmem g htr hg ↦ ?_⟩
  -- Orthogonality gives precisely a value recurrence of the required form.
  refine had f hmem g htr (fun i s ↦ (ringChar k) • s + g (pMonomial F.coord i))
    (fun _ _ _ hle ↦ add_le_add_left (nsmul_le_nsmul_right hle _) _) ?_
  intro x
  have e := hg.map_pSum_eq (F.basis.coeff x)
  simp only [F.basis.pSum_coeff, g.map_mul, g.map_pow] at e
  exact e

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
