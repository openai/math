module

public import OAI.GeometricTopology.AmbientIsotopy.Basic
public import Mathlib.Topology.Piecewise

namespace OAI

@[expose] public section

/-!
# Paste compactly supported Whitney motions (or other motions) to an ambient manifold
-/
namespace GeometricTopology.AmbientIsotopy
open Set Function Topology TopologicalSpace
open scoped unitInterval

set_option autoImplicit false
noncomputable section

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]

/-- Use closed-embedded locus. Assumptions *pointwise* fixed on its outside
face. Thus no mere homotopy of the spheres, and allows the germ at primary
intersection(s) to be fixed. -/
theorem extend_supported {f : S → M} (h : IsClosedEmbedding f) {U : Set S} (o : IsOpen (f '' U))
    (p : AmbientIsotopy S) (k : ∀ x, x ∉ U → ∀ t, p.move t x = x) :
    ∃ q : AmbientIsotopy M, (∀ t x, q.move t (f x) = f (p.move t x)) ∧
      ∀ x, x ∉ f '' U → ∀ t, q.move t x = x := by
  classical
  let e := h.toIsEmbedding.toHomeomorph
  let P (p : AmbientIsotopy S) (z : M × I) := if t : z.1 ∈ range f then
      f (p.move z.2 (e.symm ⟨z.1, t⟩)) else z.1
  have fP (p : AmbientIsotopy S) (t : I) (x) : P p (f x, t) = f (p.move t x) := by
    dsimp only [P]; split
    · rw [show (⟨f x, _⟩ : range f) = e x from rfl, Homeomorph.symm_apply_apply]
    · rename_i h; exact False.elim (h (mem_range_self _))
  have nP (p : AmbientIsotopy S) (t : I) (x) (b : x ∉ range f) : P p (x, t) = x := dite_eq_right b
  have uP (p : AmbientIsotopy S) (k : ∀ x, x ∉ U → ∀ t, p.move t x = x) (t : I) (x : M)
      (b : x ∉ f '' U) : P p (x, t) = x := by
    by_cases r : x ∈ range f
    · obtain ⟨y, rfl⟩ := r; rw [fP, k y (mt (mem_image_of_mem _) b)]
    exact nP p t x r
  have cP (p : AmbientIsotopy S) (k : ∀ x, x ∉ U → ∀ t, p.move t x = x) : Continuous (P p) := by
    let F : Set (M × I) := Prod.fst ⁻¹' range f
    have j : ContinuousOn (P p) F := by
      simp_rw [continuousOn_iff_continuous_domRestrict]
      have a := h.continuous.comp (p.continuous_forward.comp
        ((e.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
          (fun x : F => (show x.val.1 ∈ range f from x.prop)))).prodMk
            (continuous_snd.comp continuous_subtype_val)))
      apply a.congr
      intro x; change _ = P p x.val; dsimp only [P]; rw [dite_eq_left (show x.val.1 ∈ range f from x.prop)]; rfl
    have m : ContinuousOn (P p) (Prod.fst ⁻¹' (f '' U)ᶜ) :=
      continuous_fst.continuousOn.congr (fun x b => uP p k x.2 x.1 b)
    apply continuousOn_univ.mp
    rw [show (univ : Set (M × I)) = F ∪ (Prod.fst ⁻¹' (f '' U)ᶜ) from Eq.symm
      (eq_univ_of_forall (fun x => by
        by_cases h : x.1 ∈ f '' U; exact Or.inl (image_subset_range _ _ h); exact Or.inr h))]
    exact j.union_of_isClosed m (h.isClosed_range.preimage continuous_fst) (o.isClosed_compl.preimage continuous_fst)
  have k' : ∀ x, x ∉ U → ∀ t, p.inverse.move t x = x :=
    fun x m t => (p.move t).symm_apply_eq.mpr (k x m t).symm
  let b : AmbientIsotopy M := {
    move := fun t => {
      toFun := fun x => P p (x, t)
      invFun := fun x => P p.inverse (x, t)
      left_inv := fun x => by
        by_cases w : x ∈ range f
        · obtain ⟨y, rfl⟩ := w; dsimp only; rw [fP, fP, AmbientIsotopy.inverse, Homeomorph.symm_apply_apply]
        dsimp only; rw [nP _ _ _ w, nP _ _ _ w]
      right_inv := fun x => by
        by_cases w : x ∈ range f
        · obtain ⟨y, rfl⟩ := w; dsimp only; rw [fP, fP, AmbientIsotopy.inverse, Homeomorph.apply_symm_apply]
        dsimp only; rw [nP _ _ _ w, nP _ _ _ w]
      continuous_toFun := (cP _ k).comp (Continuous.prodMk_left _)
      continuous_invFun := (cP _ k').comp (Continuous.prodMk_left _) }
    continuous_forward := cP _ k
    continuous_inverse := cP _ k' }
  exact ⟨b, fP p, fun x h t => uP p k t x h⟩

/-- Non-overlapping motions on a family. Could relax to interior disjointness with extra
end checks. -/
theorem extend_disjoint_family {n : ℕ} (f : Fin n → S → M) {U : Set S}
    (k : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (h : ∀ i, IsClosedEmbedding (f i)) (o : ∀ i, IsOpen (f i '' U))
    (p : AmbientIsotopy S) (b : ∀ x, x ∉ U → ∀ t, p.move t x = x)
    (iP : p.move 0 = Homeomorph.refl _) : ∃ q : AmbientIsotopy M,
      (∀ i t x, q.move t (f i x) = f i (p.move t x)) ∧
      (∀ x, x ∉ ⋃ i, f i '' U → ∀ t, q.move t x = x) ∧ q.move 0 = Homeomorph.refl _ := by
  choose u a d using fun i => extend_supported (f := f i) (h i) (o i) p b
  have H (J : Finset (Fin n)) : ∃ q : AmbientIsotopy M,
      (∀ i ∈ J, ∀ t x, q.move t (f i x) = f i (p.move t x)) ∧
      ∀ x, x ∉ ⋃ i ∈ J, f i '' U → ∀ t, q.move t x = x := by
    induction J using Finset.induction with
    | empty =>
      refine ⟨AmbientIsotopy.constant (Homeomorph.refl _), ?_, fun x h t => rfl⟩; simp
    | insert e l g y =>
      obtain ⟨r, B, K⟩ := y; refine ⟨r.trans (u e), ?_, ?_⟩
      · intro i w t x; rcases Finset.mem_insert.mp w with rfl|b
        · change (u _).move _ (r.move _ _) = _; rw [K _ ?_, a i]
          intro m; obtain ⟨j, j'⟩ := mem_iUnion.mp m; obtain ⟨h', l⟩ := mem_iUnion.mp j'
          exact disjoint_left.mp (k (show j ≠ i from by rintro rfl; contradiction))
            (image_subset_range _ _ l) (mem_range_self _)
        change (u _).move _ (r.move _ _) = _; rw [B i b, d]; intro a'
        exact disjoint_left.mp (k (show e ≠ i from by rintro rfl; contradiction))
          (image_subset_range _ _ a') (mem_range_self _)
      intro x w t; change (u _).move _ (r.move _ _) = _; rw [K _ ?_, d e _ ?_]
      · exact fun h => w (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨Finset.mem_insert_self .., h⟩⟩)
      · intro h; apply w; obtain ⟨i, h⟩ := mem_iUnion.mp h; obtain ⟨b, x⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_insert_of_mem b, x⟩⟩
  obtain ⟨q, qP, fP⟩ := H Finset.univ; simp only [Finset.mem_univ, true_imp_iff,
    iUnion_true] at qP fP
  refine ⟨q, qP, fP, Homeomorph.ext fun x => ?_⟩
  by_cases u : x ∈ ⋃ i, f i '' U
  · obtain ⟨i, y,-, rfl⟩ := mem_iUnion.mp u
    rw [qP, iP]; rfl
  exact fP x u 0

end
end GeometricTopology.AmbientIsotopy

end

end OAI
