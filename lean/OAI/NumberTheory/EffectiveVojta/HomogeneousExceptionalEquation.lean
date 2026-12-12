module

public import OAI.NumberTheory.EffectiveVojta.Problem
public import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
public import OAI.NumberTheory.EffectiveVojta.Poly.Homogenization
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens

/-!
# A homogeneous equation for the exceptional set

When the source patches are the standard patches of the given projective
embedding, `Cut.homogeneous` converts the solver output to a homogeneous
polynomial by primitive recursion. Its zero locus on the variety equals
the exceptional set, including the entire complement of the chosen patch.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace ProjectiveEmbedding

/-- The homogeneous equation defines exactly the exceptional set for
the patch and polynomial, whether or not the cut is successful. -/
theorem cuts_homogenizeAndExtend (e : ProjectiveEmbedding π) (α : K) (i : Fin e.n) (p : Poly) :
    e.Cuts ((e.patch i).outside α p : Set X)ᶜ [(p.homogenizeAndExtend i).val α e.n] := by
  have hom := p.homogeneous_homogenizeAndExtend i α e.n
  refine ⟨by simpa using Exists.intro _ hom, ?_⟩
  intro F _ x u hu
  let r := (π.pt x).toRingHom
  let := r.toAlgebra
  have base : π.pt x = Sp.pt (algebraMap K F) := (Sp.pt_toRingHom _).symm
  rw [Set.mem_compl_iff, SetLike.mem_coe, (e.patch i).mem_outside _ _ base,
    List.forall_mem_singleton]
  change (¬ (_ ∧ p.eval (r α) ((e.patch i).coord x) ≠ 0)) ↔
    ((p.homogenizeAndExtend i).val α e.n).eval₂ r u = 0
  by_cases hx : x.support ∈ (e.patch i).U
  · -- On the patch: use homogeneity to rescale to the patch coordinates.
    have hn := ((hu.mem_patch_iff i).mp hx).ne_zero
    let v : Fin e.n → F := (e.patch i).ev x
    have he : ((p.homogenizeAndExtend i).val α e.n).eval₂ r u =
        u i ^ (p.maxLength + 1) * ((p.homogenizeAndExtend i).val α e.n).eval₂ r v :=
      PSpace.hom_eval_scale hom (MvPolynomial.eval₂Hom _ _) (MvPolynomial.eval₂Hom _ _) _
        (by simp) (by intro j; simpa using (hu.mul_patch_ev hx j).symm)
    rw [and_iff_right hx, not_ne_iff, he, mul_eq_zero,
      or_iff_right (pow_ne_zero _ hn), ← Poly.eval_ofFn',
      Poly.eval_homogenizeAndExtend_of_one (u := v) (i := i) _ _ (patch_ev_self hx)]
    rfl
  · -- Off the patch: both sides true.
    have hi : u i = 0 := by simpa [hu.mem_patch_iff, isUnit_iff_ne_zero] using hx
    exact iff_of_true (fun h => hx h.1)
      (by rw [← Poly.eval_ofFn', Poly.eval_homogenizeAndExtend_of_zero _ _ hi])

end ProjectiveEmbedding

/-- Output postprocessor for either theorem mode on standard patches. -/
@[expose] def Cut.homogeneous (d : Cut) : Poly :=
  d.2.homogenizeAndExtend d.1

theorem Cut.primrec_homogeneous : Primrec Cut.homogeneous :=
  Poly.primrec_homogenizeAndExtend.comp Primrec.snd Primrec.fst

/-- Correctness of the postprocessor. -/
theorem Problem.Solved.homogeneous {P : Problem} {α : P.K} {d : Cut} {C : ℤ}
    (h : P.Solved α d C) (e : ProjectiveEmbedding P.π) (he : P.patches = e.patches) :
    ∃ Z, e.Cuts Z [d.homogeneous.val α e.n] ∧ IsClosed Z ∧ Z ≠ Set.univ ∧ P.Correct Z C := by
  obtain ⟨p, hp, h⟩ := h
  rw [he, ProjectiveEmbedding.patches, List.getElem?_ofFn] at hp
  split at hp
  · rename_i hi
    cases hp
    exact ⟨_, e.cuts_homogenizeAndExtend α ⟨_, hi⟩ d.2, h⟩
  · contradiction

end OAI.NumberTheory.EffectiveVojta
