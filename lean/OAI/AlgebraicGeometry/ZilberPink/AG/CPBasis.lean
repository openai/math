module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPPolyLift
public import OAI.AlgebraicGeometry.ZilberPink.AG.CPPatch
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Basis of projective homogeneous opens
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace

variable {I : Type} [Finite I]
variable {X : Type} [Var X]

open MvPolynomial

variable {s : Set X} {x : X} {j : X → CP I}

lemma Imm.cpD_basis (hj : Imm j) (hs : ZO s) (hx : x ∈ s) :
    ∃ (p : MvPolynomial I ℂ) (d : ℕ), 0 < d ∧ p.IsHomogeneous d ∧
      j x ∈ cpD p ∧ j ⁻¹' cpD p ⊆ s := by
  obtain ⟨i,hi⟩ := exists_inChart (j x)
  have : Fact (ZLC (j ⁻¹' patch i)) := ⟨(hj.morph.zo_patch i).zlc⟩
  obtain ⟨p,hp,k⟩ := (hj.patchMap (i := i)).sep_poly
    (hs.compl.preimage morph_val) (x := ⟨x,hi⟩) (not_not.mpr hx)
  refine ⟨_,_,by simp,homog_cpLift i (p := p) le_rfl,(mem_cpD_cpLift le_rfl).mpr ⟨hi,hp⟩,?_⟩
  intro y hy
  obtain ⟨hi,hn⟩ := (mem_cpD_cpLift le_rfl).mp hy
  exact not_not.mp (fun h => hn (k ⟨y,hi⟩ h))

lemma Imm.cpD_basis_q [QForm X] (hj : Imm j) (q : QMorph j) (hs : ZO s) (d : Defined s) (hx : x ∈ s) :
    ∃ (p : MvPolynomial I qbar) (d : ℕ), 0 < d ∧ p.IsHomogeneous d ∧
      j x ∈ cpD p ∧ j ⁻¹' cpD p ⊆ s := by
  obtain ⟨i,hi⟩ := exists_inChart (j x)
  have : Fact (ZLC (j ⁻¹' patch i)) := ⟨(hj.morph.zo_patch i).zlc⟩
  have : Fact (Defined (j ⁻¹' patch i)) := ⟨q.defined_patch i⟩
  obtain ⟨p,hp,k⟩ := (hj.patchMap (i := i)).sep_poly_q q.patchMap
    (hs.compl.preimage morph_val) (d.compl.preimage qmorph_val) (x := ⟨x,hi⟩) (not_not.mpr hx)
  refine ⟨_,_,by simp,homog_cpLift i (p := p) le_rfl,(mem_cpD_cpLift le_rfl).mpr ⟨hi,hp⟩,?_⟩
  intro y hy
  obtain ⟨hi,hn⟩ := (mem_cpD_cpLift le_rfl).mp hy
  exact not_not.mp (fun h => hn (k ⟨y,hi⟩ h))

attribute [local instance high] zar

private lemma cpEq_aux {R : Type} [CommSemiring R] [Algebra R ℂ] (hj : Morph j)
    (h : ∀ x ∈ sᶜ, ∃ (p : MvPolynomial I R) (d : ℕ), 0 < d ∧ p.IsHomogeneous d ∧
      j x ∈ cpD p ∧ j ⁻¹' cpD p ⊆ sᶜ) :
    ∃ P : Finset (MvPolynomial I R), (∀ p ∈ P, ∃ d, 0 < d ∧ p.IsHomogeneous d) ∧
      ∀ x v, Rep (j x) v → (x ∈ s ↔ ∀ p ∈ P, aeval v p = 0) := by
  classical
  choose p d hd hm hp k using (fun x : ↥(sᶜ) => h x x.property)
  obtain ⟨t,ht⟩ := (TopologicalSpace.NoetherianSpace.isCompact sᶜ).elim_finite_subcover
    (fun i => j ⁻¹' cpD (p i)) (fun _ => (zo_cpD _).preimage hj)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hp ⟨x,hx⟩⟩)
  refine ⟨t.image p, ?_, fun x v hv => ?_⟩
  · intro _ h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,hd i,hm i⟩
  · simp only [Finset.forall_mem_image]
    constructor
    · intro hx i _
      by_contra hn
      exact k i ((mem_cpD (hm i) hv).mpr hn) hx
    · intro hx
      by_contra hn
      obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (ht hn)
      exact (mem_cpD (hm i) hv).mp h (hx hi)

lemma ZC.cpEquations (hs : ZC s) (hj : Imm j) :
    ∃ P : Finset (MvPolynomial I ℂ), (∀ p ∈ P, ∃ d, 0 < d ∧ p.IsHomogeneous d) ∧
      ∀ x v, Rep (j x) v → (x ∈ s ↔ ∀ p ∈ P, aeval v p = 0) :=
  cpEq_aux hj.morph (fun _ => hj.cpD_basis hs.compl)

lemma ZC.cpEquations_q [QForm X] (hs : ZC s) (d : Defined s) (hj : Imm j) (q : QMorph j) :
    ∃ P : Finset (MvPolynomial I qbar), (∀ p ∈ P, ∃ d, 0 < d ∧ p.IsHomogeneous d) ∧
      ∀ x v, Rep (j x) v → (x ∈ s ↔ ∀ p ∈ P, aeval v p = 0) :=
  cpEq_aux hj.morph (fun _ => hj.cpD_basis_q q hs.compl d.compl)

end OAI.AlgebraicGeometry.ZilberPink.AG
