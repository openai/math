module

public import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Measuring boxes at one width
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Scalar

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {d e : Type} [Fintype d] [Fintype e]
variable {R : Arith} {s : Scalar R} {D : Set (Width d)}
variable {A : Diagram d R.B} {B : Diagram e R.B}
variable {W : Width (d ⊕ e)} {r b : ℝ}

@[expose] public def Stature (s : Scalar R) (D : Set (Width d))
    (A : Diagram d R.B) (B : Diagram e R.B) (W : Width (d ⊕ e)) (r b : ℝ) : Prop :=
  ∃ Z, IsBox s.target (tensorBi _) D Set.univ A B Z ∧
    brank (Z W) = r ∧ bdeg (Z W) = b

namespace Stature

variable (h : s.Stature D A B W r b)
include h

public lemma congr {A' B'} (i : A.IsoOn A' D) (j : B.IsoOn B' Set.univ) :
    s.Stature D A' B' W r b :=
  let ⟨Z,g,k⟩ := h; ⟨Z,g.congr i j,k⟩

variable {X : R.B}

public lemma right (v : s.Valid) (a : brank X = 1) (c : bdeg X = 0) :
    s.Stature D A (B.post (tRight X)) W r b := by
  obtain ⟨Z,g,k,l⟩ := h
  refine ⟨_,g.tRight v.effective s.preservesTensor X, ?_⟩
  change brank (Z W ⊗ₒ X) = _ ∧ bdeg (Z W ⊗ₒ X) = _
  simp [a,c,k,l]

public lemma left (v : s.Valid) (a : brank X = 1) (c : bdeg X = 0) :
    s.Stature D (A.post (tRight X)) B W r b := by
  obtain ⟨Z,g,k,l⟩ := h
  refine ⟨Z.post (tLeft X), IsBox.congr ?_ (A.iso_braid D X) .refl, ?_⟩
  · apply (isBox_pre (G' := AF.id R.B) (B := B)).mp
    apply (g.post v.effective (s.preservesTensor.left X)).change
    exact ⟨fun _ _ => (tAssoc X _ _).symm, fun _ _ => tAssoc_inv_nat _ _ _⟩
  · change brank (X ⊗ₒ Z W) = _ ∧ bdeg (X ⊗ₒ Z W) = _
    simp [a,c,k,l]

public lemma equal [Division.Laws] [PencilExtension.{0}] (v : s.Valid) (hd : IsDomain D)
    (hw : W ∈ joint D Set.univ) {Z}
    (g : IsBox s.target (tensorBi _) D Set.univ A B Z) :
    brank (Z W) = r ∧ bdeg (Z W) = b := by
  obtain ⟨Y,j,k,l⟩ := h
  obtain ⟨i⟩ := (g.unique j v.effective hd .univ).app hw
  exact ⟨(brank_iso i).trans k,(bdeg_iso i).trans l⟩

end Stature
end OAI.NumberTheory.Langlands.ED.Scalar
