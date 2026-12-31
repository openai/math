module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
public import OAI.NumberTheory.Langlands.AG.OpenGCD
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import Mathlib.RingTheory.PicardGroup

/-! GCD affines. -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space
variable {k : Type} [CommRing k] {X Y : Space k} {B : CommAlgCat.{0} k}

@[expose] public def GCDAffine (X : Space k) : Prop :=
  ∃ A : CommAlgCat.{0} k, (Nontrivial A → IsDomain A ∧ IsGCDMonoid A) ∧
    Nonempty (Spec A ≅ X)

public lemma GCDAffine.openImm {f : X ⟶ Y} (y : GCDAffine Y)
    (h : OpenImm f) (hx : IsAffine X) : GCDAffine X := by
  obtain ⟨A,t,⟨a⟩⟩ := y
  obtain ⟨B,⟨b⟩⟩ := hx
  refine ⟨B,?_,⟨b⟩⟩
  obtain ⟨g,e⟩ := Spec.map_surjective (b.hom ≫ f ≫ a.inv)
  intro _
  obtain ⟨_,_⟩ := t (RingHom.domain_nontrivial g.hom.toRingHom)
  exact OpenGCD.preserve (f := g) (by
    rw [e]
    exact (OpenImm.of_isIso _).comp (h.comp (OpenImm.of_isIso _)))

private lemma inv_line (L : QC.Line X) (x : X B) :
    Module.Invertible B (L.sheaf.obj x) :=
  Module.Invertible.right (M := L.dual.sheaf.obj x) (QC.appEquiv L.evalIso x)

public lemma gcdFrame (L : QC.Line X) (x : X B)
    (h : Nontrivial B → IsDomain B ∧ IsGCDMonoid B) :
    Nonempty (L.Frame x) := by
  rcases subsingleton_or_nontrivial B with e|e
  · have : Subsingleton (L.sheaf.obj x) :=
      Module.subsingleton B _
    exact ⟨⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  obtain ⟨_,_⟩ := h e
  have := inv_line L x
  obtain ⟨t⟩ : Nonempty (L.sheaf.obj x ≃ₗ[B] B) :=
    CommRing.Pic.mk_eq_one_iff.mp (Subsingleton.elim _ _)
  exact ⟨⟨t⟩⟩

end OAI.NumberTheory.Langlands.AG
