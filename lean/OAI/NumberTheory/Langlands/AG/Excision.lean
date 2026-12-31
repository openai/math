module

public import OAI.NumberTheory.Langlands.AG.IsEnvelope.Envelope
public import OAI.NumberTheory.Langlands.AG.Pick

/-!
# Excision for operations at an envelope: interface

Restriction of a branch operation to its picked locus is an isomorphism.
This is meant for positive characteristic Chow theory.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

class BranchExcisionAPI : Prop where
  proper {Z X : Space k} {f : Z ⟶ X} : Branch f → BProper f

  /-- The pick map is a bijection. Slightly more generally, for any B-representable
  correspondence factoring through the mark. -/
  bijective {Z E X : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X}
      (h : IsEnvelope f i p)
      {W : Space k} (a : W ⟶ Z) {g : W ⟶ X} {j : W ⟶ E}
      (e : a ≫ i = j) (w : j ≫ p = g) (hg : BRep g) :
    Function.Bijective (fun α : Op g => α.pick w)
  degree {Z E X : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X}
      (h : IsEnvelope f i p)
      {W : Space k} (a : W ⟶ Z) {g : W ⟶ X} {j : W ⟶ E}
      (e : a ≫ i = j) (w : j ≫ p = g) (hg : BRep g) (α : Op g) (n : ℤ) :
    (α.pick w).HasDegree n ↔ α.HasDegree n

  /-- For use e.g. in an affine étale neighborhood of the envelope.
  The exact-support hypothesis only needs to be checked on a closed representative. -/
  locus_excision {Z E B : Space k} {i : Z ⟶ E} {j : Z ⟶ B} {c : B ⟶ E}
      (hi : ClosedImm i) (r : IsPullback (𝟙 _) j i c) (hc : BSmooth c 0)
      {s : Set E.Pt} (hs : Set.range (ptMap i) = s) :
    Function.Bijective fun α : Op (locus.incl s) => α.base (locus.pb c s).flip

alias Branch.bproper := BranchExcisionAPI.proper

variable {k} [BranchExcisionAPI k] {Z E X : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X}

lemma IsEnvelope.bijective_pick (h : IsEnvelope f i p) :
    Function.Bijective (fun α : Op f => α.pick h.w) :=
  BranchExcisionAPI.bijective h (𝟙 _) (Category.id_comp i) h.w h.branch.bproper.rep

lemma IsEnvelope.degree_pick (h : IsEnvelope f i p) (α : Op f) (n : ℤ) :
    (α.pick h.w).HasDegree n ↔ α.HasDegree n :=
  BranchExcisionAPI.degree h (𝟙 _) (Category.id_comp i) h.w h.branch.bproper.rep ..

end OAI.NumberTheory.Langlands.AG
