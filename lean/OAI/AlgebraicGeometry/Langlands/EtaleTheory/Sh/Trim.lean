module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Beam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSupport

/-!
# Boundary quotient by open cut
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site
namespace Sh

variable {S : Site} {X U : Spc} {j : U ⟶ X}

abbrev rim (A : Sh S X) (hj : S.Chart j) : Sh S X :=
  (A.cutSub hj).quot

abbrev toRim (A : Sh S X) (hj : S.Chart j) : A.Hom (A.rim hj) :=
  (A.cutSub hj).π

lemma rim_ses (A : Sh S X) (hj : S.Chart j) :
    SES (A.uncut hj) (A.toRim hj) :=
  (A.cutSub hj).ses

lemma rim_hit (A : Sh S X) (hj : S.Chart j) {p : S.Pt X} (hp : p.Hit j) :
    Subsingleton ((A.rim hj).pt p) := by
  obtain ⟨p,rfl⟩ := hp
  have s := A.rim_ses hj (p.map j)
  have z y : (A.toRim hj).pt (p.map j) y = 0 :=
    (s.2 y).mpr ((A.pull_uncut hj p).surjective y)
  constructor
  intro x y
  obtain ⟨x,rfl⟩ := s.3 x
  obtain ⟨y,rfl⟩ := s.3 y
  exact (z x).trans (z y).symm

lemma rim_blank (A : Sh S X) (hj : S.Chart j) : ((A.rim hj).pull j).Blank :=
  fun p => A.rim_hit hj (p.hit j)

variable {A : Sh S X}

lemma Killed.rim {m} (k : A.Killed m) (hj : S.Chart j) : (A.rim hj).Killed m :=
  k.of_surjective (A.cutSub hj).surjective

lemma Constructible.rim [S.Generic] (h : A.Constructible) (hj : S.Chart j) :
    (A.rim hj).Constructible :=
  h.quotient _ (A.cutSub hj).surjective

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
