module

import OAI.NumberTheory.Langlands.AG.SheafBasic
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal

/-!
# Detecting cartesian squares
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma perfect_cartesian {U Z : Space k}
    [Zariski X] [Zariski Y] [Zariski Z] [Zariski U]
    [PerfectLocal p X] [PerfectLocal p Y] [PerfectLocal p Z] [PerfectLocal p U]
    {a : U ⟶ X} {b : U ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}
    (e : a ≫ c = b ≫ d)
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) y,
      c.app x = d.app y → ∃! u, a.app u = x ∧ b.app u = y) :
    IsPullback a b c d := by
  have : IsIso (pb.lift a b e) := by
    apply PerfectEquiv.isIso (p := p)
    intro A _
    constructor
    · intro u t q
      exact (h A _ _ (congrArg (·.app u) e)).unique ⟨rfl,rfl⟩
        ⟨congrArg (pb.fst ..).app q.symm,congrArg (pb.snd ..).app q.symm⟩
    · rintro ⟨⟨x,y⟩,q⟩
      obtain ⟨u,rfl,rfl⟩ := (h A x y q).exists
      exact ⟨u,rfl⟩
  have w : IsPullback (pb.lift a b e) b (pb.snd ..) (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  exact w.paste_horiz (pb.isPullback ..)

end OAI.NumberTheory.Langlands.AG
