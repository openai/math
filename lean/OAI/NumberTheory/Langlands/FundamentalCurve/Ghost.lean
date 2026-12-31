module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CommonQuot
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
public import OAI.NumberTheory.Langlands.Collision

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Separated jets do not clash (categorical core)
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac} {R : Arith} {W : AF C R.B}
    {F G H : AF R.C R.C} {c d e : ℝ}

theorem covers_of_inv {D : Ac} [Abel D] {F : AF C D} {X Y x y}
    {f : Mor X Y} {g : Mor x y} (i : IsoA x (F X)) (j : IsoA y (F Y))
    (h : g ≫ₐ j.hom = i.hom ≫ₐ F.map f) :
    F.Covers i.inv j.inv f g := by
  refine ⟨i.inv_isIso, j.inv_isIso, ?_⟩
  apply j.hom_isIso.monic.cancel.mp
  simp [Mor.seq_assoc, h]

/--
Clash of separated functors, with wires that tensor through the
comparison squares. See `overlap_zero` (uses polarization);
this form uses the kernel presentation of the clash.
-/
theorem clash_zero [IntervalAPI]
    (gen : W.FormGenerates false) (α : AT F G) (β : AT F H)
    (f : F.RightExact) (g : G.RightExact) (h : H.RightExact) (x : Point R)
    (p : IsProbe (fun X => x (F X)) c)
    (q : IsProbe (fun X => x (G X)) d)
    (q' : IsProbe (fun X => x (H X)) e)
    (a : ∀ X, (α.app X).Epic) (b : ∀ X, (β.app X).Epic)
    (sep : SeparatesReadings (fun X => x (G X)) (fun X => x (H X)))
    (move : ∀ X Y, let Z := (W.bundle Y).obj
      ∃ i : IsoA (F (X ⊗ₒ Z)) (F X ⊗ₒ Z), ∃ j : IsoA (G (X ⊗ₒ Z)) (G X ⊗ₒ Z),
      ∃ k : IsoA (H (X ⊗ₒ Z)) (H X ⊗ₒ Z),
        α.app (X ⊗ₒ Z) ≫ₐ j.hom = i.hom ≫ₐ α.app X ▷ₐ Z ∧
        β.app (X ⊗ₒ Z) ≫ₐ k.hom = i.hom ≫ₐ β.app X ▷ₐ Z) :
    ∀ X, x ((α.app X).clash (β.app X)) = 0 := by
  intro T
  rw [x.iso ((a T).clash_pair (b T))]
  refine overlap_zero gen α β f g h x.read p q q' a b sep ?_ T
  intro Y X _
  obtain ⟨i,j,k,hi,hj⟩ := move X Y
  have ex := R.exact_right (W.bundle Y).obj
  dsimp only
  rw [← x.iso ((a _).clash_pair (b _)), ← x.iso ((a _).clash_pair (b _))]
  have e : (tRight _).Covers i.inv j.inv (α.app X) _ :=
    covers_of_inv _ _ hi
  have e' : (tRight _).Covers i.inv k.inv (β.app X) _ :=
    covers_of_inv _ _ hj
  refine (x.iso (e.clash e' ex)).symm.trans ?_
  exact (x.tensor ..).trans (congrArg _ ((x.probe.bundle _).trans (one_mul _)))

end OAI.NumberTheory.Langlands.FundamentalCurve
