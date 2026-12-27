module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Prediction


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Rope.Script
open P3.Paired

variable {P : Config} {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
  {X : Sys P C} {l : X.Laws}
  (s : Script P) (F : Expansion l)

/-- Control the homotopy of `Prediction.routed_relative` moreover by a
fixed sweep operator on cube terms. -/
def Wake (sweep : ℕ → (i j : ℤ) → (F.complex.X i ⟶ F.complex.X j)) : Prop :=
  ∀ {Y : Pair C ℤ} {L : Lines X Y.R} {S : Sums Y.R}
    (_ : s.Realizes Y L)
    (h : s.Prediction F Y L S)
    {Z : CochainComplex C ℤ} (f : F.complex ⟶ Z) {k : ℕ}
    (u : ∀ n, Stencil X k n (Z.X n)) (hf : ∀ n, f.f n = (u n).face F),
    ∃ H : Homotopy f (h.projection ≫ h.via f u hf),
      (∀ i j, H.hom i j = sweep k i j ≫ f.f j) ∧
      ∀ (i j : ℤ) (v : (S j).pt ⟶ Z.X j) (_ : f.f j = h.projection.f j ≫ v),
        H.hom i j = h.projection.f i ≫ (Y.shiftIterHomotopy S (k+1)).hom i j ≫ v

end BSD.P4.Rope.Script

end OAI.NumberTheory.BirchSwinnertonDyer
