module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Floats
public import OAI.NumberTheory.Langlands.PicardLoc

/-!
# Prolongation compatibility from finite point census
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open LocalWeil

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

def Serves (s : Set (FinPrint K)) (f : ZF K ι →ₜ* IdeleClass F) : Prop :=
  ∀ (v : FinPlace F) (l : ClosureHom F v.Comp), l.base = algebraMap F v.Comp →
    ∀ y ∈ s, y.At ι v → (∀ a, y.abv a = ‖l.bar (ι.bar a)‖) →
      ∀ z, ZF.subtype K ι z ∈ y.D →
        ∀ w, ZF.gal K ι z = l.galMap (toGalois _ w) →
          f z = IdeleClass.single v (classArith _ w)

theorem isPicardMap_iff [Stabilizers K] [StabProjection K]
    (f : ZF K ι →ₜ* IdeleClass F) : IsPicardMap f ↔ Serves ι (fins K) f := by
  constructor
  · rintro h v l hl _ ⟨x, _, _, rfl⟩ at' e z hz w hw
    let P : Prolong K ι v := ⟨x, (FinPrint.at_iff ..).mp at', l, hl, e⟩
    let a : P.D := ⟨z, hz⟩
    rw [← (P.toWeil_eq_iff a w).mpr hw]
    exact h.apply P a
  · intro h v P a
    exact h v P.loc P.loc_base _ (FinPrint.mem _ _ P.place)
      ((FinPrint.at_iff ..).mpr P.place) P.abv a a.2 _ ((P.toWeil_eq_iff ..).mp rfl)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
