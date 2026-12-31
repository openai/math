module

public import OAI.NumberTheory.Langlands.Derived.Localization.Vanishing
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-! Null in the quotient iff acyclic in the effaceability sense. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}} {C D : TriCat.{0}}

variable [Abel A] {i : A ⥤ C} [i.Additive] {F : C ⥤ D} [F.Additive]

theorem Localization.kill (L : Localization i F) (T) :
    IsZero (F.obj T) ↔ ∀ n, Eff i (C.shift T n) := by
  refine ⟨fun h => L.eff (L.isZero_iff.mp h), fun ht => ?_⟩
  let P (Y : C) := ∀ n, Eff i (C.shift Y n)
  have a : C.Stable P := L.thick.toStable
  let Q (X : C) := ∀ Y, P Y → ∀ f : F.obj X ⟶ F.obj Y, f = 0
  have b : C.Stable Q := by
    apply TriCat.Stable.of_susp
    · exact fun _ _ _ => (L.exact.isZero (isZero_zero _)).eq_of_src ..
    · intro X X' s
      constructor
      · intro q Y h
        exact ((s.map L.exact).hom_zero ((C.shift_one Y).map L.exact)).mp
          (q _ ((a.susp (C.shift_one Y)).mpr h))
      · intro q Y h
        exact ((s.map L.exact).hom_zero ((C.shift_neg_one Y).map L.exact)).mpr
          (q _ ((a.susp (C.shift_neg_one Y)).mp h))
    · exact fun e x z Y h => (e.map L.exact).left (x Y h) (z Y h)
  have c : Q T := L.generates _ b (fun X Y h => L.orth_of_eff (fun n _ => h n) X) T
  exact (IsZero.iff_id_eq_zero _).mpr (c T ht _)

end OAI.NumberTheory.Langlands.Derived
