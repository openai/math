module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceAbs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Inc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals.RemovalsContract
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TintAbsolute

/-!
# Cube exactness from wide removals

For a static cube of wide systems with direction-wise natural
retractions available using no fee at any requested place (fees
elsewhere allowed), band cubes inherit retractions. Hence they are
absolutely exact below top by removal contraction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD


open _root_.CategoryTheory CategoryTheory Limits
open _root_.HomologicalComplex HomologicalComplex

namespace SharedCat

variable {C : Type*} [Category* C]
variable {I : Type*} [LinearOrder I] {J : Finset I}

namespace Removals

lemma absoluteExactAt [Preadditive C] [(cubeFr J).HasCochain C] {X : Subsets J ⥤ C}
    (R : Removals X) (n : ℤ) (hn : n < J.card) :
    AbsoluteExactAt ((cubeFr J).cochain X) n := by
  have h : (cubeFr J).Contractible n (Tint.top Empty.elim X) :=
    R.contractible hn (fun _ _ _ _ _ _ _ => trivial)
  exact (cubeFr J).absolute_of_contractible X h le_rfl

lemma exactAt [Abelian C] {X : Subsets J ⥤ C} (R : Removals X) (n : ℤ) (hn : n < J.card) :
    ((cubeFr J).cochain X).ExactAt n :=
  (R.absoluteExactAt n hn).exactAt

end Removals
end SharedCat

namespace P4.Wide
open SharedCat


variable {V : Type} {C : Type*} [Category* C] [Preadditive C]
variable {I : Type*} {J : Finset I} {X : Subsets J ⥤ Wide V C}

/-- Removal system pays nothing at this place. -/
structure ClearAt (R : Removals X) (v : V) : Prop where
  fits : ∀ ⦃i s t⦄ (h : AddsFr i s t), ((R.r h).localMap v).Fits 1

namespace ClearAt
open Band.Hom

variable {R : Removals X} {v : V} (h : ClearAt R v) (p : Static X)

/-- Specialize removals to this band. -/
def band (k l) : Removals (p.B v k l) where
  r e := ((R.r e).localMap v).app ((h.fits e).refl k) ((h.fits e).refl l)
  retract e := by
    rw [Static.B_map,app_app]
    refine Eq.trans (congr_app (congrArg (·.localMap v) (R.retract e)) _ _) ?_
    exact app_id_self ..
  naturality e e' m := by
    rw [Static.B_map,Static.B_map,app_app,app_app]
    exact congr_app (congrArg (·.localMap v) (R.naturality e e' m)) _ _

end ClearAt
end P4.Wide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
