module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Paired sums of subobjects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject

variable {C : Type*} [Category* C] [Abelian C]

lemma BinSum.subobj_iSup [SharedCat.SubobjectComplete C] {I : Sort*}
    {A B : C} (s : BinSum A B) (U : I → Subobject A) (V : I → Subobject B) :
    s.subobj (⨆ i, U i) (⨆ i, V i) = ⨆ i, s.subobj (U i) (V i) := by
  simp only [BinSum.subobj, push_iSup, iSup_sup_eq]

namespace P3.Paired
variable (X : Pair C ℤ)

abbrev Pair.totals (U : ∀ i, Subobject (X.R i)) (i : ℤ) :
    Subobject (X.complex.X i) :=
  (std X.R).total U i

lemma Pair.totals_mono : Monotone X.totals :=
  fun _ _ h i => (std X.R i).subobj_mono (h _) (h _)

lemma Pair.totals_iSup [SharedCat.SubobjectComplete C] {I : Sort*}
    (U : I → ∀ i, Subobject (X.R i)) (i : ℤ) :
    X.totals (⨆ j, U j) i = ⨆ j, X.totals (U j) i := by
  simp only [Pair.totals, Sums.total, iSup_apply, BinSum.subobj_iSup]

variable {X}

lemma Stable.isSub {U : ∀ i, Subobject (X.R i)} (h : Stable X U) :
    X.complex.IsSub (X.totals U) :=
  .mkUp fun i => by rw [Pair.complex_d]; exact h.pass.d _ _

lemma Pair.totals_map {Y : Pair C ℤ}
    {U : ∀ i, Subobject (X.R i)} {V : ∀ i, Subobject (Y.R i)}
    {f : X ⟶ Y} (h : ∀ i, MapsTo (f.f i) (U i) (V i)) (i : ℤ) :
    MapsTo (((Pair.complexFunctor C ℤ).map f).f i)
      (X.totals U i) (Y.totals V i) :=
  ((std X.R i).mapsTo_map (std Y.R i)).mpr ⟨h _, h _⟩

end P3.Paired
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
