module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationRules.Tensor
public import OAI.AlgebraicGeometry.ZilberPink.Availability.WeightGauge
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.FilteredComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# Bounds for realizations on subobjects and quotients
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Function PeriodBounds.MarkedSystems.FormalFlags
open scoped LaurentSeries

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {p : V → Prop} {R : Diagram}

namespace InductionSystem

def realizationClosure (C : InductionSystem R p) [Alcove p] (r : C.Rules) : RealizationClosure R where
  LR := C.LR
  CR := C.CR
  lr_unit := r.unitReal.forget
  lr_tensor a b := a.tensor b r
  lr_dual a := a.dual r
  lr_good a := a.good r
  lr_plus := LR.plus
  lr_map hf hs a := a.map hf hs
  lr_comap hf hi a := a.comap hf hi
  cr_good a := a.good r
  cr_plus := CR.plus
  cr_map _ hf hs a := a.map hf hs
  cr_comap _ hf hi a := a.comap hf hi
  sp h a := a.sp h

end InductionSystem

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

section

variable [Alcove p] {x : Vˣ}
variable {D : GL I V} {E : GL J V} {f : Matrix J I ℚ}

lemma Matches.map {W : ModuleFlag ℚ I} (a : Matches p x W D) (hx : 1 ≤ x.val)
    (desc : Descend p D E (f.map (Rat.castHom V))) : Matches p x (W.map f) E := by
  have g := a.good.map ((surjective_mulVec_map_iff ..).mp desc.surj)
  obtain ⟨_,b⟩ := exists_matches (p := p) x g
  exact b.congr ((a.descend b hx rfl).like desc (.refl _))

lemma Matches.comap {W : ModuleFlag ℚ J} (b : Matches p x W E) (hx : 1 ≤ x.val)
    (inh : Inherit p D E (f.map (Rat.castHom V))) : Matches p x (W.comap f) D := by
  have g := b.good.comap ((injective_mulVec_map_iff ..).mp inh.inj)
  obtain ⟨_,a⟩ := exists_matches (p := p) x g
  exact a.congr ((a.inherit b hx rfl).like inh (.refl _))

lemma matches_zero (x : Vˣ) : Matches p x (ModuleFlag.jump 0 : ModuleFlag ℚ I) 1 := by
  rw [jump_framed, ← Units.val_one, ← weightDiag_zero (i := I) (z := x), ← stamped.one]
  exact matches_framed _ _ _

end

namespace InductionSystem

/-- Abstract gauge cost regime. -/
structure Tariff (p : V → Prop) where
  x : Vˣ
  le : 1 ≤ x.val
  cost : ℕ → V → Prop
  add (d) : AddCut (cost d)
  one : OneCut (cost 0)
  mono {d e} (h : d ≤ e) : BoundLE (cost d) (cost e)
  mul (d e) : MulTo (cost d) (cost e) (cost (d+e))
  absorb (d) : MulTo p (cost d) (cost d)

variable (C : InductionSystem R p) (t : Tariff p)

/-- Realization with gauge control (low points and overall cost). -/
def Focus (low : Set R.Pick) (d : ℕ)
    (X : ComparisonFamily R I) (F : ModuleFlag R.K⸨X⸩ I) (W : R.Pick → ModuleFlag ℚ I) : Prop :=
  ∃ D, C.LReal X F D ∧ (∀ l, Both (t.cost d) (D l)) ∧
    ∀ l ∈ low, Matches p t.x (W l) (D l)

attribute [local instance] Tariff.add Tariff.one Tariff.mul Tariff.absorb

def realizationRules [Alcove p] (r : C.Rules) : RealizationRules R where
  toRealizationClosure := C.realizationClosure r
  See := C.Focus t
  see_lr := by
    rintro _ _ _ _ _ _ _ _ ⟨_,a, -⟩
    exact a.forget
  see_weaken := by
    rintro _ _ _ _ _ _ _ _ _ _ ⟨_,a,h,m⟩ sub le
    exact ⟨_,a,fun l => (h l).relax (t.mono le),fun l hl => m l (sub hl)⟩
  see_unit _ := ⟨_,r.unitReal,fun _ => Both.one,fun _ _ => matches_zero t.x⟩
  see_sum := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_,a,h,m⟩ ⟨_,b,j,n⟩
    exact ⟨_,a.plus b,fun l => (h l).sum (j l),fun l hl => (m l hl).sum (n l hl)⟩
  see_tensor := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_,a,h,m⟩ ⟨_,b,j,n⟩
    exact ⟨_,a.tensor b r,fun l => (h l).tens (j l),fun l hl => (m l hl).tens (n l hl)⟩
  see_dual := by
    rintro _ _ _ _ _ _ _ _ ⟨_,a,h,m⟩
    exact ⟨_,a.dual r,fun l => (h l).dual,fun l hl => (m l hl).dual⟩
  see_map := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ g epi ⟨D,a,h,m⟩
    choose E e using fun l => exists_descend p (D l)
      ((surjective_mulVec_map_iff _ (Rat.castHom V)).mpr ((g.msurj l).mpr epi))
    exact ⟨E, a.map g epi e, fun l => (e l).bound_rat (h l),
      fun l hl => (m l hl).map t.le (e l)⟩
  see_comap := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ g mono ⟨E,a,h,m⟩
    choose D e using fun l => exists_inherit p (E l)
      ((injective_mulVec_map_iff _ (Rat.castHom V)).mpr ((g.minj l).mpr mono))
    exact ⟨D, a.comap g mono e, fun l => (e l).bound_rat (h l),
      fun l hl => (m l hl).comap t.le (e l)⟩

end InductionSystem
end OAI.AlgebraicGeometry.ZilberPink.Availability
