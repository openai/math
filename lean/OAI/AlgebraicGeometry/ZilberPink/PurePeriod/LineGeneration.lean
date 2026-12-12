module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineTwists
import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Canonical

/-!
# FlagLine generation

Uses the Kodaira-type generation theorem from the prior release,
similarly to `OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Sections`.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Set Filter Topology

open AG OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} (C : SNCModel V) (L : FlagLine s)

private def lamp : Frames C.T where
  frame f x := C.HL L f x ∧ f x ≠ 0
  cover x := ⟨_,C.hl_lineTransition L x,C.lineTransition_ne L x⟩
  ne_zero h := h.2
  persist h := h.1.eventually.and (h.1.eventually_ne h.2)
  ratio h k := h.1.ratio k.1 k.2

private def hyper : Frames C.T where
  frame f x := ∃ i, C.projModel.v x i ≠ 0 ∧ f = fun y => C.projModel.v y i
  cover x :=
    let ⟨i,h⟩ := C.projModel.some x
    ⟨_,i,h,rfl⟩
  ne_zero := by rintro _ _ ⟨i,h,rfl⟩; exact h
  persist := by
    rintro _ _ ⟨i,h,rfl⟩; exact (C.projModel.open_v h).mono fun _ hy => ⟨i,hy,rfl⟩
  ratio := by
    rintro _ _ _ ⟨i,_,rfl⟩ ⟨k,h,rfl⟩; exact C.projModel.ratio h i

private lemma gen (F : Frames C.T) :
    ∀ᶠ d : ℕ in atTop, GeneratedTwist F (hyper C) d := by
  obtain ⟨ω,hω⟩ := FS.reference (ι := C.ι)
  have hs (i) : (hyper C).IsSection (fun x => C.projModel.v x i) := by
    rintro x _ ⟨k,h,rfl⟩
    exact C.projModel.ratio h i
  obtain ⟨hi,hm⟩ := hω _ C.projModel.emb.holImmersion C.projModel.emb.injective _ _ hs C.projModel.rep
  exact high _ F _ hi hm

public lemma plus : ∀ᶠ d : ℕ in atTop, ∀ x, ∃ t, C.LPlus L d t ∧ t x ≠ 0 := by
  filter_upwards [gen C (lamp C L)] with d hd x
  obtain ⟨t,n,h⟩ := hd x
  refine ⟨t,fun y i hi => ?_,n⟩
  exact (h y _ _ ⟨C.hl_lineTransition L y,C.lineTransition_ne L y⟩ ⟨i,hi,rfl⟩).congr
    (.of_forall fun _ => by simp; ring)

public lemma minus : ∀ᶠ d : ℕ in atTop, ∀ x, ∃ t, C.LMinus L d t ∧ t x ≠ 0 := by
  filter_upwards [gen C ((lamp C L).zpow (-1))] with d hd x
  obtain ⟨t,n,h⟩ := hd x
  refine ⟨t,fun y i hi => ?_,n⟩
  exact (h y _ _ ⟨_,⟨C.hl_lineTransition L y,C.lineTransition_ne L y⟩,rfl⟩ ⟨i,hi,rfl⟩).congr
    (.of_forall fun _ => by simp [div_eq_mul_inv]; ring)

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
