module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Divisor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.PrimeCycle
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
public import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Cartier
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Devissage
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Cutting out a prime divisor

In a regular scheme, a codimension one point closure is cut out by a
section of a line bundle. Compatibility with flat monomorphisms.
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}}

namespace AlgebraicGeometry.Scheme.Hom

variable (j : Y ⟶ X) [Flat j] [Mono j]

lemma bijective_mapOs_of_flat_mono (y : Y) : Function.Bijective (j.mapOs y) :=
  (ConcreteCategory.isIso_iff_bijective _).mp (j.isIso_stalkMap_of_flat_mono y)

include j in
lemma regular_of_flat_mono (reg : ∀ x, IsRegularLocalRing (X.Os x)) (y : Y) :
    IsRegularLocalRing (Y.Os y) :=
  IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective _ (j.bijective_mapOs_of_flat_mono y))

lemma coheight_of_flat_mono (y : Y) : Order.coheight (j y) = Order.coheight y := by
  apply WithBot.coe_injective
  rw [← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _ (j.bijective_mapOs_of_flat_mono y))

lemma le_of_flat_mono {y z : Y} (h : j y ≤ j z) : y ≤ z := by
  obtain ⟨w,le,e⟩ := Flat.generalizingMap j h
  exact (j.injective e) ▸ le

def liftPrime (p : Y.PrimeDiv) : X.PrimeDiv :=
  ⟨j p, (j.coheight_of_flat_mono _).trans p.property⟩

end AlgebraicGeometry.Scheme.Hom

namespace OAI.NumberTheory.Transcendence.LineBundle

open Scheme IsLocalRing OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass Scheme.IdealSheafData

/-- Section vanishing simply at a prime and nowhere else in codimension one.
We record the stronger condition of no additional set-theoretic support. -/
structure CutsPrime (L : X.Line) (s : X.Raw) (p : X.PrimeDiv) : Prop where
  reg : L.Reg s
  prime : Ideal.span {s p} = maximalIdeal (X.Os p)
  unit : ∀ x : X, ¬ x ≤ p → IsUnit (s x)

lemma CutsPrime.of_span {L : X.Line} {s : X.Raw} (hs : L.Reg s) {p : X.PrimeDiv}
    (span : ∀ x, (pointIdeal (p : X)).stalk x = Ideal.span {s x}) :
    L.CutsPrime s p where
  reg := hs
  prime := (span _).symm.trans (point_self (p : X))
  unit x hx := by
    rw [← Ideal.span_singleton_eq_top, ← span]
    by_contra ne
    have := (mem_support_iff_stalk_ne_top _).mpr ne
    rw [support_pointIdeal] at this
    exact hx (specializes_iff_mem_closure.mpr this)

theorem exists_cutsPrime [IsLocallyNoetherian X]
    (reg : ∀ x, IsRegularLocalRing (X.Os x)) (p : X.PrimeDiv) :
    ∃ (L : X.Line) (s : X.Raw), L.CutsPrime s p := by
  obtain ⟨L,s,hs,e⟩ := (OAI.AlgebraicGeometry.FunctionFieldBSD.Fld.cartier reg p p.property).exists_line
  exact ⟨L,s,.of_span hs e⟩

variable (j : Y ⟶ X) [Flat j] {L : X.Line} {s : X.Raw}

lemma CutsPrime.pull [Mono j] (p : Y.PrimeDiv)
    (h : L.CutsPrime s (j.liftPrime p)) :
    (j.lineMap L).CutsPrime (j.rawMap s) p where
  reg := h.reg.pull j
  prime := by
    have hp : Ideal.span {s (j p)} = maximalIdeal _ := h.prime
    rw [← map_maximalIdeal_of_surjective _ (j.bijective_mapOs_of_flat_mono p).surjective,
      ← hp, Ideal.map_span, Set.image_singleton]
    rfl
  unit y hy := (h.unit _ (fun le => hy (j.le_of_flat_mono le))).map (j.mapOs y)

variable {p : X.PrimeDiv}

lemma CutsPrime.pic_zero (h : L.CutsPrime s p) (away : (p : X) ∉ Set.range j) :
    Y.pic (j.lineMap L) = 0 := by
  have hu : IsUnit (j.rawMap s) := by
    refine Pi.isUnit_iff.mpr fun y => (h.unit (j y) ?_).map (j.mapOs y)
    intro le
    obtain ⟨z,_,e⟩ := Flat.generalizingMap j le
    exact away ⟨z,e⟩
  rw [(Reg.eq_principalLine (u := hu.unit) (h.reg.pull j)), Y.pic_principalLine]

variable [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

omit [AlgebraicGeometry.IsNoetherian X] in
lemma CutsPrime.nonzero (h : L.CutsPrime s p) : X.genericValue s ≠ 0 := by
  change s (genericPoint X) ≠ 0
  apply IsUnit.ne_zero
  apply h.unit
  intro le
  have h0 : Order.coheight (p : X) = 0 :=
    Order.coheight_eq_zero.mpr (fun _ _ => (show _ ≤ genericPoint X from genericPoint_specializes _).trans le)
  exact one_ne_zero (p.property.symm.trans h0)

lemma CutsPrime.divisor (h : L.CutsPrime s p) :
    L.divisor (X.genericValue s) = Finsupp.single p 1 := by
  ext q
  by_cases e : q = p
  · subst q
    rw [h.reg.divisor_apply (fun z => h.nonzero (by rw [z,map_zero])),
      Finsupp.single_eq_same, Ring.ord, h.prime]
    rw [Module.length_eq_one_iff.mpr (isSimpleModule_iff_quot_maximal.mpr
      ⟨maximalIdeal _, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩)]
    simp
  have ne : ¬ (q : X) ≤ p := by
    intro le
    have lt := lt_of_le_not_ge le fun ge => e (Subtype.ext
      (((show (q : X) ⤳ p from ge).antisymm le).eq))
    have bad := Order.coheight_add_one_le lt
    rw [p.property, q.property] at bad
    exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) bad
  rw [Finsupp.single_eq_of_ne e, LineBundle.divisor_apply, (h.reg q).fiberValue,
    ord_toFrac_of_unit (h.unit q ne)]

end OAI.NumberTheory.Transcendence.LineBundle
