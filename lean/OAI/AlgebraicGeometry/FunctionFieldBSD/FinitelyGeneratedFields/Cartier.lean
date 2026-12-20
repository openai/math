module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.PrimeCycle
public import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.RingTheory.Ideal.UFD


noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.IdealSheafData
open scoped nonZeroDivisors

variable {Z : Scheme.{0}}

private lemma point_support (x y : Z) : y ∈ (pointIdeal x).support ↔ y ≤ x := by
  rw [support_pointIdeal]
  exact specializes_iff_mem_closure.symm

private lemma stalk_point (y : Z) (P : Sp (Z.Os y)) :
    (pointIdeal (Z.fromSpecStalk y P)).stalk y = P.asIdeal := by
  have aux (I : Z.IdealSheafData) (Q : Sp (Z.Os y)) :
      Z.fromSpecStalk y Q ∈ I.support ↔ I.stalk y ≤ Q.asIdeal := by
    rw [← eval_ptOs, ← Sp.mem_support_ideal, ideal_eval, support_comap]
    rfl
  refine le_antisymm ((aux _ _).mp ((point_support _ _).mpr le_rfl)) ?_
  unfold pointIdeal
  rw [← vanishingIdeal_support_of_reduced (vanishingIdeal _),
    vanishingIdeal_support, stalk_radical, Ideal.radical_eq_sInf]
  refine le_sInf (fun Q h => ?_)
  have le := (point_support _ _).mp ((aux _ ⟨Q,h.2⟩).mpr h.1)
  exact (specOrderIsoPrimeSpectrum _).le_iff_le.mpr
    ((Z.fromSpecStalk y).le_iff_of_isPreimmersion.mp le)

private lemma height_from (y : Z) (P : Sp (Z.Os y)) :
    P.asIdeal.height = Order.coheight (Z.fromSpecStalk y P) := by
  rw [idealHeight_eq_coheight]
  have lt (p q : Sp (Z.Os y)) : Z.fromSpecStalk y p < Z.fromSpecStalk y q ↔ p < q :=
    (Z.fromSpecStalk y).lt_iff_of_isPreimmersion
  apply Order.coheight_eq_of_strictMono _ (fun _ _ h => (lt _ _).mpr h)
  intro p x h
  have hy : y ≤ Z.fromSpecStalk y p := Z.range_fromSpecStalk.le ⟨p,rfl⟩
  obtain ⟨q,rfl⟩ := Z.range_fromSpecStalk.ge (hy.trans h.le)
  exact ⟨q,(lt _ _).mp h,rfl⟩

public lemma cartier [IsLocallyNoetherian Z]
    (reg : ∀ y, IsRegularLocalRing (Z.Os y)) (x : Z) (hx : Order.coheight x = 1) :
    (pointIdeal x).IsCartier := by
  refine ⟨fg _, fun y => ?_⟩
  by_cases h : (pointIdeal x).stalk y = ⊤
  · rw [h]
    exact PrincipalCartier.top
  rw [← ne_eq, ← mem_support_iff_stalk_ne_top, point_support] at h
  obtain ⟨P,rfl⟩ := Z.range_fromSpecStalk.ge h
  let Q : Sp (Z.Os y) := P
  rw [stalk_point y Q]
  have := IsRegularLocalRing.isDomain (Z.Os y)
  have := IsRegularLocalRing.uniqueFactorizationMonoid (Z.Os y)
  have height : Q.asIdeal.height = 1 := (height_from y Q).trans hx
  obtain ⟨⟨g, e⟩⟩ := @UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (Z.Os y) _ _ _ Q.asIdeal Q.isPrime height
  have ne := Ideal.ne_bot_of_height_eq_one height
  refine ⟨g, mem_nonZeroDivisors_iff_ne_zero.mpr ?_,e⟩
  rintro rfl
  exact ne (e.trans (by simp))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
