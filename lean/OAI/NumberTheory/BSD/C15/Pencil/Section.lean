module

public import OAI.NumberTheory.BSD.C15.Pencil.Basic
public import OAI.NumberTheory.BSD.C15.PK.Sections
public import OAI.NumberTheory.BSD.AG.Metric.SupAPI

/-!
# Coordinate pencils and power kernels

In particular the same unscaled pencil works at all good primes.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C15.PK.Weier

-- Keep the elaborator from speculatively searching for a module over ℂ
-- when instance search asks for a Kalg-module.
attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

variable [MarkAPI] [SupOrdAPI]
variable (c : Weier) (E : Geo)

theorem supOrd_pencil (i : Axis) (w : World) (a : Fin 2) :
    supOrd E (c.weight i) w (c.pencil E i a) ≤ (i.color.geo E).slack w ^ 5 := by
  have hs := (i.color.geo E).one_le_slack w
  rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
  · rw [pencil_zero, weight, supOrd_pow (markZ_mem E false i)]
    exact (pow_le_pow_left₀ (supOrd_nonneg ..) (supOrd_markZ ..) _).trans
      (pow_le_pow_right₀ hs (c.degree_le.trans (by decide)))
  cases c
  · exact (supOrd_markX ..).trans (le_self_pow₀ hs (by decide))
  · exact supOrd_markY ..

theorem supOrd_pencil_le_one (i : Axis) (w : World) (a : Fin 2)
    {p : Nat.Primes} (e : w.base = some p) (hp : E.Good p) :
    supOrd E (c.weight i) w (c.pencil E i a) ≤ 1 := by
  apply (c.supOrd_pencil ..).trans
  cases w
  · cases e
  · cases e
    rw [Geo.slack_good _ _ (i.color.geo_good hp), one_pow]

variable {J : Scope} {q : Option Nat.Primes} {i : Axis}

omit [SupOrdAPI] in
theorem pairPK_none (hi : i ∈ J) :
    (sectionsPK E J none).Pair (c.weight i) (c.pencil E i) :=
  fun _ => secPK_none (c.weight_raw ..) (c.weight_in hi) (c.weight_nonneg ..) (c.pencil_mem ..)

theorem pairPK (hi : i ∈ J) (hq : ∀ p, q = some p → E.Good p) :
    (sectionsPK E J q).Pair (c.weight i) (c.pencil E i) := by
  cases q
  · exact c.pairPK_none E hi
  intro a
  exact secPK (c.weight_raw ..) (c.weight_in hi) (c.weight_nonneg ..) (c.pencil_mem ..)
    (fun _ _ e => c.supOrd_pencil_le_one _ _ _ a e (hq _ rfl))

omit [SupOrdAPI] in
theorem testAtPK_none (hi : i ∈ J) (P : ShaFiniteness.Algebraic E) :
    (sectionsPK E J none).Sec (c.weight i) (c.testAt E i P) :=
  secPK_none (c.weight_raw ..) (c.weight_in hi) (c.weight_nonneg ..) (c.testAt_mem ..)

theorem testAtPK [SectionsAPI] (hi : i ∈ J) (hq : ∀ p, q = some p → E.Good p)
    (P : ShaFiniteness.Algebraic E) (ha : ∀ a, c.coord P = some a → PKInt q a) :
    (sectionsPK E J q).Sec (c.weight i) (c.testAt E i P) :=
  (c.pairPK E hi hq).evalPencil ha

end OAI.NumberTheory.BSD.C15.PK.Weier
