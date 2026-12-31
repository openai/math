module

public import OAI.NumberTheory.Langlands.GlobalDefs
public import OAI.NumberTheory.Langlands.AdeleModulus
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import OAI.NumberTheory.Langlands.FiniteUnits
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.Small
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Stationary

open Langlands

variable {E : Type} [Field E] [NumberField E]

public theorem exists_anti
    (separate : ∀ (G : Type) [CommGroup G] [TopologicalSpace G]
      [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (x : G),
      x ≠ 1 → ∃ χ : G →ₜ* ℂˣ, χ.IsUnitary ∧ χ x ≠ 1)
    (c : IdeleClass E →ₜ* IdeleClass E)
    (hc : ∀ y, IdeleClass.time E (c y) = IdeleClass.time E y)
    (x : IdeleClass E) (hx : ∀ y, y * c y ≠ x) :
    ∃ χ : HeckeChar E, χ.IsUnitary ∧ (∀ y, χ (c y) = (χ y)⁻¹) ∧ χ x ≠ 1 := by
  let N := ContinuousMonoidHom.id _ * c
  let H := N.toMonoidHom.range
  have : IsClosed (H : Set (IdeleClass E)) := by
    suffices IsProperMap N from this.isClosed_range
    let g (y : IdeleClass E) := Multiplicative.ofAdd ((IdeleClass.time E y).toAdd / 2)
    have cg : Continuous g := by unfold g; fun_prop
    apply isProperMap_of_comp_of_t2 (map_continuous N) cg
    have : g ∘ N = IdeleClass.time E := by
      ext y
      dsimp only [Function.comp_apply, g]
      rw [show N y = y * c y from rfl, map_mul, hc]
      simp
    rw [this]
    exact IdeleClass.isProperMap_time E
  let q : IdeleClass E →ₜ* IdeleClass E ⧸ H :=
    ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
  obtain ⟨χ, u, s⟩ := separate _ (q x) (by
    intro h
    obtain ⟨y, e⟩ := (QuotientGroup.eq_one_iff _).mp h
    exact hx y e)
  refine ⟨χ.comp q, fun y => u (q y), fun y => ?_, s⟩
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul]
  have e : q (y * c y) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  exact (congrArg χ e).trans (map_one _)

theorem profinite_period {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] [CompactSpace G] (χ : G →ₜ* ℂˣ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x : G, χ x ^ n = 1 := by
  obtain ⟨U, near, small⟩ := χ.exists_small
  obtain ⟨N, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_interior (mem_interior_iff_mem_nhds.mpr near)
  have incl := small N.toSubgroup (sub.trans interior_subset)
  refine ⟨Nat.card (G ⧸ N.toSubgroup), Nat.card_pos.ne', fun x => ?_⟩
  rw [← map_pow]
  apply incl
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact pow_card_eq_one'

public theorem finite_period (χ : HeckeChar E) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ (v : FinPlace E) (x : v.Compˣ), ‖(x : v.Comp)‖ = 1 →
      χ.localComponent v.toPlace x ^ n = 1 := by
  let H := Idele.finiteUnits E
  have : CompactSpace H := isCompact_iff_compactSpace.mp (Idele.isCompact_finiteUnits E)
  have : TotallyDisconnectedSpace H := by
    let f (x : H) (v : FinPlace E) : v.Comp := Idele.eval v.toPlace x
    have c : Continuous f := continuous_pi fun v =>
      Units.continuous_val.comp ((Idele.eval _).continuous.comp continuous_subtype_val)
    have i : Function.Injective f := by
      intro x y e
      ext v
      cases v with
      | finite v => exact congrFun e v
      | infinite v =>
        have ex := (Idele.mem_finiteUnits.mp x.prop).2 v
        have ey := (Idele.mem_finiteUnits.mp y.prop).2 v
        exact congrArg Units.val (ex.trans ey.symm)
    exact (c.isClosedEmbedding i).isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨n, hn, per⟩ := profinite_period (χ.onIdele.comp ⟨H.subtype, continuous_subtype_val⟩)
  refine ⟨n, hn, fun v x hx => per ⟨Idele.single v.toPlace x, Idele.mem_finiteUnits.mpr ⟨?_, ?_⟩⟩⟩
  · intro w
    obtain rfl | h := eq_or_ne v w
    · simpa [FinPlace.mem_ringUnits] using hx
    · rw [Idele.single_of_ne (by simpa using h.symm)]
      exact one_mem _
  · intro w
    exact Idele.single_of_ne (by simp) _

end OAI.NumberTheory.Langlands.BlochKato.TP.Stationary
