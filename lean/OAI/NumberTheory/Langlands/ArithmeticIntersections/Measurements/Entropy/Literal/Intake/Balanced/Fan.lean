module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Roll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Intake.Convex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Table

/-!
Split a ready actor into many when copy upper bounds sum to its energy. Uses strong far witness
underneath. No n=0 exception required. Some arguments (roll decomposition, arc) adapted from
`../../../Ordinary/Diagram/Admission`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk Filter Topology
open scoped Classical
set_option autoImplicit false

namespace Intake

variable {lens : Unit} [Observer lens] [VerticalSystem]
  {V : Venue} {L I : Type} [Finite L] [Fintype I]

structure Balanced (C A : Stack V L) (b : Post) (x : I → Code L) (e : I → ℝ) : Prop where
  core : Sound C
  make (s r) : C s r ⊔ b.send (⨆ i, x i) s 0 = A s r
  far : ∃ f : Scale → ℝ, Tendsto f through atTop ∧
    ∀ s, b.send (⨆ i, x i) s (-f s) ≤ C s 0
  joint (d) : Tendsto
    (fun s ↦ (C s 0 ⊔ b.send (⨆ i, x i) s d).rate - (A s 0).rate)
    through (𝓝 (d * ∑ i, e i))
  copy (i d) : 0 ≤ d → ∀ z, d * e i < z →
    ∀ᶠ s in through, increment A b (x i) s d < z

namespace Balanced

private lemma send (b : Post) (x : I → Code L) (s d) :
    (⨆ i, b.send (V := V) (x i) s d) = b.send (⨆ i, x i) s d := by
  have h (t : Finset I) : (⨆ i ∈ t, b.send (V := V) (x i) s d) = b.send (⨆ i ∈ t, x i) s d := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert _ _ _ ih => simp [iSup_or, ← join_iSup, ih]
  simpa using h Finset.univ

omit [VerticalSystem] in
private lemma sup_roll {X : Type*} [CompleteLattice X] (f : I → X) :
    (roll f).sup = ⨆ i, f i := by
  rw [roll_eq]
  exact (Finset.sup_eq_iSup ..).trans (by simp)

omit [VerticalSystem] [Finite L] in
private lemma select (a : I → Actor L) {D : Drift L} (h : D.cast = roll a) :
    ∃ d : I → ℝ, D = roll (fun i ↦ (a i, d i)) := by
  obtain ⟨l, u, rfl, m, k⟩ := roll_pick a Prod.fst (t := 0) (s := D) (by rw [add_zero]; exact h)
  have : u = 0 := by simpa using k
  exact ⟨fun i ↦ (l i).2, by simp [this, ← m]⟩

variable {C A : Stack V L} {b : Post} {x : I → Code L} {e : I → ℝ}
  (h : Balanced C A b x e)

include h

theorem ready : Ready A (roll fun i ↦ ⟨b, x i, e i⟩) := by
  let a (i : I) : Actor L := ⟨b, x i, e i⟩
  have build : home C (roll a) = A := by
    funext s r
    simp only [home, map_roll, sup_roll, a, send]
    exact h.make _ _
  have sa : Sound A := build ▸ h.core.home (roll a)
  let pose s (d : I → ℝ) : Pad V L := C s 0 ⊔ ⨆ i, b.send (x i) s (d i)
  let plan (t : I → ℝ) := roll (fun i ↦ (a i, t i))
  have motion t s r : walk C (plan t) s r = pose s (fun i ↦ r * t i) := by
    simp only [walk, plan, map_roll, sup_roll]
    rfl
  have nice s t : (pose s t).Nice := by
    simpa [motion] using h.core.walk (plan t) s 1
  refine ⟨C, h.core, build, ?_, ?_⟩
  · intro D hD r
    obtain ⟨d, rfl⟩ := select a hD
    change Tendsto (fun s ↦ (walk C (plan d) s r).rate - _) _ _
    simp only [motion, Drift.slope_roll, finsum_eq_sum_of_fintype, a, Finset.mul_sum,
      ← mul_assoc]
    refine converge (fun s t ↦ (pose s t).rate - (A s 0).rate) e ?_ ?_ ?_ ?_ (fun i ↦ r * d i)
    · intro s
      simp [pose, send, h.make]
    · intro s u v
      have arc : Pad.Arc (1/2) (pose s (u+v)) (pose s (u+u)) (pose s (v+v)) := by
        refine (Pad.arc_const _ _).sup (Pad.Arc.iSup fun i ↦ ?_)
        rw [show (u+v) i = (1-1/2)*(u+u) i + (1/2)*(v+v) i by simp; ring]
        apply Post.arc
      have m := arc.rate_bound (by norm_num) (nice ..) (nice ..) (nice ..)
      linarith
    · intro t
      simp only [pose, send]
      exact h.joint t
    · intro i t ht z hz
      filter_upwards [h.copy i t ht z hz] with s hs
      apply lt_of_le_of_lt _ hs
      refine sub_le_sub_right ?_ _
      apply (nice ..).rate_mono (query_nice sa ..)
      rw [query, ← h.make]
      refine sup_le (le_sup_left.trans le_sup_left) (iSup_le fun j ↦ ?_)
      by_cases hij : j = i
      · simp [hij]
      · rw [Pi.single_eq_of_ne hij]
        exact ((b.mono (le_iSup x j) _ _).trans le_sup_right).trans le_sup_left
  · intro D hD r p d z hp hz
    have : p ∈ D.cast := Multiset.mem_map.mpr ⟨(p, d), hp, rfl⟩
    rw [hD, mem_roll] at this
    obtain ⟨i, rfl⟩ := this
    obtain ⟨f, t, m⟩ := h.far
    filter_upwards [t.eventually (eventually_ge_atTop (-z))] with s hs
    exact b.interpolate (x i) _ (neg_le.mp hs) hz
      (((b.mono (le_iSup x i) _ _).trans (m s)).trans (core_walk C D s r)) (walk_has C D hp s r)

end Balanced

end Intake
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
