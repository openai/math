module

public import OAI.NumberTheory.Langlands.BlochKato.EngineSplit
public import OAI.NumberTheory.Langlands.BlochKato.EngineCore
public import OAI.NumberTheory.Langlands.BlochKato.Script.Product
public import OAI.NumberTheory.Langlands.GradeDefs
import OAI.NumberTheory.Langlands.BlochKato.Value
import OAI.NumberTheory.Langlands.BlochKato.Test.LotteryTest
import OAI.NumberTheory.Langlands.BlochKato.Script.Products
import OAI.NumberTheory.Langlands.BlochKato.JointGrade
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.BlochKato.Tone.ChimeGrade
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.EN.HeatOps

/-!
# Dropping a covered register

An engine grading inequality for Paper 9. In the ordinary sites of
a single axis, suppose a thermal prescription has cold subgroup
projecting onto a factor M. We can split off that factor by grading,
giving the kernel the entire prescription (restricted) and keeping
the quotient empty there. Remote rigs may be arbitrary product
references.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN TimeGroup _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (E : Engine B)
  {X Y : Lab finiteKit}

namespace Script

open Analysis.Langlands

variable {s u : Script B.D X} {i : Bool}

/-- Phase readings agree on one axis, almost everywhere. -/
structure PhaseSame (i : Bool) (s u : Script B.D X) : Prop where
  rel : ∀ᵐ z ∂kappa G, s.rel z = u.rel z
  axis p : ∀ᵐ z ∂phaseMeasure G p, s.axis i p z = u.axis i p z

theorem PhaseSame.pull (h : PhaseSame i s u) (f : Y → X) :
    PhaseSame i (s.pull f) (u.pull f) where
  rel := h.rel.mono fun _ e => congrArg (Tone.pull f) e
  axis p := (h.axis p).mono fun _ e => congrArg (Tone.pull f) e

theorem PhaseSame.value (h : PhaseSame i s u) (x) : E.value i s x = E.value i u x := by
  unfold Engine.value Engine.Jrel Engine.Jaxis
  congr 1

  · exact integral_congr_ae <| h.rel.mono fun z e =>
      congrArg (fun t => (if i then Age.u z else 1) * E.rel.J x t z) e
  · exact finsum_congr fun p =>
      integral_congr_ae <| (h.axis p).mono fun z e => congrArg (fun t => (E.axis i p).J x t z) e

/-- Clean the list of tone references when an a.e. condition on their
phase readings is known (one axis). Preserve phase readings a.e.,
and preserve the slots. -/
theorem Good.clean {ι : Type} [Fintype ι] {d : ι → B.D} {t : ι → Tone X} (h : Good d t)
    (i : Bool) (P : Tone X → Prop) (hp : P 0)
    (hm : ∀ (t) (r : ℝ), 0 < r → P (r • t) → P t)
    (hr : ∀ᵐ z ∂kappa G, P ((chart d t).rel z))
    (ha : ∀ p, ∀ᵐ z ∂phaseMeasure G p, P ((chart d t).axis i p z)) :
    ∃ t', Good d t' ∧ (∀ j, P (t' j)) ∧ PhaseSame i (chart d t) (chart d t') := by
  classical
  let t' := fun j => if P (t j) then t j else 0
  have eq (v) (hP : P ((chart d t).see v)) : (chart d t).see v = (chart d t').see v := by
    rw [see_chart, see_chart]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (v.nonneg (h.nonneg j)).eq_or_lt with e|e
    · rw [← e, zero_smul, zero_smul]
    · rw [h.see_eq v e.ne'] at hP
      rw [show t' j = t j from ite_eq_left (hm _ _ e hP)]

  refine ⟨t', ⟨h.slot, h.sep, fun j => ?_⟩, fun j => ?_,
    hr.mono fun z => eq (B.readRel z),
    fun p => (ha p).mono fun z => eq (B.readAxis i p z)⟩
  · unfold t'; split
    · exact h.tone j
    · exact Tone.good_zero
  · unfold t'; split <;> assumption

end Script

theorem Tone.Veil.zero (M A : ALab finiteKit) : Tone.Veil M A 0 where
  nonneg _ _ := le_rfl
  add _ _ _ := rfl
  cold _ := ⟨0, rfl⟩

namespace Engine

variable {E}

/-- Split off a quotient register covered cold, using the metric grade.
Longitude is conserved. -/
theorem Works.drop (h : E.Works) (i : Bool) (M A : ALab finiteKit)
    (e : Gate X (M.lab.prod A.lab))
    {s : Script B.D X} (hs : s.Valid)
    (hr : ∀ᵐ z ∂kappa G, Tone.Veil M A (Tone.pull e.symm (s.rel z)))
    (ha : ∀ p, ∀ᵐ z ∂phaseMeasure G p,
      Tone.Veil M A (Tone.pull e.symm (s.axis i p z)))
    (r : E.remote.Refs X) (m : E.remote.Refs M.lab) (a : E.remote.Refs A.lab)
    (hp : ∀ p, push e (r i p) = m i p ⊗ₑ a i p)
    {x} (hx : x ∈ (E.free.side i X).dom) :
    let y := grade (push e x)
    y.1 ∈ (E.free.side i M.lab).dom ∧
    y.2 ∈ (E.free.side i A.lab).dom ∧
    E.free.side i X x + (E.remote.value i r x + E.value i s x) ≤
      E.free.side i M.lab y.1 + E.remote.value i m y.1 +
      (E.free.side i A.lab y.2 + (E.remote.value i a y.2 +
        E.value i (s.pull fun z : A.lab => e.symm ((0 : M),z)) y.2)) := by
  obtain ⟨ι, _, d, u, hu, rfl⟩ := hs
  obtain ⟨t, ht, htV, eq⟩ := hu.clean i
    (fun v => Tone.Veil M A (Tone.pull e.symm v))
    (Tone.Veil.zero ..)
    (fun _ _ hs hV => Tone.Veil.of_smul hs hV) hr ha

  let R := E.remote.test i
  let U := E.test i d
  let T := R.append U
  have hw : (E.free.side i).Works T := h.works i ht.slots
  let b : A.lab → X := fun z => e.symm ((0 : M),z)
  let v := fun j => Tone.pull b (t j)
  have ht' j := (ht.tone j).pull e.symm
  have hv : Script.Good d v :=
    ⟨ht.slot, ht.sep, fun j =>
      (((htV j).toBright.chime (ht' j)).ker_chime (.split M A)).good⟩
  let init : T.Refs X := R.concat U (r i) (E.refs i d t)
  let q : T.Refs M.lab := R.concat U (m i) 0
  let k : T.Refs A.lab := R.concat U (a i) (E.refs i d v)
  have heatup : ∀ j, 0 < T.w j → ∀ᶠ s in Filter.atTop,
      heat (.fst ..) (T.push e init j) s = warm (q j) s ⊗ₑ k j := by
    rintro (p|j) _
    · filter_upwards [Filter.eventually_ge_atTop 0] with s hs
      change heat (.fst ..) (push e (r i p)) s = warm (m i p) s ⊗ₑ a i p
      rw [hp, heat_fst _ _ hs]
    · filter_upwards [(htV j).heat_veil (E.H i (d j)) (ht' j)] with s hs
      rw [Tone.state_pull _ _ (ht.tone j)] at hs
      exact hs
  have := h.cone
  obtain ⟨hq,hk,hle⟩ := hw.aug_grade _ _ _ heatup ((hw.law.push_mem ..).mpr hx)
  refine ⟨hq,hk, ?_⟩
  rw [eq.value E, (eq.pull b).value E, Script.pull_chart, h.chart ht, h.chart hv]
  have hU : U.Law := h.test i ht.slots
  rw [hw.aug_push e init hx] at hle
  simp only [hw.aug_apply] at hle
  simp only [init, k, q, T, Test.concat_value, hU.value_nil, add_zero] at hle
  exact hle

end Engine
end OAI.NumberTheory.Langlands.BlochKato
