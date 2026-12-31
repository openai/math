module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.CutLower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Reach

/-!
Cut law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {c : LocalScene p N} {K : Kit c.s p N L}
  {T : Stamp c.s p N L}

open scoped Topology

private theorem between {r : Port} (hr : r.Good) {J : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝 r.cut, J t) :
    ∃ t, J t ∧ t ∈ Set.Ioo (min r.cut r.power) (max r.cut r.power) := by
  have ha := hr.active
  unfold Port.Active Port.lo Port.hi at ha
  rcases lt_or_gt_of_ne (show r.cut ≠ r.power by grind) with hl|hl
  · rw [min_eq_left hl.le,max_eq_right hl.le]
    exact ((h.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hl))).exists
  · rw [min_eq_right hl.le,max_eq_left hl.le]
    exact ((h.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT hl))).exists

variable [Process] [Helpers] [Nontrivial N]
    {P : Probe c.D.data L} {o : Var} {r : Port} {Z : Signal p L}

theorem unconditioned (h : K.Good) (ho : o ∉ K.osc.dom)
    (g : (K.insert o r Z).Good) (hlt : r.bPower < r.bRow)
    (live : K.Live r.cut Z) (ht : T.Legal K.osc) :
    (bill c K T).shift (cutPrice c.frame r) ≤ bill c (K.insert o r Z) T := by
  refine Probe.le_of_le_shift (fun ε he ↦ ?_)
  have hr := insert_port_good ho g.toValid
  obtain ⟨t,⟨S,hS,pick⟩,h₁,h₂⟩ := between hr (near (c := c) 1 h r.cut he)
  obtain ⟨_,_,_,hw,rfl⟩ := near_slides hr h₁ h₂
  have hS' := hS.extend Kit.sub_insert g
  have hz : (K.add S).Ready r Z :=
    ready hS.target ho (live.extend Kit.sub_add h hS.target) hS'.target
  have le : bill c K T ≤ bill c (K.add S) T := bill_mono rfl Set.subset_union_left
  refine (Probe.shift_mono le le_rfl).trans
    ((lower_near hS.target ho hz hlt hw (pick Z live) ht).trans ?_)
  have e := hS'.local_bound (ins_legal h g ht)
  simp only [total,one_mul] at e
  exact e

theorem cut (h : K.Good) (ho : o ∉ K.osc.dom) (hlt : r.bPower < r.bRow)
    (live : K.Live r.cut Z) (g : (K.insert o r Z).Good)
    (hs : Supply c P K (0,r.cut) Z (cutLine r r.cut)) :
    Bounded c P K (K.insert o r Z) (cutPrice c.frame r) (cutPrice c.frame r) := by
  refine ⟨h,g,Kit.sub_insert,?_⟩
  intro _ _ f H hH sub ap T ht
  have good := hH.union (g.pull f) (ap.compat sub (Kit.sub_insert.pull f))
  rw [Kit.pull_insert,Kit.union_insert,sub.union_right] at good ⊢
  have fresh : o ∉ H.osc.dom :=
    fun mem ↦ ho (ap o mem (show o ∈ (K.osc.insert o r Z).dom by simp))
  have here := (live.pull f).extend sub (h.pull f) hH
  refine ⟨?_,cut_upper hH fresh good hlt here ((hs.pull f).extend sub hH) ht⟩
  rw [total,total,←Probe.mul_shift]
  exact mul_le_mul_right (unconditioned hH fresh good hlt here ht) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
