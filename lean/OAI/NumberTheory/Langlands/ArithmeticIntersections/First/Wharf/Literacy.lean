module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf.Shelf
public import OAI.NumberTheory.Langlands.WireRange

/-! # Wire records on scenes -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf

open EN ALab Arrows

variable [EmSceneTheorem] {o : OrdFrame} {G : Geo o.kit} [Control G] [Split G]
    {hr : RatesOK G o.plan.N}

section
variable {D : Ac.{0}} [Abel D] [Measured D] {F : AF o.plan.rows D} {a b : ℝ}
    (L : (emScene G o.plan hr).Lens F a b)

abbrev reading (L : (emScene G o.plan hr).Lens F a b) : Reading G F :=
  fun w x => (L.readWire w x).state

private lemma accurate_of_range (cond : (A : ALab o.kit) → State G A.lab → Prop)
    (h : ∀ {A} (w : o.plan.Wire A), Set.range (reading L w) = {x | cond A x}) :
    Accurate (reading L) a b cond where
  range := h
  emits w _ _ := Em.le_def.symm.trans (L.readWire_le_readWire w)
  size w x := L.rk_readWire w x
  bot w := congrArg Em.state (L.readWire_bot w)
  top w := congrArg Em.state (L.readWire_top w)
  length := L.len_wire
  tensor w v x y := congrArg Em.state (L.readWire_prodSb w v x y)
  emit w v f _ _ := (L.test_dual w v f ..).symm
  gate w v e x := congrArg Em.state (L.readWire_pull_gate w v e x).symm

end

lemma accurate_face (B : (emScene G o.plan hr).Indicators) :
    Accurate (reading B.lens) 0 1 IsCut := by
  apply accurate_of_range
  intro A w
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨B.lens.caps_readWire w z,(B.lens.readWire w z).emits⟩,(B.norm_readWire w z).symm⟩
  · rintro ⟨⟨p,e⟩,q⟩
    let y : Em G A := ⟨x,⟨_,_,p⟩,e⟩
    have : y ∈ Set.range (B.lens.readWire w) := by
      rw [B.range_readWire]
      have hy : Em.c G A 0 ≤ y := p.low
      exact ⟨by simpa using hy,p.3,q.symm⟩
    obtain ⟨z,hz⟩ := this
    exact ⟨z,congrArg Em.state hz⟩

variable (B : (emScene G o.plan hr).Windows)

lemma accurate_page (a b : ℝ) :
    Accurate (reading (B.lens a b)) a (max a b) (Predicate a (max a b)) := by
  apply accurate_of_range
  intro A w
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(B.lens ..).caps_readWire w z,((B.lens ..).readWire w z).emits⟩
  · rintro ⟨p,e⟩
    let y : Em G A := ⟨x,⟨_,_,p⟩,e⟩
    have : y ∈ Set.range ((B.lens a b).readWire w) := by
      rw [B.range_readWire]
      exact ⟨p.2,p.3⟩
    obtain ⟨z,hz⟩ := this
    exact ⟨z,congrArg Em.state hz⟩

lemma page_change {A} (w : o.plan.Wire A) {a b c d : ℝ} (h : a ≤ c) (k : b ≤ d) (x y) :
    Emits A (reading (B.lens c d) w y) (reading (B.lens a b) w x) ↔
      ((B.win w.row).ch a b c d).push x ≤ y := by
  rw [← (B.lens ..).readWire_le_readWire w, B.readWire_ch_push w h k,
    sup_le_iff,and_iff_left ((B.lens ..).c_le_readWire ..)]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf
