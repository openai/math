module

public import OAI.DifferentialTopology.Handles.Cylinders

/-! Traces of cylinders whose height varies over the base. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y W U V I : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace U] [CompactSpace U] [T2Space U]
 [TopologicalSpace V] [CompactSpace V] [T2Space V]
 [TopologicalSpace I] [CompactSpace I] [T2Space I]

structure VariableCylinder (x y : X → W) (f : W → X × ℝ) (h : X → ℝ) : Prop where
  continuousInjection : ContinuousInjection f
  range_iff : ∀ z t, (z, t) ∈ range f ↔ t ∈ Icc 0 (h z)
  bottom : ∀ z, f (x z) = (z, 0)
  top : ∀ z, f (y z) = (z, h z)

variable {x y : X → W} {f : W → X × ℝ} {h : X → ℝ}
namespace VariableCylinder
abbrev shiftToLowerEnd (X : Type) := fun z : X × timeParameter => (z.1, z.2.val-1)

omit [T2Space X] [T2Space W] [CompactSpace V] in
lemma extend_by_unit_cylinder {u : X × timeParameter → V} {v : W → V}
    (a : VariableCylinder x y f h) (w : CompactPushout (cylinderSlice X 1) x u v) :
    ∃ b : V → X × ℝ, ContinuousInjection b ∧
      (∀ z, b (u z) = shiftToLowerEnd X z) ∧ (∀ z, b (v z) = f z) ∧
      ∀ z t, (z, t) ∈ range b ↔ t ∈ Icc (-1) (h z) := by
  have q (z) : 0 ≤ h z := ((a.range_iff _ _).mp ⟨_, a.bottom z⟩).2
  have r := w.into (p := shiftToLowerEnd X) (q := f)
  have e : GluedEmbeddings (cylinderSlice X 1) x (shiftToLowerEnd X) f := by
    refine ⟨⟨by unfold shiftToLowerEnd; fun_prop,?_⟩, a.continuousInjection,?_⟩
    · rintro ⟨z, t⟩ ⟨z', t'⟩ d
      obtain ⟨rfl, k⟩ := Prod.mk.inj d
      exact Prod.ext rfl (Subtype.ext (sub_left_inj.mp k))
    rintro ⟨z, t⟩ v
    constructor
    · intro d
      have j := ((a.range_iff _ _).mp ⟨_, d.symm⟩).1
      have u : t = 1 := Icc.coe_eq_one.mp (le_antisymm t.prop.2 (sub_nonneg.mp j))
      subst t
      simp [shiftToLowerEnd] at d
      exact ⟨z, rfl, a.continuousInjection.injective ((a.bottom z).trans d)⟩
    · rintro ⟨b, k, rfl⟩
      rw [← k]; simp [shiftToLowerEnd, a.bottom]
  obtain ⟨b, pen, i, j⟩ := r e
  refine ⟨b, pen, i, j, fun z t => ?_⟩
  constructor
  · rintro ⟨d, s⟩
    rcases w.cover d with ⟨⟨u, k⟩, rfl⟩|⟨d, rfl⟩
    · rw [i] at s
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj s
      constructor <;> dsimp <;> linarith [k.prop.1, k.prop.2, q u]
    · rw [j] at s
      obtain ⟨ht, ht'⟩ := (a.range_iff _ _).mp ⟨d, s⟩
      exact ⟨by linarith, ht'⟩
  intro m
  rcases le_total t 0 with k|k
  · exact ⟨u (z, ⟨t+1, by constructor <;> linarith [m.1]⟩), by simp [i, shiftToLowerEnd]⟩
  obtain ⟨d, e⟩ := (a.range_iff z t).mpr ⟨k, m.2⟩
  exact ⟨v d, (j d).trans e⟩

lemma trace (a : VariableCylinder x y f h) (p : ContinuousInjection x) (q : ContinuousInjection y) :
    (p.trace q).withCylinder = cylinderTrace X := by
  have pos (z) : 0 ≤ h z := ((a.range_iff _ _).mp ⟨_, a.bottom z⟩).2
  have c : Continuous h := by
    simpa [Function.comp_def, a.top] using (a.continuousInjection.continuous.comp q.continuous).snd
  obtain ⟨V, u, v, w⟩ := exists_compactPushout (cylinderSlice_continuousInjection X 1) p
  obtain ⟨b, n, i, j, k⟩ := a.extend_by_unit_cylinder w
  let g (z : X × timeParameter) := (z.1,-1+z.2.val*(1+h z.1))
  have r (z : X × timeParameter) : g z ∈ range b := by
    rcases z with ⟨z, t⟩
    exact (k _ _).mpr (by constructor <;> nlinarith [pos z, t.prop.1, t.prop.2])
  choose f0 e0 using r
  have m : ContinuousInjection f0 := by
    refine ⟨n.isClosedEmbedding.isEmbedding.continuous_iff.mpr ?_,?_⟩
    · rw [show b ∘ f0 = g from funext e0]
      unfold g
      fun_prop
    rintro ⟨z, t⟩ ⟨d, s⟩ e
    replace e := congr_arg b e
    rw [e0, e0] at e
    obtain ⟨e, r⟩ := Prod.mk.inj e
    dsimp at e r
    subst d
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ (by linarith [pos z]) (add_left_cancel r)))
  obtain ⟨e, rfl⟩ := m.exists_homeomorph (by
    intro z
    generalize w0 : b z = st
    rcases st with ⟨x, t⟩
    obtain ⟨l, r⟩ := (k _ _).mp ⟨_, w0⟩
    have i := pos x
    have t0 : (t+1)/(1+h x) ∈ unitInterval := by
      exact ⟨by apply div_nonneg <;> linarith,
        by rw [div_le_iff₀ (by positivity)]; linarith⟩
    refine ⟨(x, ⟨_, t0⟩), n.injective ?_⟩
    rw [e0, w0]; unfold g
    dsimp
    rw [div_mul_cancel₀ _ (by linarith), show -1+(t+1) = t by ring])
  rw [Trace.withCylinder, cylinderTrace, compose_via_pushout w]
  refine trace_iff.mpr ⟨e.symm, fun z => e.symm_apply_eq.mpr (n.injective ?_),
    fun z => e.symm_apply_eq.mpr (n.injective ?_)⟩
  · simp [cylinderSlice, e0, g, i, shiftToLowerEnd]
  · simp [cylinderSlice, e0, g, j, a.top]

end VariableCylinder
end DifferentialTopology.Handles

end

end

end OAI
