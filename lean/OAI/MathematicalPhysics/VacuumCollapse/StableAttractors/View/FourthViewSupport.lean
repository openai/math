module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Bounds on the support suffice

Use `Low.of_support` and `Band.of_support` to test only within the support
(no need to already know regularity). For example, apply `Band.of_support`,
then `Band.restrict` with some known estimate, leaving only a support-specific
comparison of domains/weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false

public section

variable {K : Scale}
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {d : View K E} {n : ℕ} {x b : ℝ} {f : ℋ (E → F)}

lemma Null.of_off (h : ∀ y : ℋ E, d.has y → Ev (y ∉ tsupport f)) : d.Null f :=
  Null.zero.germ fun y hy =>
    (h y hy).mono fun k => (notMem_tsupport_iff_eventuallyEq.mp k).symm

lemma Low.of_support (h : (d.restrict fun y => Ev (y ∈ tsupport f)).Low n b f) :
    d.Low n b f := by
  have off : (d.restrict fun y => Ev (y ∉ tsupport f)).Null f :=
    .of_off fun _ hy => hy.2
  intro y hy
  by_cases k : Ev (y ∈ tsupport f)
  · exact h y ⟨hy, k⟩
  · exact off n b y ⟨hy, Ev.not_iff.mpr k⟩

lemma Band.of_support (h : (d.restrict fun y => Ev (y ∈ tsupport f)).Band n x b f) :
    d.Band n x b f :=
  fun m => Low.of_support (h m)

lemma Band.of_supported {s : ℋ (Set E)} (h : (of K s).Band n x b f)
    (supp : Ev (tsupport f ⊆ s)) : (all K E).Band n x b f :=
  .of_support (h.restrict fun _ hy => ⟨(supp.and hy.2).mono fun k => k.1 k.2, .refl⟩)

/-- Change of domain, weight and normalization of a band estimate.
Only need to compare weights on the support. -/
lemma Band.smul_supported {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    {e : View K E} (hf : d.Band n x b f) (a : ℋ A) {c : ℝ}
    (h : ∀ p : ℋ E, e.has p → Ev (p ∈ tsupport f) →
      d.has p ∧ K.g.Dom (‖a‖ * d.w p) (e.w p * K.val ^ c)) :
    e.Band n x (b+c) (fun y => a • f y) := /-impl-/ by
  apply Band.of_support
  intro m p hp
  obtain ⟨pd, dom⟩ := h p hp.1 (hp.2.mono fun z => tsupport_smul_subset_right _ _ z)
  have sym : K.g.Sym m (fun _ => a) p (fun _ => 1) ‖a‖ := .const .self_norm
  apply (sym.smul (hf m p pd)).mono
  refine ((dom.mul .refl).congr (Ev.all (mul_assoc _ _ _))).congr_right ?_
  evt []
  rw [mul_assoc, ← Real.rpow_add K.pos, ← add_assoc c, add_comm c]
  rfl

/-- Real-scalar version of `Band.smul_supported`. -/
lemma Band.scale_supported {e : View K E} (hf : d.Band n x b f) (a : ℋ ℝ) {c : ℝ}
    (h : ∀ p : ℋ E, e.has p → Ev (p ∈ tsupport f) →
      d.has p ∧ K.g.Dom (a * d.w p) (e.w p * K.val ^ c)) :
    e.Band n x (b+c) (fun y => a • f y) := /-impl-/ by
  refine hf.smul_supported a fun p hp hs => ?_
  obtain ⟨k, t⟩ := h p hp hs
  exact ⟨k, .trans (.mul_right (.norm .refl) _) t⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
