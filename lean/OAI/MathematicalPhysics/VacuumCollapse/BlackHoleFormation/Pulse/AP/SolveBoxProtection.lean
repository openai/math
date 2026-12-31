module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveBoxLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveShield
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinFiber

/-! # Compactness and barrier tests on boxes -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

public lemma RingCompact.prod {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    RingCompact (K ×ˢ {u | u ≠ 0}) := by
  refine ⟨fun _ hp => hp.2, fun a b ha => ?_⟩
  have e : restrictQ (K ×ˢ {u | u ≠ 0}) a b = K ×ˢ (qsq ⁻¹' Icc a b) := by
    ext ⟨x, u⟩; constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hx, hu⟩
      refine ⟨⟨hx, ?_⟩, hu⟩
      have pos : 0 < qsq u := ha.trans_le hu.1
      rintro rfl; simp at pos
  rw [e]
  exact hK.prod (compact_spin_ring a b)

namespace Box

private lemma dir_choose {a b x : ℝ} (h : a < b) (c d : ℝ) :
    ∃ z, (a = x → c < z) ∧ (x = b → z < d) := by
  by_cases ha : a = x
  · obtain ⟨z, hz⟩ := exists_gt c
    exact ⟨z, fun _ => hz, fun hb => False.elim (h.ne (ha.trans hb))⟩
  · obtain ⟨z, hz⟩ := exists_lt d
    exact ⟨z, fun e => False.elim (ha e), fun _ => hz⟩

namespace Tidy
variable {B : Box} {p : Pt} {T : (Pt → ℝ) → Prop}

public section

lemma ringCompact (h : B.Tidy) : RingCompact B.set :=
  B.set_eq.symm ▸ .prod h.compact

/-- Four planar face tests. Requires positive side lengths here. -/
lemma protectedAt (h : B.Tidy) (hp : p ∈ B.set)
    (ht : B.lo < B.hi) (hd : B.bot p.v < B.top p.v)
    (axis : p ∈ B.axis → ∀ φ, PlaneAt φ p (-1) 0 → T φ)
    (base : p ∈ B.base → ∀ φ, PlaneAt φ p (deriv B.bot p.v) (-1) → T φ)
    (hi : p.v = B.hi → ∀ φ, PlaneAt φ p 1 0 → T φ)
    (top : p.w = B.top p.v → ∀ φ, PlaneAt φ p (-deriv B.top p.v) 1 → T φ) :
    Protected B.set p T := by
  obtain ⟨x, xa, xb⟩ := dir_choose (x := p.v) ht 0 0
  obtain ⟨y, ya, yb⟩ := dir_choose (x := p.w) hd (deriv B.bot p.v * x) (deriv B.top p.v * x)
  have db := (h.cd_bot _ hp.1).self_of_nhds.differentiableAt (by simp)
  have dt := (h.cd_top _ hp.1).self_of_nhds.differentiableAt (by simp)
  apply Protected.of_shield ((x, y), 0)
  change Shield _ _ _ (fun q =>
    (B.lo ≤ q.v ∧ q.v ≤ B.hi) ∧ (B.bot q.v ≤ q.w ∧ q.w ≤ B.top q.v) ∧ q.u ≠ 0)
  refine .and (.and ?_ ?_) (.and (.and ?_ ?_) (.spin_ne hp.2.2))
  · exact .plane_le .const_sub_v hp.1.1 (fun e => by simpa using xa e)
      (fun e => axis ⟨hp, e.symm⟩)
  · exact .plane_le .v_sub_const hp.1.2 (fun e => by simpa using xb e) hi
  · exact .plane_le (.neg_graph db) hp.2.1.1 (fun e => by
      simpa [← sub_eq_add_neg] using ya e) (fun e => base ⟨hp, e.symm⟩)
  · exact .plane_le (.graph dt) hp.2.1.2 (fun e => by
      rw [one_mul, neg_mul, add_comm, ← sub_eq_add_neg]; exact sub_neg.mpr (yb e)) top

lemma depth_of_not_base (hp : p ∈ B.set) (hb : p ∉ B.base) :
    B.bot p.v < B.top p.v :=
  (hp.2.1.1.lt_of_ne fun e => hb ⟨hp, e.symm⟩).trans_le hp.2.1.2

/-- Off the incoming faces the two upper face tests suffice,
even requiring no lengths condition. -/
lemma outflow (h : B.Tidy) (hp : p ∈ B.set) (ha : p ∉ B.axis) (hb : p ∉ B.base)
    (hi : p.v = B.hi → ∀ φ, PlaneAt φ p 1 0 → T φ)
    (top : p.w = B.top p.v → ∀ φ, PlaneAt φ p (-deriv B.top p.v) 1 → T φ) :
    Protected B.set p T :=
  h.protectedAt hp ((hp.1.1.lt_of_ne fun e => ha ⟨hp, e.symm⟩).trans_le hp.1.2)
    (depth_of_not_base hp hb) (fun e => (ha e).elim) (fun e => (hb e).elim) hi top

end
end Tidy
end Box

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
