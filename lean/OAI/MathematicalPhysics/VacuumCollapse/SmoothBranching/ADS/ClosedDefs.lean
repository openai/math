module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectExperiment

/-!
# Quiet past with equations only on the inside

Supplement to the bulk/radiation theorem. To remove a possible ambiguity:
the criterion for testing is unchanged even if on the *past* box we
assume **only the fields** on a neighborhood of the compactum and
equations on the inside.

Here are the criterion, the comparison theorem statement (`ClosedPastTheory`),
and the formal implication for tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Same shape and gauge convention as `Box.Past`.
Sliced smooth fields (including the divided curvature) on a neighborhood;
field equations only on the physical interior. -/
structure Box.ClosedPast (b : Box) (d : Data) : Prop extends Quiet.PastShape b.c b.K b.v where
  regular {p} : p ∈ b.K → ∀ᶠ q in 𝓝 p, Sliced (b.c.g q) ∧
    ContDiffAt ℝ ∞ b.c.g q ∧ ContDiffAt ℝ ∞ b.c.Ω q ∧ ContDiffAt ℝ ∞ b.c.d q
  equations {p} : p ∈ interior b.K → 0 < b.c.Ω p →
    Coord.ricci b.c.physical p = 0 ∧ b.c.d p = b.c.Ω p • Cartan.defect 0 b.c.physical p
  radius : 20000 < b.R
  bottom {x} : tx 0 x ∈ b.K ↔ rad x ≤ 10 * b.R
  aligned : Quiet.Aligned 1 b.R b.c
  inner {x} : tx 0 x ∈ b.K → rad x ≤ b.R →
    ∀ᶠ y in 𝓝 x, b.c.Ω (tx 0 y) = 1 ∧ Coord.sliceData b.c.physical 0 y = (d.h y, -d.k y)

theorem Box.Past.closedPast {b : Box} {d : Data} (h : b.Past d) : b.ClosedPast d where
  toPastShape := h.1.toPastShape
  regular hp := (h.1.vacuum hp).mono fun _ v =>
    ⟨v.sliced.self_of_nhds, v.cd_g, v.cd_Ω, v.cd_d⟩
  equations hp o :=
    let v := (h.1.vacuum (interior_subset hp)).self_of_nhds
    ⟨v.ricci.self_of_nhds o.ne', v.divided.self_of_nhds o.ne'⟩
  radius := by simpa only [mul_one] using h.1.radius
  bottom := h.1.bottom
  aligned := h.2
  inner := h.1.inner

/-- A closed past box gives a past box in the theorem's sense.
Same compactum and readings. -/
class ClosedPastTheory : Prop where
  upgrade {b : Box} {d : Data} : b.ClosedPast d →
    ∃ c : Cartan.Cap,
      let b' := { b with c }
      b'.Past d ∧
      EqOn b.c.g c.g b.K ∧ EqOn b.c.Ω c.Ω b.K ∧ EqOn b.c.d c.d b.K ∧
      (∀ u x, x ≠ 0 → b.news (tx u x) = b'.news (tx u x)) ∧
      b.wave .past = b'.wave .past

/-- Thus the test regime already covers this version too. -/
theorem Box.ClosedPast.eligible (thm : ClosedPastTheory)
    {b : Box} {s : AFSeed} (h : b.ClosedPast s.d) (hs : s.Static) (hr : s.R ≤ b.R) :
    s.Admissible ∧ s.experiment ∈ Eligible ∧ b.wave .past ∈ s.experiment.waves := by
  obtain ⟨c, hp, _, _, _, _, hw⟩ := thm.upgrade h
  have hq : s.Quiet { b with c } := ⟨hp, hr⟩
  have a : s.Admissible := ⟨hs, _, hq⟩
  exact ⟨a, ⟨s, a, rfl⟩, Or.inl ⟨_, hq, hw⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
