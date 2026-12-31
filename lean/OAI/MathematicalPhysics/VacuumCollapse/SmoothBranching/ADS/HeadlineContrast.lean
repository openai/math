module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineScale

/-!
# Other data

Companion to ADj1. An open set realizing an experiment can always
be further restricted, without losing intersection with the prescribed
exact charge level, to use data manifestly distinct from the reference
data.

This works for the regular AF experiment too; unlike with the singular
one, we are not requiring different outcomes of formation or even
different spacetimes, but the **data** will be different.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

/-- An observable of the physical initial metric.

For each boundary point x, take the compactified inverse metric there,
and apply to two copies of the defining covector. This squared norm is
calculated here by supremum over vectors v. Take its maximum over x.

Also, informally, `grade` is intrinsic (minus a limiting scalar
curvature with a normalization). -/
def IData.grade (d : IData) : ℝ :=
  ⨆ z : sph 2 × sph 2,
    let x := z.1.1; let v := z.2.1
    (x ⬝ᵥ v) ^ 2 /
    limUnder (𝓝[interior disk] x) (fun y => defZ (tx 0 y) ^ 2 * bil (d.h y) v v)

/-- On any nonempty open set one can move off any given grade level,
openly, without losing a specified charge vector. -/
class Contrast : Prop where
  other {U : Set IData} (open_ : IData.Open U) (d : IData) (hd : d ∈ U) (c : ℝ) :
    ∃ V ⊆ U, IData.Open V ∧ (∃ d' ∈ V, d'.charges = d.charges) ∧
      ∀ d' ∈ V, d'.grade ≠ c

lemma Scale.Meets.distinct [Contrast] {r : Scale} {k : ℕ} {P : Universe → Prop}
    (h : r.Meets k P) :
    r.Meets k (fun X => P X ∧ X.data.grade ≠ r.ref.data.grade) := by
  obtain ⟨U, hopen, ⟨d, hd, he⟩, gets⟩ := h
  obtain ⟨V, sub, hv, ⟨d', hv', he'⟩, ne⟩ := Contrast.other hopen d hd r.ref.data.grade
  refine ⟨V, hv, ⟨d', hv', he'.trans he⟩, fun d hd => ?_⟩
  obtain ⟨X, rfl, hc, hp⟩ := gets d (sub hd)
  exact ⟨X, rfl, hc, hp, ne _ hd⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
