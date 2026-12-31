module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation

/-!
# Uniform capture in a compact

Combine saturation with an exhaustion of the open target.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Set

variable {X : Type*} {Y : Type*} [MetricSpace Y] [ProperSpace Y]
  {P : (ℋ X) → Prop} {U : Set Y} {f : ℋ (X → Y)}

/-- If on a `Sat` set all limits exist in the open target, we
land in a fixed compact subset. -/
theorem Sat.uniform_compact (hp : Sat P) (hu : IsOpen U)
    (h : ∀ x : ℋ X, P x → ∃ y ∈ U, Cv (f x) y) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x : ℋ X, P x → Ev (f x ∈ K) := by
  have := hu.locallyCompactSpace
  let S := CompactExhaustion.choice U
  let C n := Subtype.val '' S n
  have in_compact (x : ℋ X) (hx : P x) : ∃ n, Ev (f x ∈ C n) := by
    obtain ⟨y, hy, c⟩ := h x hx
    obtain ⟨n, hn⟩ := S.exists_mem_nhds ⟨y, hy⟩
    exact ⟨n, c (hu.isOpenMap_subtype_val.image_mem_nhds hn)⟩
  obtain ⟨n, hn⟩ := hp.uniform (Q := fun n x => Ev (f x ∈ C n))
    (fun i => (Sat.ev (fun x => f x ∉ C i)).iff (fun _ => Ev.not_iff))
    (fun _ _ _ le e => e.mono fun a => image_mono (S.subset le) a)
    in_compact
  exact ⟨_, (S.isCompact n).image continuous_subtype_val, Subtype.coe_image_subset .., hn⟩

/-- Version on the whole domain. -/
theorem uniform_compact_range (hu : IsOpen U)
    (h : ∀ x : ℋ X, ∃ y ∈ U, Cv (f x) y) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ Ev (∀ x, f x ∈ K) := by
  obtain ⟨K, c, sub, e⟩ := (Sat.const True).uniform_compact (f := f) hu (fun x _ => h x)
  exact ⟨K, c, sub, Ev.forall_iff.mpr fun x => e x trivial⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
