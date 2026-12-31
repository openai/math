module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveNorm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveLaw

/-!
# Testing on components
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false

public section
noncomputable section

variable {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]
  {f g : F} {k : ℕ} {s : ℝ}

theorem has_iff : Has k s f ↔ Rep f ∧ ∀ i, DSS.Has k s (tap i f) := valid_iff _ _

theorem Has.rep (h : Has k s f) : Rep f := (has_iff.mp h).1

theorem Has.tap (h : Has k s f) (i : Tap F) : DSS.Has k s (tap i f) := (has_iff.mp h).2 i

theorem norm_le {r : ℝ} :
    norm k s f ≤ r ↔ ∀ i, DSS.hnorm k s (tap i f) ≤ r := size_le _ _ _

theorem norm_tap (i : Tap F) : DSS.hnorm k s (tap i f) ≤ norm k s f := norm_le.mp le_rfl i

theorem bd_iff {r : ℝ} :
    Bd k s f r ↔ Rep f ∧ ∀ i, DSS.Bd k s (tap i f) r := by
  rw [Bd, has_iff, norm_le, and_assoc, ← forall_and]
  rfl

theorem strip_le {a : ℤ} {r : ℝ} :
    strip a s f ≤ r ↔ ∀ i, Torus.hnorm s (DSS.loc DSS.χ a (tap i f)) ≤ r := size_le _ _ _

theorem ub_iff {r : ℝ} :
    Ub s f r ↔ Rep f ∧ ∀ i, DSS.Ub s (tap i f) r := valid_iff _ _

theorem c_iff {n : ℕ∞} :
    C n f ↔ Rep f ∧ ∀ i, COn n (tap i f) ({0}ᶜ) := valid_iff _ _

theorem Mode.tap {ω : ℝ} (h : Mode ω f g) (i : Tap F) :
    Mode ω (tap i f) (tap i g) := by
  intro t ht
  rw [← scale_ch i ht, ← scale_ch i ht, (h t ht).1, (h t ht).2]
  simp only [map_sub, map_smul, map_add, true_and]

theorem CSS.tap (h : CSS f) (i : Tap F) :
    CSS (tap i f) := by
  intro t ht
  rw [← scale_ch i ht, h t ht]

theorem Periodic.tap (h : Periodic k f) (i : Tap F) :
    Periodic k (tap i f) := by
  unfold Periodic at h ⊢
  rw [← scale_ch i (pow_pos (by norm_num) _), h]

theorem periodic_iff (hf : Rep f) :
    Periodic k f ↔ ∀ i, DSS.Per k (tap i f) := by
  refine ⟨fun h i x => congrFun (h.tap i) x, fun h => ?_⟩
  have hp : (0 : ℝ) < 2 ^ k := pow_pos (by norm_num) _
  refine Lawful.ext (hf.scale hp) hf fun i => ?_
  rw [scale_ch i hp]
  exact funext (h i)

theorem Has.periodic (h : Has k s f) : Periodic k f :=
  (periodic_iff h.rep).mpr fun i => (h.tap i).per

theorem Has.ub_iff_strip (h : Has k s f) (r : ℝ) :
    Ub s f r ↔ ∀ i, strip i s f ≤ r := by
  refine ⟨fun hg i => strip_le.mpr fun j => ((ub_iff.mp hg).2 j i).2, fun hg => ?_⟩
  exact ub_iff.mpr ⟨h.rep, fun j i => ⟨(h.tap j).has i, strip_le.mp (hg i) j⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear
