module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewAccess
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Wedge harbors

Wrappers, but on wedge: harbor with past picks,
view regularity even on pasts, and view inclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Fourth.I

variable [Epoch]

@[expose] def wedgeH [Cur] (a : ℝ) := Harbor.bestPast (wedge a)

variable {a b γ : ℋ ℝ}

lemma Wedges.wedge_safe (h : Wedges) (ha : Ev (a ∈ levels)) : K.Safe (wedgeH a) := by
  obtain ⟨C, hC⟩ := h.geom
  change K.Safe (Harbor.bestPast (wedge a))
  apply Scale.safe_bestPast_of_geom C
  evt [hC, ha]
  exact ⟨hC.one_le, (hC.level a ha).closed, (hC.level a ha).cones⟩

lemma wedgeH_small [Cur] (a : ℝ) : (wedgeH a).δ ≤ 0.01 :=
  Harbor.pastAperture_le _

lemma wedge_access : (View.all K (X 4)).Access (wedgeV a) (wedgeH a).picks :=
  View.picks_access (H := wedgeH a)

lemma wedge_self_access : (wedgeV a).Access (wedgeV a) (wedgeH a).picks :=
  View.picks_self_access (H := wedgeH a)

lemma wedge_before : Ev (∀ x, ∀ y ∈ (wedgeH a).picks x, y 0 ≤ x 0) :=
  View.bestPast_before (wedge a)

variable {x : ℝ}

namespace Wedges
variable (h : Wedges)
include h

lemma wedge_reg (ha : Ev (a ∈ levels)) : (wedgeV a).Reg x :=
  (h.wedge_safe ha).reg

lemma wedge_through_reg (ha : Ev (a ∈ levels)) (t : ℋ ℝ) :
    ((wedgeV a).through t).Reg x :=
  (h.wedge_safe ha).reg_of_access (fun _ hy => hy.1)
    (wedge_self_access.through wedge_before t)

lemma wed_reg (ha : Ev (a ∈ levels)) (hg : K.Bd 0 γ) :
    (wed a γ).Reg x :=
  (h.wedge_reg ha).growth hg

lemma wed_through_reg (ha : Ev (a ∈ levels)) (hg : K.Bd 0 γ) (t : ℋ ℝ) :
    ((wed a γ).through t).Reg x :=
  (h.wedge_through_reg ha t).growth hg

lemma wedge_mono (ha : Ev (a ∈ levels)) (hb : Ev (b ∈ levels)) (le : Ev (a ≤ b)) :
    (wedgeV a).Sub (wedgeV b) := by
  apply View.of_sub
  obtain ⟨_, g⟩ := h.geom
  evt [g, ha, hb, le]
  exact g.mono ha hb le

lemma wedge_subset (ha : Ev (a ∈ levels)) : (wedgeV a).Sub (workV a) := by
  apply View.of_sub
  obtain ⟨_, g⟩ := h.geom
  evt [g, ha]
  exact (g.level _ ha).subset

lemma wed_mono (ha : Ev (a ∈ levels)) (hb : Ev (b ∈ levels)) (le : Ev (a ≤ b)) :
    (wed a γ).Sub (wed b γ) :=
  fun p hp => ⟨(h.wedge_mono ha hb le p hp).1, .refl⟩

lemma wed_subset (ha : Ev (a ∈ levels)) : (wed a γ).Sub (full a γ) :=
  fun p hp => ⟨(h.wedge_subset ha p hp).1, .refl⟩

end Wedges

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
