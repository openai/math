module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Slice
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Front
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The edge is on the front at a definite depth

Proof given `Across` (the parts of `Good` pertinent to finding the depth).
In the band, `gap` has the sign of the displacement from edge depth,
positive meaning deeper/inward (the side to be discarded).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

lemma Front.Regular.bijOn {f : Front} (h : f.Regular) :
    BijOn (fun n => (f n).1) {n | rad n = 1} {n | rad n = 1} := by
  refine ⟨fun n _ => h.sphere n, ?_, fun n hn => ⟨_, h.rad_label n, h.fst_label hn⟩⟩
  intro n hn m hm he
  exact (h.label_eq hn).symm.trans ((congrArg f.label he).trans (h.label_eq hm))

namespace Slice

@[simp] lemma edge_hat (s : Slice) (n : V 3) : s.edge (hat n) = s.edge n := by simp [edge]
@[simp] lemma address_hat (s : Slice) (n : V 3) : s.address (hat n) = s.address n := by simp [address]

lemma time_inside {x} (hx : x ∈ band) : time x ∈ Ioo 0.01 5 :=
  ⟨lt_of_lt_of_le (by norm_num) (sub_le_sub_left hx.2 1.5),
    lt_of_le_of_lt (sub_le_sub_left hx.1 1.5) (by norm_num)⟩

lemma time_mem {x} (hx : x ∈ band) : time x ∈ post :=
  Ioo_subset_Icc_self (time_inside hx)

/-- Relative orientation of the edge to the handoff slice. -/
structure Across (s : Slice) (δ : ℝ) : Prop where
  region : ∀ {v}, v ∈ post → ∀ n,
    (s.track v).depth n ∈ Ioo 0.4 0.6 ∧ |(s.track v).depth n - 0.5| < δ
  transverse : ∀ x ∈ band, ∀ n, rad n = 1 →
    0 < deriv (fun u => s.gap u n) x

variable {s : Slice} {δ : ℝ} {n : V 3}
namespace Across

variable (h : s.Across δ)
include h

lemma continuous (hn : rad n = 1) : ContinuousOn (fun x => s.gap x n) band :=
  fun _ hx => (differentiableAt_of_deriv_ne_zero (h.transverse _ hx _ hn).ne').continuousAt.continuousWithinAt

lemma mono (hn : rad n = 1) : StrictMonoOn (fun x => s.gap x n) band :=
  strictMonoOn_of_deriv_pos (convex_Icc ..) (h.continuous hn)
    (fun _ hx => h.transverse _ (interior_subset hx) _ hn)

lemma spec (n : V 3) : s.edge n ∈ band ∧ s.gap (s.edge n) (hat n) = 0 := by
  have le : (0.4:ℝ) ≤ 0.6 := by norm_num
  apply Classical.epsilon_spec (p := fun x => x ∈ band ∧ s.gap x (hat n) = 0)
  exact intermediate_value_Icc le (h.continuous (rad_hat n))
    ⟨sub_nonpos.mpr (h.region (time_mem ⟨le_rfl, le⟩) _).1.1.le,
      sub_nonneg.mpr (h.region (time_mem ⟨le, le_rfl⟩) _).1.2.le⟩

lemma gap_edge (hn : rad n = 1) : s.gap (s.edge n) n = 0 := by simpa [hat_eq hn] using (h.spec n).2

lemma bounds (n : V 3) : s.edge n ∈ Ioo 0.4 0.6 ∧ |s.edge n - 0.5| < δ := by
  obtain ⟨hb, hg⟩ := h.spec n
  rw [gap, sub_eq_zero] at hg
  rw [hg]
  exact h.region (time_mem hb) _

lemma edge_mem (n : V 3) : s.edge n ∈ band := (h.spec n).1

lemma le_edge {x} (hx : x ∈ band) (hn : rad n = 1) : x ≤ s.edge n ↔ s.gap x n ≤ 0 := by
  rw [← (h.mono hn).le_iff_le hx (h.edge_mem n)]
  exact iff_of_eq (congrArg _ (h.gap_edge hn))

lemma eq_edge {x} (hx : x ∈ band) (hn : rad n = 1) : x = s.edge n ↔ s.gap x n = 0 := by
  refine ⟨fun he => he.symm ▸ h.gap_edge hn, fun he => (h.mono hn).injOn hx (h.edge_mem n) ?_⟩
  exact he.trans (h.gap_edge hn).symm

end Across

namespace Good
variable (h : s.Good δ)
include h

lemma across : s.Across δ where
  region hv _ := h.depth _ hv _
  transverse := h.transverse

lemma bijOn : BijOn s.address {n | rad n = 1} {n | rad n = 1} := by
  simpa [addresses] using h.address.bijOn

lemma rad_address (n : V 3) : rad (s.address n) = 1 := by
  simpa [addresses] using h.address.sphere n

lemma hit (hn : rad n = 1) :
    let z := s.track (time (s.edge n)) (s.address n)
    z.1 = s.turn (s.edge n, n) ∧ z.2.1⁻¹ = s.edge n := by
  have hb := h.across.edge_mem n
  rw [Slice.address, hat_eq hn]
  exact ⟨(h.regular _ (time_mem hb)).fst_label (h.turn _ hb _ hn),
    (sub_eq_zero.mp (h.across.gap_edge hn)).symm⟩

end Good

end Slice

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
