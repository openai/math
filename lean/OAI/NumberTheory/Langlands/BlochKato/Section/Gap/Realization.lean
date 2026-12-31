module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap
public import OAI.NumberTheory.Langlands.RankedLimit
import OAI.Topology.Langlands.LatticeCompletion
import Mathlib.Topology.MetricSpace.Completion

/-!
# Completion for finite gap

Realize a gap on a bounded lattice as long as all values are finite,
via a lattice map into a rank complete lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Gap

open scoped ENNReal
open _root_.Topology

universe u
variable {A : Type u} [Lattice A] [BoundedOrder A] (g : Gap A)

/-- A separated rank completion of a gap. -/
structure Realization where
  carrier : Type u
  [lattice : CompleteLattice carrier]
  [ranked : Ranked carrier]
  [metric : MetricSpace carrier]
  [compat : RankMetric carrier]
  [ok : CutOK carrier]
  proj : A → carrier
  dense : DenseRange proj
  proj_sup (x y) : proj (x ⊔ y) = proj x ⊔ proj y
  proj_inf (x y) : proj (x ⊓ y) = proj x ⊓ proj y
  proj_bot : proj ⊥ = ⊥
  proj_top : proj ⊤ = ⊤
  rk_proj (x) : rk (proj x) = (g x ⊥).toReal

attribute [instance] Realization.lattice Realization.ranked Realization.metric
  Realization.compat Realization.ok
attribute [simp] Realization.proj_sup Realization.proj_inf Realization.proj_bot Realization.proj_top

/-- Finite gap values. -/
structure Finite : Prop where
  lt : ∀ x y, g x y < ⊤

variable {g}

namespace Finite

open Topology.Langlands

variable (h : g.Finite)
include h

section
omit [BoundedOrder A]

theorem ne_top (x y) : g x y ≠ ⊤ := (h.lt x y).ne

theorem real_le_add {r : ℝ≥0∞} {x y u v} (e : r ≤ g x y + g u v) :
    r.toReal ≤ (g x y).toReal + (g u v).toReal := by
  rw [← ENNReal.toReal_add (h.ne_top _ _) (h.ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h.ne_top _ _, h.ne_top _ _⟩) e

theorem real_triangle (x y z) :
    (g x z).toReal ≤ (g x y).toReal + (g y z).toReal :=
  h.real_le_add (g.triangle ..)

theorem real_add {x y z} (hy : y ≤ x) (hz : z ≤ y) :
    (g x y).toReal + (g y z).toReal = (g x z).toReal := by
  rw [← ENNReal.toReal_add (h.ne_top _ _) (h.ne_top _ _), g.add hy hz]

/-- Pseudometric of a finite gap. -/
@[instance_reducible]
def pseudo : PseudoMetricSpace A where
  dist x y := (g x y).toReal + (g y x).toReal
  dist_self x := by simp
  dist_comm _ _ := add_comm ..
  dist_triangle x y z := by
    rw [add_add_add_comm]
    exact add_le_add (h.real_triangle ..) ((h.real_triangle ..).trans_eq (add_comm ..))

end

theorem real_inf (x y) :
    (g x y).toReal = (g x ⊥).toReal - (g (x ⊓ y) ⊥).toReal := by
  rw [eq_sub_iff_add_eq]
  simpa only [g.inf] using h.real_add (show x ⊓ y ≤ x from inf_le_left) bot_le

theorem real_sup (x y) :
    (g x y).toReal = (g (x ⊔ y) ⊥).toReal - (g y ⊥).toReal := by
  rw [eq_sub_iff_add_eq]
  simpa only [g.sup] using h.real_add (show y ≤ x ⊔ y from le_sup_right) bot_le

open UniformSpace LatticeCompletion

omit [BoundedOrder A] in
private theorem uniform_aux (op : A → A → A)
    (hop : ∀ x y u v, g (op x u) (op y v) ≤ g x y + g u v) :
    letI := h.pseudo
    UniformContinuous₂ op := by
  let := h.pseudo
  refine LipschitzWith.uniformContinuous (K := 2) ?_
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  calc dist (op x.1 x.2) (op y.1 y.2)
    _ ≤ dist x.1 y.1 + dist x.2 y.2 := by
      exact (add_le_add (h.real_le_add (hop ..)) (h.real_le_add (hop ..))).trans_eq
        (add_add_add_comm ..)
    _ ≤ _ := by
      rw [NNReal.coe_ofNat, two_mul, Prod.dist_eq]
      exact add_le_add (le_max_left ..) (le_max_right ..)

theorem realization : Nonempty (Realization g) := by
  let := h.pseudo
  have : LatticeCompletion.Uniform A :=
    ⟨h.uniform_aux _ (fun _ _ _ _ => g.sup_cross ..),
     h.uniform_aux _ (fun _ _ _ _ => g.inf_cross ..)⟩
  let r (x : Completion A) := dist x ⊥
  have rc (x : A) : r x = (g x ⊥).toReal := by
    show dist (x : Completion A) ↑(⊥ : A) = _
    rw [Completion.dist_eq]
    change (g x ⊥).toReal + (g ⊥ x).toReal = _
    simp
  have dr (x y : Completion A) : dist x y = r (x ⊔ y) - r (x ⊓ y) := by
    induction x,y using Completion.induction_on₂
    · exact isClosed_eq (by fun_prop) (by unfold r; fun_prop)
    · rw [← coe_sup, ← coe_inf, rc, rc, Completion.dist_eq]
      rename_i x y
      change (g x y).toReal + (g y x).toReal = _
      rw [h.real_sup x y, h.real_inf y x, inf_comm y x, sub_add_sub_cancel]
  have vr (x y : Completion A) : r (x ⊔ y) + r (x ⊓ y) = r x + r y := by
    induction x,y using Completion.induction_on₂
    · unfold r; exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [← coe_sup, ← coe_inf, rc, rc, rc, rc, ← sub_eq_sub_iff_add_eq_add,
        ← h.real_sup, ← h.real_inf]
  have sr : StrictMono r := by
    intro x y hxy
    have hd : 0 < dist x y := dist_pos.mpr hxy.ne
    rwa [dr, sup_eq_right.mpr hxy.le, inf_eq_left.mpr hxy.le, sub_pos] at hd
  let : Ranked (Completion A) := ⟨r, sr, vr⟩
  have : RankMetric (Completion A) :=
    ⟨fun x y => (dr x y).trans (rdist_eq x y).symm⟩
  have : RankCC (Completion A) := RankMetric.rankCC_of_completeSpace _
  let := Ranked.completeLattice (Completion A)
  have : CutOK (Completion A) := { rk_bot := dist_self _ }
  exact ⟨{
    carrier := Completion A
    proj := (↑)
    dense := Completion.denseRange_coe
    proj_sup := coe_sup
    proj_inf := coe_inf
    proj_bot := rfl
    proj_top := rfl
    rk_proj := rc
  }⟩

end Finite

namespace Realization

variable (R : Realization g)

theorem mono : Monotone R.proj := fun _ _ h => sup_eq_right.mp (by rw [← proj_sup, sup_eq_right.mpr h])

theorem gap_proj (h : g.Finite) (x y) : gap (R.proj x) (R.proj y) = (g x y).toReal := by
  rw [gap, ← proj_inf, rk_proj, rk_proj, h.real_inf x y]

theorem proj_le (h : g.Finite) {x y} : R.proj x ≤ R.proj y ↔ g x y = 0 := by
  rw [← gap_eq_zero, gap_proj _ h, ENNReal.toReal_eq_zero_iff, or_iff_left (h.ne_top _ _)]

end Realization

end Gap

end OAI.NumberTheory.Langlands.BlochKato.Section
