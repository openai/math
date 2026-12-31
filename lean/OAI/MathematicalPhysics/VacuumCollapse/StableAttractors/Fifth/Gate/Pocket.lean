module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabelSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Finding room

For the local placement condition at gates with no prints. To reserve
a uniform angular neighborhood free of all beams, often we have only
finitely many **limit** labels to consider; avoid their directions by a
margin. We can arrange the frequency bounds at the same time.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate

set_option autoImplicit false

open Filter Topology

/-- Label constraints leaving room at `d`. -/
def Pocket (d : X 3) (C : ℝ) (l : Label) : Prop :=
  C⁻¹ < l.freq ∧ l.freq < C ∧ C⁻¹ < dist l.dir d

namespace Pocket

lemma room {g : Gate} {d : X 3} {C : ℝ} (hd : len d = 1)
    (np : ∀ a, ¬g.Printing a) (h : ∀ a ∈ g.ports, Pocket d C (g.label a)) :
    g.Room C d := by
  refine ⟨hd, fun a ha => (np a ha).elim, fun a ha => ?_⟩
  obtain ⟨lo, hi, gap⟩ := h a ha
  rw [dist_eq_norm] at gap
  exact ⟨lo.le, hi.le, fun _ => gap.le.trans (norm_le_len _)⟩

variable {ι : Type*}

/-- Find the margin with a fixed choice of direction. -/
lemma at_direction (d : X 3) (s : Finset ι) (L : ι → Label)
    (h : ∀ i ∈ s, (L i).Ok) (hne : ∀ i ∈ s, (L i).dir ≠ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, Pocket d C (L i) := by
  refine ((eventually_gt_atTop (0 : ℝ)).and ?_).exists
  apply (eventually_all_finite s.finite_toSet (p := fun i C => Pocket d C (L i))).mpr
  intro i hi
  exact (tendsto_inv_atTop_zero.eventually (gt_mem_nhds (h i hi).1)).and
    ((eventually_gt_atTop _).and
      (tendsto_inv_atTop_zero.eventually (gt_mem_nhds (dist_pos.mpr (hne i hi)))))

private lemma find_direction (s : Finset ι) (L : ι → Label) :
    ∃ d : X 3, len d = 1 ∧ ∀ i ∈ s, (L i).dir ≠ d := by
  obtain ⟨t, ht, miss⟩ := (Set.Icc_infinite zero_lt_one).exists_notMem_finset
    (s.image fun i => (L i).dir 0)
  refine ⟨![t, Real.sqrt (1 - t^2), 0], ?_, fun i hi e =>
    miss (Finset.mem_image.mpr ⟨i, hi, congrFun e 0⟩)⟩
  have hsq := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (n := 2) ht.1 ht.2))
  simp [len, Fin.sum_univ_three, hsq]

/-- Find uniform margin and pole for all labels near a finite family. -/
lemma around (s : Finset ι) (L : ι → Label) (h : ∀ i ∈ s, (L i).Ok) :
    ∃ C : ℝ, 0 < C ∧ ∃ d, len d = 1 ∧ ∀ i ∈ s, ∀ᶠ l in 𝓝 (L i), Pocket d C l := by
  obtain ⟨d, hd, hne⟩ := find_direction s L
  obtain ⟨C, hC, p⟩ := at_direction d s L h hne
  have op : IsOpen {l | Pocket d C l} :=
    (isOpen_lt continuous_const Label.continuous_freq).inter
      ((isOpen_lt Label.continuous_freq continuous_const).inter
        (isOpen_lt continuous_const (Label.continuous_dir.dist continuous_const)))
  exact ⟨C, hC, d, hd, fun i hi => op.mem_nhds (p i hi)⟩

end Pocket

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate
