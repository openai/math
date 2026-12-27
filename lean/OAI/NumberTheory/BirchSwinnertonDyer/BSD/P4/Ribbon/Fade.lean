module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ghost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Route

/-!
# Omitting unchanged leaves

Pure geometry. Under a switch, if one omits leaves equally on both
sides, retaining roots on both sides, one still has a switch, provided
the target isn't dead. Used with ghosts and sparse moves.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open P3.Stars

variable {X Y : Ribbon} {s : Set ℝ}

/-- Extend positivity to omitted leaves when possible. -/
lemma extend_keep (hx : X.star.mask.Nonempty) (rx : X.star.root ∈ s)
    {t : ℝ → ℝ} {g} (h : (X.keep s).star.Positive t g) :
    ∃ t' g', X.star.Positive t' g' ∧ Set.EqOn t' t s ∧ Set.EqOn g' g s := by
  classical
  obtain ⟨p, hp⟩ := hx
  let r := X.star.root
  let t' := s.piecewise t (fun i => p.t i - p.t r + t r)
  let g' := s.piecewise g (fun i => p.g i * (p.g r)⁻¹ * g r)
  have et : Set.EqOn t' t s := fun _ hi => Set.piecewise_eq_of_mem _ _ _ hi
  have eg : Set.EqOn g' g s := fun _ hi => Set.piecewise_eq_of_mem _ _ _ hi
  refine ⟨t',g',fun i hi => ?_,et,eg⟩
  rw [et rx,eg rx]
  by_cases e : i ∈ s
  · rw [et e,eg e]
    exact h i ((X.leaf_keep s).mpr ⟨hi,e⟩)
  · simpa [t',g',e,r] using X.star.positive hp i hi

lemma face_keep_iff (rx : X.star.root ∈ s) (i) :
    i ∈ (X.keep s).star.face ↔ i ∈ X.star.face ∧ i ∈ s := by
  by_cases h : i = X.star.root <;> simp [h,rx]

lemma star_keep_le (h : X.star ≤ Y.star) (hy : Y.star.mask.Nonempty)
    (rx : X.star.root ∈ s) (ry : Y.star.root ∈ s) :
    (X.keep s).star ≤ (Y.keep s).star := by
  refine (Aster.le_iff_edge ..).mpr ⟨fun i e => ?_,fun t g hp i hi => ?_⟩
  · rw [face_keep_iff ry]
    exact ((face_keep_iff rx i).mp e).imp_left (fun k => h.1 k)
  · obtain ⟨t',g',hw,et,eg⟩ := extend_keep hy ry hp
    obtain ⟨hx,hs⟩ := (X.leaf_keep s).mp hi
    have he := ((Aster.le_iff_edge ..).mp h).2 t' g' hw i hx
    simpa only [Aster.edge,et rx,eg rx,et ry,eg ry,et hs,eg hs] using! he

namespace Switch

lemma keep (h : Switch X Y) (hy : Y.star.mask.Nonempty)
    (rx : X.star.root ∈ s) (ry : Y.star.root ∈ s) :
    Switch (X.keep s) (Y.keep s) := by
  refine ⟨star_keep_le h.star hy rx ry,h.base,?_⟩
  by_cases e : X.star.root = Y.star.root
  · rw [Aster.switch_same (by simpa using e)]
    exact (Aster.switch_same e).mp h.coeff
  · rw [Aster.switch_move (by simpa using e)]
    exact (Aster.switch_move e).mp h.coeff

end Switch

variable (X) (p : Place ℚ) {i : ℝ}

lemma patch_base_in (hi : i ∈ s) : (X.patch p s).base i = X.base i :=
  X.reset_of_eq _ _ (X.patchWidth_mem s hi)

lemma patch_base_out (hi : i ∉ s) :
    (X.patch p s).base i =
      X.base i + (X.target i - X.width i) • P2.Pole.atBase p := by
  rw [patch,base_reset,patchWidth,ite_eq_right hi]

lemma ghost_base_in (hi : i ∈ s) : (X.ghost p s).base i = X.base i :=
  X.patch_base_in _ hi

lemma ghost_base_out (hi : i ∉ s) :
    (X.ghost p s).base i =
      X.base i + (X.target i - X.width i) • P2.Pole.atBase p.spare :=
  X.patch_base_out _ hi

variable {X}

lemma ghost_base_eq_off (base : Set.EqOn X.base Y.base sᶜ)
    (tgt : Set.EqOn X.target Y.target sᶜ) :
    Set.EqOn (X.ghost p s).base (Y.ghost p s).base sᶜ := by
  intro i hi
  rw [ghost_base_out _ _ hi,ghost_base_out _ _ hi,width,width,base hi,tgt hi]

lemma ghost_base_le (h : X.base ≤ Y.base)
    (base : Set.EqOn X.base Y.base sᶜ) (tgt : Set.EqOn X.target Y.target sᶜ) :
    (X.ghost p s).base ≤ (Y.ghost p s).base := by
  intro i
  by_cases hi : i ∈ s
  · rw [ghost_base_in _ _ hi,ghost_base_in _ _ hi]
    exact h i
  · exact (ghost_base_eq_off p base tgt hi).le

lemma Switch.to_ghost (h : Switch X Y) (hy : Y.star.mask.Nonempty)
    (rx : X.star.root ∈ s) (ry : Y.star.root ∈ s)
    (base : (X.ghost p s).base ≤ (Y.ghost p s).base) :
    Switch (X.ghost p s) (Y.ghost p s) :=
  let g := h.keep hy rx ry
  ⟨g.star,base,g.coeff⟩

lemma Switch.unchanged (h : Switch X Y) (hy : Y.star.mask.Nonempty)
    (rx : X.star.root ∈ s) (ry : Y.star.root ∈ s)
    (base : Set.EqOn X.base Y.base sᶜ) (tgt : Set.EqOn X.target Y.target sᶜ) :
    Switch (X.ghost p s) (Y.ghost p s) :=
  h.to_ghost p hy rx ry (ghost_base_le p h.base base tgt)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
