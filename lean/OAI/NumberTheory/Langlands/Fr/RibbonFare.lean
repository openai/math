module

public import OAI.NumberTheory.Langlands.Fr.RibbonMelt
public import OAI.NumberTheory.Langlands.Fr.Height

/-!
Degree bookkeeping. Deleting one pick from the front of a cell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "Mod" => Submodule A (ι → R)

variable [Fintype ι] [DecidableEq ι]
variable (g : GL ι ℚ_[p])

/-- Per-depth rate from a fixed top. -/
def fare (g : GL ι ℚ_[p]) (x : Fr p ι) : ℝ :=
  deg x - (deg (rat g) : ℝ)

section

variable [DegreeAPI p]

lemma deg_of_deck_eq {x y : Fr p ι} (h : deck x = deck y) : deg x = deg y :=
  le_antisymm ((subAt_of_deck_le h.ge _).deg_le one_pos)
    ((subAt_of_deck_le h.le _).deg_le one_pos)

lemma fare_of_deck_eq {x y : Fr p ι} (h : deck x = deck y) : fare g x = fare g y := by
  simp only [fare, deg_of_deck_eq h]

lemma Cell.Fit.deg_lower {c : Cell p ι} (h : c.Fit) :
    deg c.lower = deg c.frame + c.pick.card := by
  rw [Cell.lower, deg_mul]
  congr 1
  rw [deg, Cell.diagFr_val, Matrix.det_diagonal]
  simp only [apply_ite Units.val, Units.val_one, ← Finset.prod_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  induction c.pick.card with
  | zero => rw [pow_zero, ord_one, Int.natCast_zero]
  | succ n ih =>
    rw [pow_succ, ord_mul (c.factor.isUnit.pow _) c.factor.isUnit, ih, h.ord,
      Int.natCast_succ]

lemma Ribbon.Fit.deg_last {α : Type} {r : Ribbon p ι α} {c : α → Cell p ι} (hr : r.Fit c) :
    (deg r.last : ℝ) = deg r.first + r.sum c (fun _ _ => 1) := by
  refine hr.induction (motive := fun r =>
    (deg r.last : ℝ) = deg r.first + r.sum c (fun _ _ => 1)) ?_ ?_
  · intro r h he
    simp [Ribbon.sum, h, deg_of_deck_eq he]
  · intro r s a h hl hu hd hc _ ih
    rw [hl, ih, hd, hc.deg_lower, deg_of_deck_eq hu]
    simp [Ribbon.sum, h, add_assoc]

end

namespace Cell

variable {c : Cell p ι} {i : ι}

def onePick (c : Cell p ι) (i : ι) := { c with pick := {i} }

lemma Fit.onePick (hc : c.Fit) (i : ι) : (c.onePick i).Fit := ⟨hc.integral, hc.ord⟩

@[simps] def erase (c : Cell p ι) (i : ι) : Cell p ι :=
  ⟨(c.onePick i).lower, c.pick.erase i, c.factor⟩

lemma erase_lower (hi : i ∈ c.pick) : (c.erase i).lower = c.lower := by
  rw [lower, erase_frame, lower, mul_assoc, ← map_mul, lower]
  simp only [onePick, erase_pick, erase_factor]
  refine congrArg (fun x => c.frame * diagFr x) (funext fun j => ?_)
  by_cases h : j = i
  · subst j
    simp [hi]
  · simp [h]

lemma Fit.erase (hc : c.Fit) (i : ι) : (c.erase i).Fit := ⟨hc.integral, hc.ord⟩

lemma Fit.fare_erase [DegreeAPI p] (hc : c.Fit) (i : ι) :
    fare g (c.erase i).frame = fare g c.frame + 1 := by
  rw [fare, fare, erase_frame, (hc.onePick i).deg_lower]
  simp only [Cell.onePick, Finset.card_singleton, Nat.cast_one, Int.cast_add, Int.cast_one]
  ring

lemma paint_erase (hi : i ∈ c.pick) (f : ι → ℝ) :
    c.paint f = lag (f i) (thread c.frame i) ⊔ (c.erase i).paint f := by
  have hth (j : ι) (hj : j ≠ i) : thread (c.erase i).frame j = thread c.frame j := by
    simp [thread, erase_frame, col_lower, onePick, hj]
  refine eq_of_forall_ge_iff fun _ => ?_
  rw [sup_le_iff, paint_le, paint_le, erase_pick]
  simp only [Finset.mem_erase]
  constructor
  · exact fun h => ⟨h i hi, fun j hj => by rw [hth j hj.1]; exact h j hj.2⟩
  · rintro ⟨h, h'⟩ j hj
    by_cases he : j = i
    · exact he.symm ▸ h
    rw [← hth j he]
    exact h' j ⟨he, hj⟩

lemma paint_peel (hi : i ∈ c.pick) {f : ι → ℝ} (h : ∀ j ∈ c.pick, f j ≤ f i)
    {M : Mod} (hm : lag (f i) (deck c.lower) ≤ M) :
    c.paint f ⊔ M = lag (f i) (deck c.frame) ⊔ ((c.erase i).paint f ⊔ M) := by
  apply le_antisymm
  · rw [paint_erase hi, sup_assoc]
    exact sup_le_sup (lag_mono (thread_le_deck _)) le_rfl
  · refine sup_le ((lag_frame_le h).trans (sup_le_sup le_rfl hm)) ?_
    rw [paint_erase hi, sup_assoc]
    exact le_sup_right

end Cell
end OAI.NumberTheory.Langlands.Fr
