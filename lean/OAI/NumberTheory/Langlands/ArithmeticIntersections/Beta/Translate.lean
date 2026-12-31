module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ChamberBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Vision
public import OAI.NumberTheory.Langlands.Study.StudyLine
import OAI.NumberTheory.Langlands.Tilt.Promotion

/-! # A scan in translated line coordinate -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open Literal BLine Study

variable (p : ℕ) [Fact p.Prime]

open Polynomial in
def flatPanel : Panel p where
  F := X
  monic := monic_X
  bound i j := by
    rw [coeff_X]; split
    · rw [coeff_one]; split <;> simp
    · simp
  alg i j := by
    rw [coeff_X]; split
    · rw [coeff_one]; split <;> simp
    · simp

def fpt (y : Cp p) (h : ‖y‖ ≤ 1) : (flatPanel p).Pt where
  z := y
  u := 0
  norm_z := h
  norm_u := by simp
  eqn := by simp [flatPanel, baseEval]
  deriv := by norm_num [flatPanel, baseEval]

variable {p} (a : Params p) (n : ℕ) (τ : C p) (hτ : 1 ≤ ‖τ‖)

def turnDom : Set (BLine (C p)) := {v | v 0 < ‖τ‖}

lemma turnDom_open : IsOpen (turnDom τ) :=
  isOpen_lt ((continuous_apply _).comp continuous_induced_dom) continuous_const

include hτ in
lemma coord_turnDom {x} (hx : pt x ∈ turnDom τ) : ‖((x - a.center) / τ).val n‖ ≤ 1 := by
  rw [Tilt.norm_val_le_one_iff, norm_div, ← dist_eq_norm_sub, div_le_one (by positivity)]
  refine (IsUltrametricDist.dist_triangle_max x 0 a.center).trans
    (max_le (show pt x 0 < ‖τ‖ from hx).le ?_)
  rw [dist_zero_left, Params.norm_center]
  exact (rad_lt ..).le.trans hτ

variable [IsAlgClosed (C p)]

open Classical in
def turned : Scan (line (C p)) where
  dom := turnDom τ
  region := Set.subset_univ _
  isOpen_pt h := continuous_pt.continuousAt ((turnDom_open τ).mem_nhds h)
  z := fun x => (x - a.center) / τ
  u := fun _ => 0
  reg_z := by
    simp only [div_eq_mul_inv]
    exact (line_regOn_id.sub (regOn_const _)).mul (regOn_const _)
  reg_u := regOn_const _
  open_z _ := by
    simp only [div_eq_mul_inv]
    have h : τ ≠ 0 := norm_pos_iff.mp (by positivity)
    exact ((Homeomorph.subRight _).trans (.mulRight₀ _ (inv_ne_zero h))).map_nhds_eq _ |>.ge
  N := n
  P := flatPanel p
  focus x := if h : pt x ∈ turnDom τ then fpt p _ (coord_turnDom a n τ hτ h)
    else fpt p 0 (by simp)
  z_eq h := by simp [h, fpt]
  u_le h := by norm_num [h, fpt]

def translated : Scan (line (C p)) := turned a n 1 (by simp)

lemma translated_spec (D : Chamber a) :
    (translated a n).z = (fun x => x - a.center) ∧
    IsOpen (translated a n).dom ∧ D.box.set ⊆ (translated a n).dom := by
  refine ⟨funext fun _ => div_one _, turnDom_open 1, fun _ h => ?_⟩
  exact (D.eval_le h).trans_lt (a.outer_lt.trans_eq (norm_one (α := C p)).symm)

/-- Scaled scan covering a disk of arbitrarily large radius, with unscaling
factor for exact evaluation matrices in the translated stage-`n` coordinate. -/
theorem turn (D : Chamber a) (R : ℝ) :
    ∃ (τ : C p) (h : 1 ≤ ‖τ‖) (α : Cp p), α ≠ 0 ∧ α ∈ algField p ∧
      let s := turned a n τ h
      IsOpen s.dom ∧ D.box.set ⊆ s.dom ∧ {v | v 0 ≤ R} ⊆ s.dom ∧
        ∀ x, pt x ∈ s.dom →
          α * (s.focus x).z = (x - a.center).val n ∧
          (x ∈ s.spots ↔ (x - a.center).sharp ∈ algField p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let b := (beta p 0)⁻¹
  have hb : 1 < ‖b‖ := by
    unfold b
    rw [norm_inv, norm_beta]
    exact (one_lt_inv₀ (rad_pos ..)).mpr (rad_lt ..)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max R 1) hb
  let τ := (b ^ k) ^ (p ^ n)
  have big : max R 1 < ‖τ‖ := by
    unfold τ
    rw [norm_pow, norm_pow]
    exact hk.trans_le (le_self_pow₀ ((le_max_right ..).trans hk.le) (by positivity))
  have h : 1 ≤ ‖τ‖ := (le_max_right ..).trans big.le
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le h)
  have val : τ.val n = (b ^ k).sharp := by
    rw [Tilt.val_pow]
    change _ = (b ^ k).val 0
    simpa only [zero_add] using (b ^ k).val_pow_p_pow n 0
  have alg : (b ^ k).sharp ∈ algField p := by
    rw [map_pow, map_inv₀, sharp_beta_zero]
    exact pow_mem (inv_mem (natCast_mem _ _)) _
  refine ⟨τ, h, τ.val n, ?_, val ▸ alg, turnDom_open τ, ?_, ?_, ?_⟩
  · rw [val, map_pow, map_inv₀, sharp_beta_zero]
    exact pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne'))
  · exact fun _ hg => ((D.eval_le hg).trans_lt a.outer_lt).trans_le h
  · exact fun _ hg => lt_of_le_of_lt hg ((le_max_left ..).trans_lt big)
  · intro x hx
    have hz : τ * (turned a n τ h).z x = x - a.center := mul_div_cancel₀ _ hn
    constructor
    · rw [(turned a n τ h).z_eq hx, ← hz]
      exact (Tilt.val_mul ..).symm
    · have ha : τ.sharp ∈ algField p := by rw [map_pow]; exact pow_mem alg _
      rw [(turned a n τ h).mem_spots hx]
      constructor
      · rw [← hz, map_mul]
        exact fun h' => mul_mem ha h'
      · change _ → ((x - a.center) / τ).sharp ∈ _
        rw [map_div₀]
        exact fun h' => div_mem h' ha

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
