module

public import OAI.Geometry.PlaneColoring.Band.Air.Span
import OAI.Geometry.PlaneColoring.Pipes.Frame.Cover
import OAI.Geometry.PlaneColoring.Cover.Ribbon.Cap

/-! # Air: testing the cap
Given endpoints a, b with positive code (difference in (0,3)), deciding
if t lies strictly in the cap only needs positivity a → t and t → b.
Here cap membership means distance from the point at t to the sum of
the endpoint rays being < 1. Also handles exact unit distances.

Geometry similar to `Ribbon.Cap`, without its lower bound on arc length.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Band.Air
open Pipes Book Angular

namespace Wind
open scoped Real RealInnerProductSpace
open Cover.Ribbon.Cap (scale ray_pair)

def positive (d : GapI) : Bool := d != 0 && d.ult 6
def interior (p q : GapI) : Bool := positive p && positive q
def boundary (p q : GapI) : Bool := p == 0 || q == 0

private lemma positive_nonneg {a b : ℝ} (h : 0 ≤ b-a) (h' : b-a < 6) :
    positive (code a b) ↔ 0 < b-a ∧ b-a < 3 := by
  have c := (code_cut h h' 0).2
  have c' := (code_cut h h' 3).1
  norm_num only [mul_zero, Nat.cast_zero, Nat.cast_ofNat] at c c'
  have key : ∀ d : GapI, positive d ↔ ¬ d.toNat ≤ 0 ∧ d.toNat < 6 := by decide
  rw [key, c, not_le, c']

private lemma positive_real {a b : ℝ} (h : -3 < b-a) (h' : b-a < 6) :
    positive (code a b) ↔ 0 < b-a ∧ b-a < 3 := by
  rcases lt_or_ge (b-a) 0 with l|l
  · have : code a b = code a (b+6) := by
      simp [code]
    rw [this, positive_nonneg (by linarith) (by linarith)]
    exact iff_of_false (by rintro ⟨_,_⟩; linarith) (by rintro ⟨_,_⟩; linarith)
  · exact positive_nonneg l h'

private lemma code_zero {a b : ℝ} (h : |b-a| < 6) :
    code a b = 0 ↔ b = a := by
  rw [code, ← show gapI 0 = 0 from rfl, gapI_injective.eq_iff,
      gap_eq_zero, ← ray_eq_ray_iff_coe]
  exact ⟨ray_inj h, congrArg ray⟩

private lemma dist_center {r s x y : ℝ} (h : 0 < r)
    (hx : |s-x| ≤ 3) (hy : |s-y| ≤ 3) :
    dist (r • ray s) (ray x) < dist (r • ray s) (ray y) ↔ |s-x| < |s-y| := by
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
    norm_sub_sq_real, norm_sub_sq_real, norm_ray, norm_ray, add_lt_add_iff_right,
    sub_lt_sub_iff_left, real_inner_smul_left, real_inner_smul_left,
    mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2), mul_lt_mul_iff_right₀ h,
    inner_ray_lt_iff hy hx]

private lemma scale_pos {t : ℝ} (h : 0 < t) (h' : t < 3/2) :
    0 < scale t := by
  rw [scale]
  refine mul_pos (by norm_num) ?_
  have q : |t-0| < 3/2 := by simpa [abs_of_pos h]
  have := (inner_ray_pos (le_trans q.le (by norm_num))).mpr q
  rwa [inner_ray, sub_zero] at this

private lemma probe_real {a b t : ℝ} (h : 0 < b-a) (h' : b-a < 3)
    (ht : |(a+b)/2-t| ≤ 3) :
    (dist (ray a + ray b) (ray t) < 1 ↔ interior (code a t) (code t b)) ∧
    (dist (ray a + ray b) (ray t) = 1 ↔ boundary (code a t) (code t b)) := by
  have haeq : |(a+b)/2-a| = (b-a)/2 := by rw [abs_of_pos (by linarith)]; ring
  have ha : |(a+b)/2-a| ≤ 3 := by rw [haeq]; linarith
  have hr := scale_pos (by linarith : 0 < (b-a)/2) (by linarith)
  have e := ray_pair ((a+b)/2) ((b-a)/2)
  rw [show (a+b)/2-(b-a)/2 = a by ring, show (a+b)/2+(b-a)/2 = b by ring] at e
  obtain ⟨_,_⟩ := abs_le.mp ht
  rw [← show dist (ray a + ray b) (ray a) = 1 by simp [dist_eq_norm], e]
  constructor
  · rw [dist_center hr ht ha, haeq, abs_lt, interior, Bool.and_eq_true,
        positive_real (by linarith) (by linarith),
        positive_real (by linarith) (by linarith)]
    constructor
    · rintro ⟨_,_⟩; constructor <;> constructor <;> linarith
    · rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; constructor <;> linarith
  · rw [le_antisymm_iff, ← not_lt, dist_center hr ha ht, ← not_lt,
        dist_center hr ht ha, not_lt, not_lt, ← le_antisymm_iff, haeq,
        abs_eq (by linarith), boundary, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
        code_zero (by rw [abs_lt]; constructor <;> linarith),
        code_zero (by rw [abs_lt]; constructor <;> linarith)]
    apply or_congr <;> constructor <;> intro <;> linarith

lemma probe (g : GI) (a b t : Ang) (h : positive (diff g a b)) :
    (dist (dir a + dir b) (dir t) < 1 ↔ interior (diff g a t) (diff g t b)) ∧
    (dist (dir a + dir b) (dir t) = 1 ↔ boundary (diff g a t) (diff g t b)) := by
  obtain ⟨x,y,h₀,h₁,hx,hy⟩ := lifts (g.frame.sgn a) (g.frame.sgn b)
  rw [diff_frame, hx, hy] at h
  obtain ⟨h,h'⟩ := (positive_nonneg h₀ h₁).mp h
  obtain ⟨z, ⟨_,_⟩, e⟩ := exists_ray_eq_Ico ((x+y)/2-3) (norm_dir (g.frame.sgn t))
  rw [diff_frame, diff_frame, ← g.frame.dist_pt, Frame.pt_add,
      Frame.pt_dir, Frame.pt_dir, Frame.pt_dir, hx, hy,
      show g.frame.sgn t = z from dir_injective e.symm]
  exact probe_real h h' (by rw [abs_le]; constructor <;> linarith)

private lemma dir_pair (a : Ang) : dir a + dir (a+2) = dir (a+1) := by
  induction a using QuotientAddGroup.induction_on with | _ x =>
    have h := ray_pair (x+1) 1
    rw [add_sub_cancel_right, add_assoc, show (1:ℝ)+1 = 2 by norm_num,
        show scale 1 = 1 by norm_num [scale], one_smul] at h
    rw [← coe_one, ← show (↑(2:ℝ) : Ang) = 2 by rfl, ← AddCircle.coe_add, ← AddCircle.coe_add]
    exact h

lemma sum_of_four (g : GI) {a b : Ang} (h : diff g a b = 4) :
    dir a + dir b = dir (shift g a 1) := by
  rw [(diff_exact _ _ _ (by rfl : (2 : SlotId).valid)).mp h,
      ← g.frame.pt_inj, Frame.pt_add, Frame.pt_dir, Frame.pt_dir, Frame.pt_dir,
      shift, shift, Frame.sgn_add, Frame.sgn_add, Frame.sgn_sgn, Frame.sgn_sgn]
  rw [show (2:SlotId).toNat = 2 by rfl, show (1:SlotId).toNat = 1 by rfl,
      Nat.cast_ofNat, Nat.cast_one]
  exact dir_pair _

end Wind

end OAI.Geometry.PlaneColoring.Band.Air
