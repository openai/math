module
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.RankCircuits.Flags.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Flag
variable (X Y Z : V.Flag)

theorem norm_nonneg : 0 ≤ X.norm := X.finePt.norm_nonneg

theorem norm_triangle : X.norm ≤ X.d Y + Y.norm := by simpa only [d_zero] using X.d_triangle Y 0

theorem d_plus : (X+Z).d (Y+Z) ≤ X.d Y := by simpa using X.d_add Y Z Z

theorem absorb_norm : (X+Y).norm ^ 2 = X.norm ^ 2 + Y.norm ^ 2 + 2*X.pair Y := by
  unfold Flag.norm; rw [finePt_add,Arena.Pt.norm_add_sq,pair_finePt]

theorem peak : X.pair X = X.norm ^ 2 := by rw [←pair_finePt,Arena.Pt.pair_self]

theorem metric_cos : X.d Y ^ 2 = X.norm ^ 2 + Y.norm ^ 2 - 2*X.pair Y := by
  rw [d_sq_pair,peak,peak]

theorem pair_lip : |X.pair Z - Y.pair Z| ≤ X.d Y * Z.norm := by
  rw [←pair_finePt,←pair_finePt]
  exact X.finePt.abs_pair_sub Y.finePt Z.finePt

theorem pair_CS : |X.pair Y| ≤ X.norm * Y.norm := by
  rw [←pair_finePt]
  exact X.finePt.abs_pair Y.finePt

theorem pair_add : X.pair Y + X.pair Z ≤ X.pair (Y+Z) := by
  simpa only [pair_comm _ X] using Y.pair_superadd Z X

theorem norm_box {X : V.Flag} {b} (h : X.box b) (m : G.Mod b := by score_mod) :
    X.norm ^ 2 ≤ (G.res b)^2 * V.dim :=
  by simpa using (h.finePt m).norm_sq

theorem norm_unit {X : V.Flag} (h : X.Within 0 1) : X.norm ^ 2 ≤ V.dim := by
  have b : X.box 1 := h.mono (by norm_num) le_rfl
  simpa using norm_box b

variable {X}
/-- Return map, for an axis (p,m). -/
def ringBack (p m X : V.Flag) : V.Flag := X + p + m
def energy (p m X : V.Flag) : G.R := X.d (ringBack p m X)^2
/-- Nonnegative cost (on axes) related in both directions to energy;
see `Axis.energy_le` and `Axis.width_le`. -/
def width (p m X : V.Flag) : G.R := - X.pair p - X.pair m

@[legal] theorem legal_ringBack : Legal (@ringBack G kx C) := by unfold ringBack; legal
@[legal] theorem legal_energy : Legal (@energy G kx C) := by unfold energy; legal
@[legal] theorem legal_width : Legal (@width G kx C) := by unfold width; legal

def Axis (p m : V.Flag) : Prop := p + m = 0

namespace Axis
variable {p m : V.Flag} (h : Axis p m)
include h

theorem add : p + m = 0 := h

theorem symm : Axis m p := (m.plus_comm p).trans h

theorem return_zero : ringBack p m 0 = 0 := by rw [ringBack,zero_plus,h.add]

theorem return_const (a ma) : ringBack p m (V.const a ma) = V.const a ma := by
  rw [ringBack,plus_comm _ p,plus_const,shift_add,h.add,zero_shift]

theorem within (w : X.Within 0 1) : (ringBack p m X).Within 0 1 := by
  rw [within_iff (V:=V) _ 0 1] at w ⊢
  constructor
  · rw [←h.return_const]; exact add_mono (add_mono w.1 le_rfl) le_rfl
  · rw [←h.return_const]; exact add_mono (add_mono w.2 le_rfl) le_rfl

variable (X)

theorem tr : (ringBack p m X).tr = X.tr := by
  rw [ringBack,tr_add,tr_add,add_assoc,←tr_add,h.add,tr_zero,add_zero]

omit h in
theorem contraction : (ringBack p m X).d (ringBack p m Y) ≤ X.d Y :=
  (d_plus ..).trans (d_plus ..)

theorem norm : (ringBack p m X).norm ≤ X.norm := by
  simpa only [h.return_zero,d_zero] using contraction (p:=p) (m:=m) X 0

private theorem norm_le : p.norm ≤ m.norm := by
  have z := d_plus (0 : V.Flag) m p
  rwa [zero_plus,h.symm.add,d_zero,d_comm,d_zero] at z

theorem norm_eq : p.norm = m.norm := le_antisymm h.norm_le h.symm.norm_le

theorem rebate :
    - X.pair p - (X.norm^2 - (ringBack p m X).norm^2)/2 ≤
      (ringBack p m X).pair m := by
  have t := pair_superadd (X+p) m m
  rw [peak] at t
  rw [ringBack,absorb_norm,absorb_norm,h.norm_eq]
  linarith only [t]

theorem energy_le : energy p m X ≤ 2 * width p m X := by
  rw [energy,metric_cos,width]
  have t := pair_add X (X+p) m
  have s := pair_add X X p
  rw [peak] at s
  have b := pow_le_pow_left₀ (norm_nonneg _) (h.norm X) 2
  unfold ringBack at *
  linarith only [t,s,b]

theorem width_nonneg : 0 ≤ width p m X := by
  have t := h.energy_le X
  rw [energy] at t
  linarith only [t,sq_nonneg (X.d (ringBack p m X))]

theorem width_le :
    width p m X ≤ X.d (ringBack p m X) * (p.norm + X.norm) := by
  let B := ringBack p m X
  have k := (abs_le.mp (pair_lip X B m)).1
  rw [width,h.norm_eq]
  linarith only [h.rebate X,k, mul_le_mul_of_nonneg_right
    (norm_triangle X B) (norm_nonneg X),sq_nonneg (X.norm - B.norm)]

/-- Any co-split reading can only improve. -/
theorem improves (flat : Y + m + p = Y) :
    X.pair Y ≤ (ringBack p m X).pair Y := by
  have l := d_plus (Y+m) (0 : V.Flag) p
  rw [flat,zero_plus,d_zero] at l
  have z := pow_le_pow_left₀ (Y.d_nonneg p) l 2
  rw [metric_cos,absorb_norm,h.norm_eq,Y.pair_comm,pair_comm Y] at z
  rw [ringBack]
  linarith only [z,pair_superadd X p Y,pair_superadd (X+p) m Y]

theorem weak :
    energy p m X ≤ 8 * X.d Y ^ 2 + 8 * width p m Y := by
  let B := ringBack p m
  have d : X.d (B X) ≤ 2 * X.d Y + Y.d (B Y) := by
    linarith only [X.d_triangle Y (B X),Y.d_triangle (B Y) (B X),
      show (B Y).d (B X) ≤ Y.d X from contraction ..,Y.d_comm X]
  apply (pow_le_pow_left₀ (X.d_nonneg _) d 2).trans
  have l : Y.d (B Y)^2 ≤ 2 * width p m Y := h.energy_le Y
  linarith only [sq_nonneg (2 * X.d Y - Y.d (B Y)),l,h.width_nonneg Y]

end Axis
end OAI.NumberTheory.EllipticRank.SAM
