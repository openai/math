module

public import OAI.NumberTheory.EllipticRank.Geo.Rise

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open Housing
namespace Stage
variable (p : Stage)

/-- z-axis tile count. -/
def K := p.A^500
/-- Number of test designs. -/
def tests := p.A^400

/-- Number of possible translations in one axis. -/
def samples := p.A^1000
/-- Trim loss per axis. -/
def cut := 1 / (p.A : ℝ)^200
/-- Trimmed width factor. -/
def band := 1 - p.cut
/-- Width of design shift interval. -/
def swing := p.cut / 5
/-- Z cube retained volume fraction. -/
def retained := p.band ^ p.e.d

@[scoped lcash_rule lhs] theorem cast_K : (p.K : ℝ) = (p.A : ℝ)^500 := Nat.cast_pow _ _
@[scoped lcash_rule lhs] theorem cast_tests : (p.tests : ℝ) = (p.A : ℝ)^400 := Nat.cast_pow _ _
@[scoped lcash_rule lhs] theorem cast_samples : (p.samples : ℝ) = (p.A : ℝ)^1000 := Nat.cast_pow _ _
@[scoped lcash_rule lhs] theorem cut_eq : p.cut = 1 / (p.A : ℝ)^200 := rfl
@[scoped lcash_rule lhs] theorem swing_eq : p.swing = p.cut / 5 := rfl

instance : NeZero p.K := ⟨by grows⟩
instance : NeZero p.tests := ⟨by grows⟩
instance : NeZero p.samples := ⟨by grows⟩

theorem cut_pos : 0 < p.cut := by grows

@[scoped lcash_rule] theorem band_rule : 1/2 ≤ p.band ∧ p.band ≤ 1 := by
  have : p.cut ≤ 1/2 := by grows
  constructor <;> cash only [this,p.cut_pos] unfold [band]

theorem band_close : Close (2*p.cut) p.band 1 :=
  Close.of_unit (by grows) (by cash only [p.cut_pos] unfold [band])

theorem retained_close : Close (1/(p.A : ℝ)^195) p.retained 1 := by
  simpa only [retained,one_pow] using
    (p.band_close.pow p.e.d).widen (b := 1/(p.A : ℝ)^195) (by grows)

theorem retained_ge : 1 - 1/(p.A : ℝ)^195 ≤ p.retained := by
  simpa using p.retained_close.down.lower

@[scoped lcash_rule] theorem retained_rule : 1/2 ≤ p.retained ∧ p.retained ≤ 1 := by
  constructor
  · have : 1/(p.A : ℝ)^195 ≤ 1/2 := by grows
    cash only [this,p.retained_ge]
  · exact pow_le_one₀ (by grows) p.band_rule.2

end Stage

namespace Rise

variable {p : Stage} (r : Rise p)
open scoped Stage Shape

/-- Number of bypasses (lanes with the active palette digit wiped). -/
def bypass := r.src.lanes / r.I

/-- z cube width after trimming. -/
def zone := p.band * r.h

/-- z tile side length. -/
def row := r.zone / p.K

/-- x tile side length. -/
def side := r.row / (1+r.t)

/-- y tile side length. -/
def span := r.t * r.side
def target := p.band * r.u / r.span

/-- Number of y intervals per axis. -/
def T := ⌊r.target⌋₊
def field := r.T * r.span

/-- z intervals per y interval as a ratio of counts (not necessarily integral). -/
def rate := p.K / (r.T : ℝ)

@[scoped lcash_rule lhs] theorem zone_eq : r.zone = p.band * r.h := rfl
@[scoped lcash_rule lhs] theorem row_eq : r.row = r.zone / p.K := rfl
@[scoped lcash_rule lhs] theorem side_eq : r.side = r.row / (1+r.t) := rfl
@[scoped lcash_rule lhs] theorem span_eq : r.span = r.t*r.side := rfl
@[scoped lcash_rule lhs] theorem target_eq : r.target = p.band*r.u/r.span := rfl
@[scoped lcash_rule lhs] theorem field_eq : r.field = r.T*r.span := rfl

theorem row_split : r.row = r.side + r.span := by
  unfold span side
  cash only [r.t_pos]

theorem side_K : r.side * p.K = p.band * (r.h / (1+r.t)) := by
  unfold side row zone
  field_simp [show (p.K : ℝ) ≠ 0 by grows]

theorem side_volume : (r.side * p.K)^p.e.d = p.retained * r.alpha := by
  rw [r.side_K,mul_pow]; rfl

theorem T_le : (r.T : ℝ) ≤ r.target := Nat.floor_le (by grows)

theorem T_gt : r.target < (r.T : ℝ) + 1 := Nat.lt_floor_add_one _

@[scoped lcash_rule] theorem T_rule : r.target/2 ≤ (r.T : ℝ) ∧ (r.T : ℝ) ≤ r.target := by
  have : 2 ≤ r.target := by grows
  exact ⟨by cash only [this,r.T_gt],r.T_le⟩

instance : NeZero r.T := ⟨by grows⟩

theorem field_div : r.field / r.T = r.span := by
  rw [field,mul_div_cancel_left₀ _ (by grows)]

theorem field_width : |p.band*r.u-r.field| ≤ r.span ∧ r.field ≤ p.band*r.u := by
  have sp : 0 < r.span := by grows
  have a := (le_div_iff₀ sp).mp r.T_le
  have b := (div_lt_iff₀ sp).mp r.T_gt
  constructor <;> cash only [a,b,sp] unfold [field]

theorem joint_width : r.zone + r.field ≤ p.band := by
  cash only [r.field_width.2] unfold [zone,h]

theorem nominal_rate : p.K / r.target = (r.t/r.u) * (r.h / (1+r.t)) := by
  unfold target span
  have b : p.band ≠ 0 := by grows
  calc
    _ = (r.t/r.u) * ((r.side*p.K)/p.band) := by rw [div_div_eq_mul_div]; ring
    _ = _ := by rw [r.side_K,mul_div_cancel_left₀ _ b]

/-- Slack beats register rounding. -/
theorem rate_le : r.rate + 3/p.A ≤ r.t/r.u := by
  have diff : r.rate - p.K/r.target ≤ p.K / (r.T : ℝ) / r.target := by
    have t : 0 < r.target := by grows
    have a : (0:ℝ) < r.T := by grows
    have k : (0:ℝ) < p.K := by grows
    unfold rate
    field_simp
    cash only [r.T_gt]
  have gap : r.t/r.u - p.K/r.target =
      (r.t/r.u)*((r.t+r.u)/(1+r.t)) := by
    rw [r.nominal_rate, ← mul_one_sub, one_sub_div (by grows)]
    unfold h
    ring
  have slack : p.K / (r.T : ℝ) / r.target + 3/p.A ≤ r.t/r.u - p.K/r.target := by
    rw [gap]
    grows
  cash only [diff,slack]

@[scoped lcash_rule] theorem rate_rule : 11/20 ≤ r.rate ∧ r.rate ≤ 11/10 := by
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_left (by grows : (0:ℝ) ≤ p.K) (by grows) r.T_le)
    rw [r.nominal_rate]
    have : r.t + r.u ≤ 1/100 := by grows
    have a : 11/12 ≤ r.h/(1+r.t) := by
      rw [le_div_iff₀ (by grows)]
      cash only [this,r.t_pos] unfold [h]
    exact le_trans (by norm_num) (mul_le_mul r.aspect_lo a (by norm_num) (by grows))
  · cash only [r.rate_le,r.aspect_hi]

theorem bypass_rule' : (r.bypass : ℝ) ≤ r.src.lanes/(r.I : ℝ) :=
  (le_div_iff₀ (by grows)).mpr (by exact_mod_cast Nat.div_mul_le_self ..)

@[scoped lcash_rule lhs] theorem bypass_rule : (r.bypass : ℝ) ≤ r.src.lanes :=
  by exact_mod_cast Nat.div_le_self _ _

end Rise

end OAI.NumberTheory.EllipticRank.Geo
