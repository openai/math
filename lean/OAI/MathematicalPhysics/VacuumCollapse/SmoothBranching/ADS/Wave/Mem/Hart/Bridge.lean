module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Preset

/-!
# Transverse solutions for primary poses

Reflecting proof. Call the uniform transverse solvers of `Hart.Theory`
for the primary widths; identify the normalized states with those
used for the posed problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc WGeo

variable [Request] [Design] [Book] [Block]

def posePairing (i : Chamber) : Pairing :=
  Pairing.doublet (Pose.R i) (Pose.f (Pose.major i)) (Pose.f (Pose.minor i))

theorem pose_f_err (e : Side) : Price (2 * (1-a₀)) (Pose.f e - Pose.aim e) := by
  have hb : ExactPrice 0 (Pose.beta e) := by
    have hr : ExactPrice 0 (Pose.R e.1) := .real (book_good.R_pos _).ne'
    unfold Pose.beta
    split
    · exact hr.neg
    · exact hr
  let x := Pose.beta e * Pose.aim e / (2 * plume ^ 2)
  have h : Price 0 (x.floor - x) := (Price.one).of_abs_le (by
    rw [abs_one, abs_le]
    constructor <;> linarith only [K.lt_floor_add_one x, K.floor_le x])
  have eq : Pose.f e - Pose.aim e = 2 * (x.floor - x) * plume ^ 2 / Pose.beta e := by
    change 2 * x.floor * _ / _ - _ = _
    have ex := div_mul_cancel₀ (Pose.beta e * Pose.aim e)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 plume_pos.ne'))
    rw [sub_eq_iff_eq_add, div_eq_iff hb.ne_zero, add_mul, div_mul_cancel₀ _ hb.ne_zero]
    linear_combination ex
  rw [eq]
  have two : Price 0 (2:K) := by simpa only [map_ofNat] using Price.real 2
  simpa using (((two.mul h).mul (plume_price.pow 2).price).div hb.low)

theorem pose_initial (i : Chamber) :
    Initial (Pose.R i) (Pose.f (Pose.major i)) (Pose.f (Pose.minor i)) := by
  have err (e : Side) : High 0 (Pose.f e - Pose.aim e) := by
    have h : (1:ℝ) < c 20 := Nat.one_lt_cast.mpr <| lt_of_le_of_lt (Nat.succ_le_of_lt Request.pos)
      ((Slot.lt_step _).trans_le (c_start (by decide)))
    exact (pose_f_err e).high (mul_pos (by norm_num)
      (sub_pos.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)))
  have range {x : K} {r : ℝ} (hr : 0 < r) (h : High 0 (x - K.real r)) :
      x ∈ Set.Icc slipRoot slipRoot⁻¹ := by
    have h₂ := half_pos hr
    have hp : 0 < K.real (r / 2) := by simpa using K.real_strictMono h₂
    have hh := h.abs_lt (ExactPrice.real h₂.ne').low
    rw [abs_of_pos hp] at hh
    constructor
    · have hlow := slipRoot_large (r / 2)⁻¹
      rw [map_inv₀, inv_lt_inv₀ hp slipRoot_pos] at hlow
      rw [map_div₀, map_ofNat] at hlow hh
      linarith only [hlow, (abs_lt.mp hh).1]
    · have hupp := slipRoot_large (r + r / 2)
      rw [map_add] at hupp
      linarith only [hupp, (abs_lt.mp hh).2]
  refine ⟨range (book_good.R_pos i) ?_, ?_, ?_⟩
  · rw [Pose.R, sub_self]
    exact .zero
  · exact range (div_pos (pow_pos (book_good.ip_pos i) 2) (book_good.R_pos i)) (err _)
  · have hs := pow_pos slip_pos 2
    rw [Set.mem_Icc, ← le_div_iff₀ hs, ← div_le_iff₀ hs]
    apply range (book_good.fm_pos i)
    have he : High 0 (Pose.f (Pose.minor i) - slip^2 * K.real (book.fm i)) := err _
    simpa only [sub_div, mul_div_cancel_left₀ _ hs.ne', mul_zero, sub_zero] using
      he.div (slip_price.pow 2).low

theorem allowed_pose (c : Parameters) (i : Chamber) : Allowed c true (posePairing i) := by
  rw [Allowed, ite_eq_left rfl]
  exact ⟨_, _, _, rfl, pose_initial i⟩

variable [Selection] [Limit] [Theory]

class Glue [UniformPair] : Prop where
  major (i) : UniformPair.u (Pose.major i) = Theory.branch true (posePairing i) .narrow 0
  minor (i) : UniformPair.u (Pose.minor i) = Theory.branch true (posePairing i) .broad 0

@[instance_reducible]
def uniformPair : UniformPair where
  u e := Theory.branch true (posePairing e.1) (.main e.2) 0
  linked i := (Theory.laws.doublet (pose_initial i)).linked

theorem glue : @Glue _ _ _ _ _ _ _ uniformPair :=
  letI := uniformPair
  ⟨fun _ => rfl, fun _ => rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.uniformPair
  SmoothBranching.ADS.Wave.Mem.Hart.glue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart
