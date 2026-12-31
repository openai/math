module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Support relative to the wedge barriers

A profile that `Fits` has support between lines in `(v,ρ)`
coordinates (relative to 0 in profile space); `FitsLow` uses just
a lower bound. These homogeneous
bounds exclude all positive anisotropic dilates of a point
strictly outside. There the message and cusp vanish, uniformly
for arbitrary coefficients, period and schedule with all profiles
fitting. On the punctured patch (`ρ ≤ 1`) this covers both barrier
graphs — note strict clearance even if `ρ = 0` (else the event
would be on the axis). See `silent_lo` and `silent_hi`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail

set_option autoImplicit false

public section
noncomputable section

open Wedge Cyl Source Filter Topology

variable {D : Drum} {c : Config}

/-- Vanishing for all allowed schedules at this spacetime event. -/
@[expose] def Silent (D : Drum) (P : Profile → Prop) (x : X 4) : Prop :=
  ∀ (c : Config) (φ : Schedule), (∀ n, P (φ n)) →
    ∀ L, (∀ w : Word, message c D.b L φ w (x 0) (X.tail x) = 0) ∧
      ∀ g (s : Slots c), cusp g s D.b L φ (x 0) (X.tail x) = 0

variable (ho : D.o = focus) (hw : ∀ i, αs D.b i ∈ Set.Ioo 0 0.01)
include ho hw

/-- Side of a line `v = a ρ` is preserved in profile coordinates. -/
theorem locate_side (x : X 4) (t a : ℝ) :
    let z := locate D.b t (X.tail x)
    (a * rho D.b (X.tail z) ≤ z 0 ↔ a * D.ρ x ≤ D.v x) ∧
    (z 0 ≤ a * rho D.b (X.tail z) ↔ D.v x ≤ a * D.ρ x) := /-impl-/ by
  have wt : Weights D.b := hw
  have hd : 0 < (Real.exp (D.b.κ * t))⁻¹ := by positivity
  dsimp only [locate]
  rw [← ho, dil_first, tail_dil, wt.rho_adil hd.le, mul_left_comm a,
    mul_le_mul_iff_right₀ hd, mul_le_mul_iff_right₀ hd]
  exact ⟨.rfl, .rfl⟩

-- begin internal

omit ho hw in
private theorem silent_of {P : Profile → Prop} {x : X 4}
    (h : ∀ φ, P φ → ∀ t, locate D.b t (X.tail x) ∉ tsupport φ) :
    Silent D P x := by
  intro c φ hφ L
  have miss (n : ℤ) := h _ (hφ n) (x 0 - n * L)
  exact ⟨fun _ => message_eq_zero miss, fun _ _ => cusp_eq_zero miss⟩

omit ho in
private theorem graph_cts (b : ℝ) : Continuous (fun x => b * D.ρ x) :=
  continuous_const.mul ((Weights.rho_reg hw).continuous.comp D.θ_reg.continuous)

omit ho hw in
private theorem punct_v {x : X 4} (hp : x ∈ D.punct) (h : D.θ x = 0) :
    D.v x ≠ 0 := fun he => hp (sub_eq_zero.mp (X.ext_tail he h))

-- end internal

theorem silent_lt {x : X 4} (hx : D.v x < D.lower * D.ρ x) :
    ∀ᶠ y in 𝓝 x, Silent D (FitsLow D) y := /-impl-/ by
  refine (D.v_reg.continuous.continuousAt.eventually_lt
    (graph_cts hw _).continuousAt hx).mono fun y hy => ?_
  exact silent_of fun _ hp t hz => hy.not_ge ((locate_side ho hw y t _).1.mp (hp _ hz))

theorem silent_gt {x : X 4} (hx : (D.upper - 2) * D.ρ x < D.v x) :
    ∀ᶠ y in 𝓝 x, Silent D (Fits D) y := /-impl-/ by
  refine ((graph_cts hw _).continuousAt.eventually_lt
    D.v_reg.continuous.continuousAt hx).mono fun y hy => ?_
  exact silent_of fun _ hp t hz => hy.not_ge ((locate_side ho hw y t _).2.mp (hp _ hz).2)

omit ho in
theorem abs_gap {a b : ℝ} (hab : a < b) {x : X 4} (hp : x ∈ D.punct)
    (hx : b * D.ρ x ≤ |D.v x|) :
    a * D.ρ x < |D.v x| := /-impl-/ by
  rcases eq_or_ne (D.θ x) 0 with z | z
  · simp only [Drum.ρ, z, rho_zero, mul_zero]
    exact abs_pos.mpr (punct_v hp z)
  exact (mul_lt_mul_of_pos_right hab ((Weights.rho_pos hw).mpr z)).trans_le hx

/-- Vanishing outside an absolute cone, independently of drum barriers. -/
theorem silent_abs {a b : ℝ} (hab : a < b)
    {P : Profile → Prop} (h : ∀ φ, P φ → ∀ z ∈ tsupport φ, |z 0| ≤ a * rho D.b (X.tail z))
    {x : X 4} (hp : x ∈ D.punct) (hx : b * D.ρ x ≤ |D.v x|) :
    ∀ᶠ y in 𝓝 x, Silent D P y := /-impl-/ by
  refine ((graph_cts hw _).continuousAt.eventually_lt
    D.v_reg.continuous.abs.continuousAt (abs_gap hw hab hp hx)).mono fun y hy => ?_
  refine silent_of fun φ hφ t hz => hy.not_ge (abs_le.mpr ?_)
  obtain ⟨lo, hi⟩ := abs_le.mp (h φ hφ _ hz)
  rw [← neg_mul] at lo ⊢
  exact ⟨(locate_side ho hw y t _).1.mp lo, (locate_side ho hw y t _).2.mp hi⟩

omit ho in
theorem lt_lower {x : X 4} (hp : x ∈ D.punct) (hx : D.v x ≤ D.lo (D.θ x)) :
    D.v x < D.lower * D.ρ x := /-impl-/ by
  rcases eq_or_ne (D.θ x) 0 with h | h
  · simp only [Drum.lo, h, barrier_zero, Drum.ρ, rho_zero, mul_zero] at hx ⊢
    exact hx.lt_of_ne (punct_v hp h)
  refine hx.trans_lt ?_
  rw [mul_comm]
  have pos := (Weights.rho_pos hw).mpr h
  exact mul_lt_mul_of_pos_left (sub_lt_self _ (Real.rpow_pos_of_pos pos _)) pos

theorem silent_lo {x : X 4} (hp : x ∈ D.punct) (hx : D.v x ≤ D.lo (D.θ x)) :
    ∀ᶠ y in 𝓝 x, Silent D (FitsLow D) y := /-impl-/
  silent_lt ho hw (lt_lower hw hp hx)

theorem silent_hi {x : X 4} (hp : x ∈ D.punct) (hr : D.ρ x ≤ 1)
    (hx : D.hi (D.θ x) ≤ D.v x) :
    ∀ᶠ y in 𝓝 x, Silent D (Fits D) y := /-impl-/ by
  apply silent_gt ho hw
  rcases eq_or_ne (D.θ x) 0 with h | h
  · simp only [Drum.hi, h, barrier_zero, Drum.ρ, rho_zero, mul_zero] at hx ⊢
    exact hx.lt_of_ne (punct_v hp h).symm
  rw [mul_comm]
  have pos := (Weights.rho_pos hw).mpr h
  have := Real.rpow_le_one pos.le hr (Weights.barrierExp_pos hw).le
  exact (mul_lt_mul_of_pos_left (by linarith only [this]) pos).trans_le hx

variable {p : Aug.Play c}

theorem FitsLow.cusp_lo (h : FitsLow D p.profile) (hb : D.b = p.rates)
    {x : X 4} (hp : x ∈ D.punct) (hx : D.v x ≤ D.lo (D.θ x)) :
    p.cusp =ᶠ[𝓝 x] 0 := /-impl-/ by
  refine (silent_lo ho hw hp hx).mono fun y hy => ?_
  rw [Aug.Play.cusp, ← hb]
  exact (hy c (fun _ => p.profile) (fun _ => h) _).2 _ _

theorem Fits.cusp_hi (h : Fits D p.profile) (hb : D.b = p.rates)
    {x : X 4} (hp : x ∈ D.punct) (hr : D.ρ x ≤ 1) (hx : D.hi (D.θ x) ≤ D.v x) :
    p.cusp =ᶠ[𝓝 x] 0 := /-impl-/ by
  refine (silent_hi ho hw hp hr hx).mono fun y hy => ?_
  rw [Aug.Play.cusp, ← hb]
  exact (hy c (fun _ => p.profile) (fun _ => h) _).2 _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail
