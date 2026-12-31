module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Short.Frames
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Higher moments on a short segment

For an even degree, use the query on the average tensor power of the
frozen row. Dispersion saves a power in its cost, so the average Wick
polynomial has negligible value. When variance is bounded this controls
the actual moment of the measured quantity: although readings and
variance in this computation can be complex, the measured quantity
itself is real, so its even power is nonnegative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Short

set_option autoImplicit false

noncomputable section

open scoped FilterAll Ultra.Grow

open Micro Ultra Set MeasureTheory

section

variable {x v : Hy ℂ} {y : Hy ℝ}
  (hx : ‖(y : ℂ) - x‖ ≲ 1) (hv : ‖v‖ ≲ 1)

include hx hv

lemma hermite_small (hy : y ≲ 1) (d : ℕ) : ‖hermite d x v‖ ≲ 1 := by
  have h : ‖x‖ ≲ 1 := by vgrow! [hy,hx]
  induction d using Nat.twoStepInduction with
  | zero => simp only [hermite, norm_one]; exact .rfl
  | one => simp only [hermite]; exact h
  | more d ih0 ih1 => simp only [hermite]; vgrow [ih0,ih1,h,hv]

lemma hermite_big (hy : 1 ≺ y) (d : ℕ) :
    ‖hermite d x v‖ ≲ y^d ∧ ‖Complex.ofReal (y^d) - hermite d x v‖ ≺ y^d := by
  have h : ‖x‖ ≲ y := by vgrow! [hy,hx]
  have u (d : ℕ) : 1 ≲ y^d := by
    induction d with
    | zero => simp only [pow_zero]; exact .rfl
    | succ d ih => simp only [pow_succ _ d]; vgrow [ih,hy]
  induction d using Nat.twoStepInduction with
  | zero => simp only [hermite,pow_zero,Complex.ofReal_one,sub_self]; constructor <;> vgrow []
  | one => simp only [hermite,pow_one]; exact ⟨h, by vgrow [hy,hx]⟩
  | more d ih0 ih1 =>
    have e : Ev (y^(d+1) = y*y^d) := .of_forall (pow_succ' _ _)
    have e' : Ev (y^(d+2) = y*y^(d+1)) := .of_forall (pow_succ' _ _)
    constructor
    · simp only [hermite]
      vgrow [ih0.1,ih1.1,h,hv,hy,e,e']
    · have s : Ev (Complex.ofReal (y^(d+2)) - hermite (d+2) x v =
          y * (Complex.ofReal (y^(d+1)) - hermite (d+1) x v)
          + (y - x) * hermite (d+1) x v + (d+1 : ℕ) * v * hermite d x v) :=
        e'.mono fun e => by rw [hermite,e,Complex.ofReal_mul]; ring
      vgrow [s,hx,hv,ih0.1,ih1,hy,e,e',u d]

lemma coercive {z : Hy ℂ} {d : ℕ} (hd : Even d)
    (hz : Ev (z = hermite d x v)) :
    y^d - 2*z.re ≲ 1 ∨ Ev (y^d - 2*z.re ≤ 0) := by
  by_cases hy : y ≲ 1
  · have p : y^d ≲ 1 := by simpa using hy.pow d
    left; vgrow [p,hz,hermite_small hx hv hy d]
  · have b := (hermite_big hx hv hy d).2
    have e : Ev (y^d - 2*z.re = 2*(Complex.ofReal (y^d) - hermite d x v).re - y^d) :=
      hz.mono fun h => by rw [h,Complex.sub_re,Complex.ofReal_re]; ring
    have u : Ev (2*(Complex.ofReal (y^d) - hermite d x v).re ≤ y^d) := by
      vgrow [b,Ev.of_forall (hd.pow_nonneg y)]
    right; exact filter_all _i => (¡e).le.trans (sub_nonpos.mpr ¡u)

end

local notation "J" => Icc (0 : ℝ) 1

lemma segment_max {f : ℝ → ℝ} {z : ℝ → ℂ}
    (hf : ContinuousOn f J) (hz : Continuous z) :
    ∃ t ∈ J, listen f ≤ (f t - 2*(z t).re) + 2*(∫ t in (0:ℝ)..1, z t).re := by
  have h : Continuous (fun t => 2*(z t).re) :=
    continuous_const.mul (Complex.continuous_re.comp hz)
  obtain ⟨t, ht, m⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) (hf.sub h.continuousOn)
  have i := hf.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have u := intervalIntegral.integral_mono_on zero_le_one
    (i.sub (h.intervalIntegrable ..))
    (g := fun _ => f t - 2*(z t).re) intervalIntegrable_const (fun _ hs => m hs)
  rw [intervalIntegral.integral_sub i (h.intervalIntegrable ..),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    sub_zero, one_smul] at u
  have e : (∫ t in (0:ℝ)..1, (z t).re) = _ :=
    Complex.reCLM.intervalIntegral_comp_comm (hz.intervalIntegrable ..)
  rw [e] at u
  exact ⟨t, ht, sub_le_iff_le_add.mp u⟩

local notation "N" => Freq.N

/-- Boundedness of the moment of order `d+1`, for even `d+1`. -/
public theorem Take.more [Freq] {I : Type} [Fintype I]
    {Q : Hy (Query I)} {A : Hy (FSeq 3 I)} {C : Hy (FPair I I)}
    {g : Hy (ℝ → ℝ)} {x : Hy (ℝ → FSeq 3 I)}
    (h : Take g x A) (hs : Sample Q A C) (d : ℕ) (hd : Even (d+1))
    (hm : Ev (mean (fun t => outerPow d (x t)) ∈ Q.rows d))
    (hc : ∀ t : Hy ℝ, Ev (t ∈ J) →
      ‖pair (outer (x t) (x t)) ((N^3)⁻¹ • C)‖ ≲ 1) :
    listen (fun t => g t ^ (d+1)) ≲ 1 := by
  obtain ⟨r, hr, cost⟩ := hs
  let f : Hy (ℝ → ℝ) := fun t => g t ^ (d+1)
  let z : Hy (ℝ → ℂ) := fun t => pair (outerPow d (x t)) (r d)
  have b : ‖∫ t in (0:ℝ)..1, z t‖ ≺ₛ 1 := by
    have npos : Ev (0 < bern N ^ (d+1)) :=
      Freq.huge.pos.mono fun h => pow_pos (Real.rpow_pos_of_pos h _) _
    have e : Ev (pair (mean (fun t => outerPow d (x t))) (r d) =
        ∫ t in (0:ℝ)..1, z t) :=
      h.clip.mono fun c => (c.outerPow d).pair_mean _
    have a := cost d _ hm
    simp only [inv_pow] at a
    vgrow [a,npos,e,(RBall.iff.mp (h.melody.more d)).2]
  obtain ⟨t, ht⟩ : ∃ t : Hy ℝ, Ev (t ∈ J ∧
      listen f ≤ (f t - 2*(z t).re) + 2*(∫ s in (0:ℝ)..1, z s).re) :=
    ev_exists.mp (filter_all _i => segment_max ((¡h.cont).pow _)
      (((¡h.clip).outerPow d).cont_pair _))
  obtain ⟨ht,m⟩ := ev_and.mp ht
  have close : ‖Complex.ofReal (g t) - pair (x t) A‖ ≲ 1 := by
    have p := h.close t ht
    unfold Close at p
    vgrow [p]
  have nn : Ev (0 ≤ listen f) :=
    .of_forall (intervalIntegral.integral_nonneg zero_le_one fun t _ => hd.pow_nonneg (g t))
  change listen f ≲ 1
  rcases coercive close (hc t ht) (z := z t) hd
      (filter_all _i => (¡hr).pure d _ ((¡h.clip).fin t)) with p | p
  · change f t - _ ≲ _ at p
    vgrow [p,m,nn,b]
  · have s : Ev (listen f ≤ 2*(∫ s in (0:ℝ)..1, z s).re) :=
      filter_all _i => (¡m).trans (add_le_of_nonpos_left ¡p)
    vgrow [s,nn,b]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Short
