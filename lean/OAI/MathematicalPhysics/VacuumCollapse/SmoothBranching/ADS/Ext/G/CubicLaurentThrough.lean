module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool

/-!
# Division across the wall

For fringed families on a belt including wall points,
divide by omega, at cost f (the radial derivative fee).

* `throughOmega`, `Fringe.omega_smul_through`: the value at
  `atWall x` is automatically subtracted from the dividend.
* `Fringe.throughOmega`, `Fringe.throughOmega_right`: estimates.
* `Belt.omega_abs_lower` on both sides; `Belt.omega_ne`.
* `Belt.hasDifZ_omega_rad` and `Belt.cancel_omega` (injectivity on germs).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FastAdd

open ZoomCalc

variable [Zoom]

open Set AxK
open scoped FastOrder

variable {r f p : ℝ} {S : Set (KV 4)} {x : KV 4}

variable {A : Type} [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
  {g : KV 4 → A}

def zDivBelt (g : KV 4 → A) (x : KV 4) : A :=
  ∫ᶻ t, difZ g (sweep 0 t x) (-dr (sweep 0 t x)) ∂unitZ

/-- Division by omega, after subtracting the wall value. -/
def throughOmega (g : KV 4 → A) (x : KV 4) : A :=
  (zDivBelt omega x)⁻¹ • zDivBelt g x

theorem zDivBelt_wall [IntegrationTheory] (e : z x = 0) :
    zDivBelt g x = difZ g x (-dr x) := by
  have eq (t) : sweep 0 t x = x := by
    simp only [sweep, mixZ, e, sub_self, mul_zero, add_zero, setZ, zero_smul]
  simp only [zDivBelt, eq]
  exact unitZ_const _

theorem Belt.hasDifZ_z_rad [SpoolTheory] (h : Belt r f S) (hx : x ∈ S) :
    HasDifZ z x (-dr x) 1 := by
  refine (HasDifZ.id (x := z x) (v := 1)).congr_line
    (Filter.eventually_of_mem (disc_mem_nhdsZ f) (fun t ht => ?_))
  rw [smul_eq_mul, mul_one, ← setZ_line, h.z_set hx]
  exact h.disc_image hx (mem_disc.mpr (by
    simpa only [add_sub_cancel_left, sub_zero] using mem_disc.mp ht))

theorem Belt.hasDifZ_omega_rad [SpoolTheory] [ElemTheory] (h : Belt r f S) (hx : x ∈ S) :
    HasDifZ omega x (-dr x) (K.cos (z x)) := by
  rw [funext omega_eq]
  simpa only [mul_one] using (h.hasDifZ_z_rad hx).sin

variable [SpoolTheory]

theorem Belt.omega_abs_lower (h : Belt r f S) (hf : 0 < f) (hx : x ∈ S) :
    |z x| / 2 ≤ |omega x| := by
  rcases le_or_gt 0 (z x) with a | a
  · rw [abs_of_nonneg a]
    exact (omega_lower a).trans (le_abs_self _)
  · have b : -z x < K.pi / 2 := by
      refine lt_of_le_of_lt (neg_le.mp (h.lower hx)) (lt_of_lt_of_le ?_ piHalf_mem.1)
      have d : High 0 (10 * mon f) :=
        ((Price.ofNat 10).mul (ExactPrice.mon f).price).high ((zero_add f).symm ▸ hf)
      simpa only [abs_one] using (le_abs_self _).trans_lt (d.abs_lt ExactPrice.one.low)
    have c := z_setZ (h.pos hx) b
    have i := omega_lower (c.symm ▸ (neg_pos.mpr a).le)
    rw [omega_eq, c, K.sin_neg, ← omega_eq] at i
    rw [abs_of_neg a]
    exact i.trans (neg_le_abs _)

theorem Belt.omega_ne (h : Belt r f S) (hf : 0 < f) (hx : x ∈ S) (e : z x ≠ 0) :
    omega x ≠ 0 :=
  abs_pos.mp ((half_pos (abs_pos.mpr e)).trans_le (h.omega_abs_lower hf hx))

open Filter in
theorem Belt.cancel_omega [ArcTheory] [ElemTheory] (h : Belt r f S) (hf : 0 < f) (hx : x ∈ S)
    {g' : KV 4 → A} (hg : HolAt g x) (hg' : HolAt g' x)
    (e : ∀ᶠ y in nhdsZ x, omega y • g y = omega y • g' y) : g x = g' x := by
  by_cases a : z x = 0
  · have d := h.hasDifZ_omega_rad hx
    have j := (((d.smul (hg.hasDifZ _)).congr (g := fun y => omega y • g' y) e).difZ.symm.trans
      (d.smul (hg'.hasDifZ _)).difZ)
    simpa only [omega_eq x, a, K.sin_zero, K.cos_zero, one_smul, zero_smul, add_zero] using j
  · obtain ⟨r, hr⟩ := e
    exact smul_right_injective _ (h.omega_ne hf hx a) (hr (mem_disc_self))

variable [IntegrationTheory]

theorem zDivBelt_omega_wall [ElemTheory] (h : Belt r f S) (hx : x ∈ S) (e : z x = 0) :
    zDivBelt omega x = 1 := by
  rw [zDivBelt_wall e, (h.hasDifZ_omega_rad hx).difZ, e, K.cos_zero]

theorem throughOmega_wall [ElemTheory] (h : Belt r f S) (hx : x ∈ S) (e : z x = 0) :
    throughOmega g x = difZ g x (-dr x) := by
  rw [throughOmega, zDivBelt_omega_wall h hx e, inv_one, one_smul, zDivBelt_wall e]

variable [ArcTheory]
variable {A₀ : Type} [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem Fringe.z_smul_zDivBelt (a : Fringe (Mesh.cord r f S).pad p g) (h : Belt r f S)
    (h0 : 0 ∈ z '' S) (hx : x ∈ S) :
    z x • zDivBelt g x = g x - g (atWall x) := by
  rw [show atWall x = setZ 0 x from rfl, ← a.draw_difZ h h0 hx,
    h.draw_sweep h0 hx (a.diff_var h.cozy h.fringe_dr.neg).lift, sub_zero]
  rfl

section
variable [ElemTheory]

theorem Belt.swing_omega (h : Belt r f S) (h0 : 0 ∈ z '' S) (hx : x ∈ S) :
    z x * zDivBelt omega x = omega x := by
  have eq : omega (atWall x) = 0 := by
    rw [omega_eq, atWall, h.z_set hx h0, K.sin_zero]
  rw [← smul_eq_mul, h.fringe_omega.z_smul_zDivBelt h h0 hx, eq, sub_zero]

theorem Belt.exact_zDivBelt_omega (h : Belt r f S) (hf : 0 < f) (h0 : 0 ∈ z '' S) (hx : x ∈ S) :
    ExactPrice 0 (zDivBelt omega x) := by
  by_cases e : z x = 0
  · rw [zDivBelt_omega_wall h hx e]
    exact .one
  obtain ⟨q,hq⟩ := exists_exact e
  have o : ExactPrice q (omega x) := by
    constructor
    · rw [omega_eq]
      simpa only [K.sin_zero, sub_zero] using (hq.price.sub Price.zero).sin_sub
    · have t : ExactPrice 0 (2 : K) := by
        simpa only [map_ofNat] using (ExactPrice.real (by norm_num : (2 : ℝ) ≠ 0))
      have l := (hq.div t).low
      rw [sub_zero] at l
      refine l.of_abs_le ?_
      rw [abs_div, abs_of_pos (zero_lt_two' K)]
      exact h.omega_abs_lower hf hx
  have d := o.div hq
  rw [← h.swing_omega h0 hx, mul_div_cancel_left₀ _ e, sub_self] at d
  exact d

theorem Fringe.omega_smul_through (a : Fringe (Mesh.cord r f S).pad p g) (h : Belt r f S)
    (hf : 0 < f) (h0 : 0 ∈ z '' S) (hx : x ∈ S) :
    omega x • throughOmega g x = g x - g (atWall x) := by
  rw [throughOmega, smul_smul, ← h.swing_omega h0 hx,
    mul_inv_cancel_right₀ (h.exact_zDivBelt_omega hf h0 hx).low.ne_zero,
    a.z_smul_zDivBelt h h0 hx]

end

variable [GenericTheory]
variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {j : I × KV 4 → A}

theorem Fringe.zDivBelt_right (a : Fringe (P.prod (Mesh.cord r f S).pad) p j)
    (h : Belt r f S) (h0 : 0 ∈ z '' S) :
    Fringe (P.prod (Mesh.cord r f S).pad) (p-f)
      (fun b => zDivBelt (fun x => j (b.1,x)) b.2) := by
  have d := a.diff_right_var h.cozy (h.fringe_dr.neg.comp .right)
  rw [add_zero] at d
  have w := h.map_sweep h0
  rw [← unitZ_set_k] at w
  exact (d.comp (.pair (.fst .left) (w.comp (.pair (.snd .left) .right)))).integral_unit

theorem Fringe.zDivBelt (a : Fringe (Mesh.cord r f S).pad p g)
    (h : Belt r f S) (h0 : 0 ∈ z '' S) :
    Fringe (Mesh.cord r f S).pad (p-f) (zDivBelt g) := by
  have d := a.diff_var h.cozy h.fringe_dr.neg
  rw [add_zero] at d
  have w := h.map_sweep h0
  rw [← unitZ_set_k] at w
  exact (d.comp w).integral_unit

variable [ElemTheory]

theorem Belt.fringe_inverse_ratio (h : Belt r f S) (hf : 0 < f) (h0 : 0 ∈ z '' S) :
    Fringe (Mesh.cord r f S).pad 0 (fun x => (zDivBelt omega x)⁻¹) := by
  have b := (h.fringe_omega.zDivBelt h h0).reprice
    (fun _ hx => (h.exact_zDivBelt_omega hf h0 hx).price)
  exact neg_zero (G := ℝ) ▸ b.inv (fun _ hx => (h.exact_zDivBelt_omega hf h0 hx).low)

theorem Fringe.throughOmega_right (a : Fringe (P.prod (Mesh.cord r f S).pad) p j)
    (h : Belt r f S) (hf : 0 < f) (h0 : 0 ∈ z '' S) :
    Fringe (P.prod (Mesh.cord r f S).pad) (p-f)
      (fun b => throughOmega (fun x => j (b.1,x)) b.2) :=
  (((h.fringe_inverse_ratio hf h0).comp .right).smul (a.zDivBelt_right h h0)).mono
    (zero_add _).ge

theorem Fringe.throughOmega (a : Fringe (Mesh.cord r f S).pad p g)
    (h : Belt r f S) (hf : 0 < f) (h0 : 0 ∈ z '' S) :
    Fringe (Mesh.cord r f S).pad (p-f) (throughOmega g) :=
  ((h.fringe_inverse_ratio hf h0).smul (a.zDivBelt h h0)).mono (zero_add _).ge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
