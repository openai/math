module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Parcel
import OAI.NumberTheory.Langlands.MassBasic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Uniform drift from spires

Specifying any infinite set of apertures with per-aperture bounds.
Gives aperture control in terms of only this information; fitting
operations may be varied.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open Filter Topology LatticeModifications.Sweep

/-- Control at apertures in a fixed set. -/
@[expose] def Cups (U : Set ℚ) (C : ℚ → ℝ) (m : ℝ) (g : ℚ → ℝ → Prop) : Prop :=
  ∀ q ∈ U, ∃ z, g q z ∧ |z| ≤ C q * m

/-- At aperture a readings satisfying spire and cups
have deviation from the constant term controlled. -/
@[expose] def Quench (d : ℕ) (U : Set ℚ) (cap : ℚ → ℝ) (ε : ℝ) (a : ℚ) : Prop :=
  ∀ (m : ℝ), 0 ≤ m →
    ∀ (l : ℝ) (g : ℚ → ℝ → Prop), Spire d l g →
    Cups U cap m g → ∀ y, g a y → |y-l| ≤ ε * m

open Polynomial in
theorem illation (d : ℕ) {U : Set ℚ} (inf : U.Infinite)
    (cap : ℚ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (0:ℚ), Quench d U cap ε a := by
  obtain ⟨s, sub, card⟩ := inf.exists_subset_card_eq (d+1)
  let b := Lagrange.basis s (Rat.cast : ℚ → ℝ)
  let f (a : ℚ) := ∑ q ∈ s, cap q * |(b q).eval (a:ℝ) - (b q).eval 0|
  have cf : Continuous f :=
    continuous_finsetSum _ fun q _ =>
      continuous_const.mul ((((b q).continuous.comp Rat.continuous_coe_real).sub continuous_const).abs)
  have : f 0 < ε := by simpa [f]
  filter_upwards [(cf.continuousAt (x := 0)).eventually (gt_mem_nhds this)] with a small
  rintro m hm l g ⟨p,dP,head,value⟩ cup y assay
  apply le_trans _ (mul_le_mul_of_nonneg_right (show f a < ε from small).le hm)
  rw [← value assay, ← head]
  have dlt : p.degree < s.card := (degree_le_natDegree).trans_lt (by
    exact_mod_cast show p.natDegree < s.card from card ▸ Nat.lt_succ_of_le dP)
  rw [Lagrange.eq_interpolate Rat.cast_injective.injOn dlt, Lagrange.interpolate_apply,
    eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib]
  dsimp only [f]
  rw [Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs ..) (Finset.sum_le_sum fun q hq => ?_)
  obtain ⟨z, obs, bound⟩ := cup q (sub hq)
  rw [eval_mul, eval_mul, eval_C, eval_C, value obs, ←mul_sub, abs_mul,
    mul_right_comm (cap q)]
  exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)

open DG CategoryTheory LatticeModifications Cache UpperHalfPlane

namespace Parcel

variable {M : Type} {X Y : Dial}

/-- Samples available on the line to witness calibration with rough mass
control. -/
@[expose] def Drops (X Y : Dial) (U : Set ℚ) (D : Set (Task M))
    (rate : Task M → ℝ) (active : Task M → Set (Nick M X.C Y.C)) : Prop :=
  ∀ q ∈ U, ∃ τ ∈ D, τ.a = q ∧ 0 < rate τ ∧ ∃ b ∈ active τ, ∀ v,
    rate τ * (Y.price I).mass (b.tgt.ob v) ≤ 2 * (X.price I).mass v

@[expose] def XDrops (u : Parcel M X Y) (U : Set ℚ) (D : Set (Task M)) (s : ℚ) : Prop :=
  Drops X X U D (fun τ => (u τ).rate) (fun τ => (u τ).T (τ.label + s*τ.a))

@[expose] def YDrops (u : Parcel M X Y) (U : Set ℚ) (D : Set (Task M)) (s : ℚ) : Prop :=
  Drops X Y U D (fun τ => (u τ).rate) (fun τ => (u τ).S (τ.label + s*τ.a))

variable {U : Set ℚ} {D : Set (Task M)}
  {rate : Task M → ℝ} {active : Task M → Set (Nick M X.C Y.C)}
  {y : Y.C.Obj → ℝ} {k : ℝ}

lemma Drops.cups (h : Drops X Y U D rate active) (hk : 0 ≤ k)
    (bound : ∀ w, |y w| ≤ k * (Y.price I).mass w) (v : X.C.Obj) :
    Cups U (fun _ => k*2) ((X.price I).mass v) (plot D rate active y v) := by
  intro q hq
  obtain ⟨τ, mem, rfl, pos, b, act, mass⟩ := h q hq
  refine ⟨_, ⟨τ, mem, rfl, b, act, rfl⟩, ?_⟩
  rw [abs_mul, abs_of_pos pos]
  apply (mul_le_mul_of_nonneg_left (bound _) pos.le).trans
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mass v) hk

variable {u : Parcel M X Y} {d : ℕ} {s : ℚ}
  {τ : Task M} {x : X.C.Obj → ℝ} {ε : ℝ}

lemma XSpire.drift (h : u.XSpire D d s x)
    (drops : u.XDrops U D s) (hk : 0 ≤ k) (bound : ∀ v, |x v| ≤ k * (X.price I).mass v)
    (mem : τ ∈ D) (q : Quench d U (fun _ => k*2) ε τ.a)
    {b} (act : b ∈ (u τ).T (τ.label + s*τ.a)) (v) :
    |(u τ).rate * x (b.tgt.ob v) - x v| ≤ ε * (X.price I).mass v :=
  q _ (Price.mass_nonneg ..) _ _ (h v) (Drops.cups drops hk bound v)
    _ ⟨τ, mem, rfl, b, act, rfl⟩

lemma YSpire.drift (h : u.YSpire D d s y x)
    (drops : u.YDrops U D s) (hk : 0 ≤ k) (bound : ∀ v, |y v| ≤ k * (Y.price I).mass v)
    (mem : τ ∈ D) (q : Quench d U (fun _ => k*2) ε τ.a)
    {b} (act : b ∈ (u τ).S (τ.label + s*τ.a)) (v) :
    |(u τ).rate * y (b.tgt.ob v) - x v| ≤ ε * (X.price I).mass v :=
  q _ (Price.mass_nonneg ..) _ _ (h v) (Drops.cups drops hk bound v)
    _ ⟨τ, mem, rfl, b, act, rfl⟩

end Parcel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
