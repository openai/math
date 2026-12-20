module

public import OAI.NumberTheory.HeckeWeil.EN.System
import OAI.NumberTheory.HeckeWeil.EN.Tensor
import OAI.NumberTheory.HeckeWeil.AR.Height

/-!
# Recovering emissions at finite-height rays

First, in a good height system, finite-height points are determined by
all-positive-scale specialization at even a *single* positive-weight
place. Here is a quick proof by HN decoding. Apply this to the shear
equation in an entropy system.
-/

public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.AR

theorem GoodHeight.ext_of_dil {ι : Type*} {ν : ι → ℝ}
    {X : Type*} [AxialCone X] {Y : ι → Type*} [∀ i, Axial (Y i)]
    {R : ∀ i, X → Y i} {h : X → WithTop ℝ} (H : GoodHeight ν R h)
    {x y : X} (hx : h x ≠ ⊤) (hy : h y ≠ ⊤) {i : ι} (hi : 0 < ν i)
    (e : ∀ t : ℝ, 0 < t → R i (dil t x) = R i (dil t y)) :
    x = y := by
  lift h x to ℝ using hx with a ha
  lift h y to ℝ using hy with b hb
  by_contra hne
  have hd := dist_pos.mpr hne
  obtain ⟨t,ht⟩ := exists_gt (max 0 (4 * (a + b) / (ν i * dist x y ^ 2)))
  obtain ⟨ht,hgt⟩ := max_lt_iff.mp ht
  have recov (z : X) (c : ℝ) (hc : ↑c = h z) :=
    H.hn_recover {i} (dil t z) (a := t * c) (by rw [H.homog ht.le, WithTop.coe_mul, hc])
  simp only [Finset.sum_singleton] at recov
  have hx := recov x a ha
  have hy := recov y b hb
  have eq : aug ν R h {i} (fun j ↦ R j (dil t x)) 0 =
      aug ν R h {i} (fun j ↦ R j (dil t y)) 0 := by
    funext z
    simp only [aug, reward, Finset.sum_singleton, e t ht]
  rw [eq, dist_comm] at hx
  have d := dist_triangle (dil (ν i) (dil t x))
    (hn (aug ν R h {i} (fun j ↦ R j (dil t y)) 0)) (dil (ν i) (dil t y))
  rw [dist_dil hi.le, dist_dil ht.le] at d
  have tri {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b + c) : a^2 ≤ 2*(b^2+c^2) := by
    apply (pow_le_pow_left₀ ha hab 2).trans
    linarith [sq_nonneg (b-c)]
  have leq := tri (by positivity) d
  have lt := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hgt) (mul_pos hi ht)
  linarith only [leq, lt, hx, hy]

end OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.HeckeWeil.Ent
open HeckeWeil.AR

variable {s : Scale} {ι : Type} {ν : ι → ℝ}

theorem Sys.emit_of_dil (M : Sys s ν) {A B : Reg s}
    {x : M.G A} {y : M.G B} {f : Value A B}
    (hx : M.h x ≠ ⊤) (hy : M.h y ≠ ⊤) {i : ι} (hi : 0 < ν i)
    (e : ∀ t : ℝ, 0 < t → Emit (M.R i (dil t x)) f (M.R i (dil t y))) :
    Emit x f y := by
  unfold Emit
  have h : M.h (x ⊗ₑ y) ≠ ⊤ := by simpa using WithTop.add_ne_top.mpr ⟨hx,hy⟩
  apply (M.good _).ext_of_dil (by rw [M.h_act]; exact h) h hi
  intro t ht
  rw [← Gate.act_dil, dil_tensor, Mor.act, Mor.tensor]
  exact e t ht

theorem Sys.lower_of_dil (M : Sys s ν) {A : Reg s}
    {x : M.G A} (hx : M.h x ≠ ⊤) {i : ι} (hi : 0 < ν i)
    (e : ∀ t : ℝ, 0 < t → Lower (M.R i (dil t x)) 0) :
    Lower x 0 := by
  apply M.emit_of_dil hx (by rw [(M.good A).anchor]; simp) hi
  intro t ht
  rw [dil_anchor ht.le, mul_zero]
  simpa only [Sys.R, Mor.anchor, Lower] using e t ht

theorem Sys.upper_of_dil (M : Sys s ν) {A : Reg s}
    {x : M.G A} (hx : M.h x ≠ ⊤) {i : ι} (hi : 0 < ν i)
    (e : ∀ t : ℝ, 0 < t → Upper (M.R i (dil t x)) t) :
    Upper x 1 := by
  apply M.emit_of_dil (by rw [(M.good A).anchor]; simp) hx hi
  intro t ht
  rw [dil_anchor ht.le, mul_one]
  simpa only [Sys.R, Mor.anchor, Upper] using e t ht

end OAI.NumberTheory.HeckeWeil.Ent
