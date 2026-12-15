module

public import OAI.NumberTheory.Beal.Mordell.Equations
import OAI.NumberTheory.Beal.Mordell.Reduction
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Coprime.Lemmas

/-!
From a solution obtain a reduced binary cubic representing `|z| ^ m`.

This uses the classical binary cubic approach to Mordell's equation. To avoid
a large discriminant we treat most of the high-power summand as a square, to
get an equation `y² = x³ + z T²` with small `z`. We arrange a cubic with
`a = T, A = x, g = y`; then the syzygy gives `disc = z`. For integrality take
`b ≡ y/x mod T²`, so that `c = (b² - x)/T` and `B = (bx - y)/T` are multiples
of `T`, allowing us to set `d = (bc - 2B)/T`.

After reduction the first-vector constraints become constraints at some
primitive vector `t`.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

open Cubic

private theorem lift {x y z T : ℤ} (hy : y ^ 2 = x ^ 3 + z * T ^ 2) (hcop : IsCoprime x (T ^ 2))
    (hT : T ≠ 0) :
    ∃ f : Cubic ℤ, f.Valid ∧ f.disc = z ∧ f.a = T ∧ f.A = x := by
  obtain ⟨s, u, hu⟩ := hcop
  let b := s * y
  let c' := s ^ 2 * z - u * x * (s * x + 1)
  let B' := -u * y
  let f : Cubic ℤ := ⟨T, b, c' * T, b * c' - 2 * B', B' * T⟩
  have hv : f.Valid := by dsimp [Valid, f]; grobner
  have hx : f.A = x := by dsimp [A, f, b, c']; grobner
  have hg : f.g = y := by rw [g, hx]; dsimp [f, b, B']; grobner
  refine ⟨f, hv, ?_, rfl, hx⟩
  have hs := hv.syzygy (1, 0)
  rw [F_one, H_one, G_one, hx, hg, hy] at hs
  exact mul_right_cancel₀ (pow_ne_zero 2 hT) (add_left_cancel hs.symm)

private theorem inverse {p q : ℤ × ℤ} (hd : det p q ^ 2 = 1) :
    ∃ t, IsCoprime t.1 t.2 ∧ combo p q t = (1, 0) := by
  refine ⟨(q.2 * det p q, -p.2 * det p q), ⟨p.1, q.1, ?_⟩, ?_⟩
  · unfold det at *
    grobner
  · unfold combo det at *
    apply Prod.ext <;> grobner

public theorem descent (exclude : Exclusion) : Problem := by
  intro x y z m hz hm hzsmall hxsmall hcop hy
  have hz' : 0 < |z| := by omega
  have he : z ^ (2 * m) = (|z| ^ m) ^ 2 := by rw [← abs_pow, sq_abs, mul_comm, pow_mul]
  rw [pow_succ' z, he] at hy
  obtain ⟨f, hv, hdisc, ha, hx⟩ := lift hy (he ▸ hcop.pow_right) (pow_ne_zero _ hz'.ne')
  obtain ⟨p, q, hd, hn⟩ := hv.reduce (by rw [hdisc]; exact abs_pos.mp hz')
  obtain ⟨t, ht, hc⟩ := inverse hd
  have hz'' : (f.trans p q).disc = z := by rw [hv.trans_disc, hd, one_pow, one_mul, hdisc]
  have hx' : (f.trans p q).H t = x := by rw [hv.trans_H, hd, hc, H_one, one_mul, hx]
  apply exclude (f := f.trans p q) (m := m) (t := t)
  exact {
    valid := hv.trans_valid p q
    normal := hn
    two := hz''.symm ▸ hz
    five := hm
    small := hz''.symm ▸ hzsmall
    prim := ht
    value := by rw [hz'', trans_F, hc, F_one, ha]
    upper := hx'.symm ▸ hxsmall
    cop := by rw [hx', hz'']; exact hcop }

end OAI.NumberTheory.Beal.Mordell
