module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Layer
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Compressed
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tune

/-! Executing a strategy move with slack. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Tune

variable {c : Scale} {f : Format c}
variable {rates : Market → ℕ} {k : ℕ} {D D' : Alphabet} {a b : Weight} {r : ℝ}
  {m : Move k D D'}

/-- Potential slack for additive errors. -/
@[oom_hint] def slack (c : Scale) (x : ℕ) := x / c.r ^ 6

/-- Cut budget per counter. -/
@[oom_hint] def budget (c : Scale) (x : ℕ) := x / c.r ^ 9

/-- With room in all parameters and enough remaining high bits, advance one layer, going
from potential limit `x` to `y`. `r` here is the geometric contraction ratio; we must
allow `y` to cover `r*x` plus slack. -/
theorem step (v : Sound rates a b r m)
    (eqd : f.D = D) (nn : 0 ≤ r)
    (τ : ℕ) (ample : ⌜1000000⌝ ≤ τ) (small : τ ≤ c.M)
    (sq : size v ≤ τ) (pack : 2 ^ k ≤ τ)
    (fits : Fits D D' rates c.r c.p m)
    (room : τ ^ ⌜100⌝ * f.progress ≤ c.p) (hi : k ≤ f.n)
    (s : Stock f) (n : ℕ) (time : n + 3 ≤ c.p)
    (x y : ℕ) (lo : target c ≤ x) (bound : x ≤ c.E * c.p)
    (left : r * x + slack c x ≤ (y : ℝ)) :
    ∃ (f' : Format c) (s' : Stock f'),
      f'.D = D' ∧ f'.progress = τ ^ ⌜100⌝ * f.progress ∧ f'.n = f.n - k ∧
      Advance (s.stage a x) (s'.stage b y) n 3 := by
  subst D
  simp only [size, max_le_iff] at sq
  obtain ⟨⟨⟨hS, hA⟩, hR, hL⟩, ⟨hC, hT⟩, hN, hcost, hD, hH, hlen⟩ := sq
  let t : Turn f :=
    ⟨τ, ample, small, room, m.shape, hS, hA, hR, hL, hC, hT, D', hD.trans small, k, pack,
      f.n - k, (Nat.sub_add_cancel hi).symm, m.stencil, hH,
      fun i => (le_peak (fun j => (m.stencil.path j).length) i).trans hlen⟩
  obtain ⟨tax, htax, o⟩ := fits
  obtain ⟨sell, hon⟩ := seller o f.J (Turn.cap c)
  -- Additive costs fit the slack.
  have cash : v.bound.choose * (2 * budget c x) +
      v.bound.choose * (tax + 1) * Fintype.card (f.B × t.Z) ≤ slack c x := by
    have : v.bound.choose ≤ τ := hcost
    oom
  let P : t.Protocol :=
    { before := a
      after := b
      limit := x
      next := y
      budget := budget c x
      N := rates m.shape.market
      L := low c.r
      H := high c.r
      tax := tax
      seller := sell
      honest := hon
      modest := hN
      small := htax
      bar := bound
      cheap := by oom
      low := by unfold risk; oom
      high := by unfold risk; oom
      valid := v.valid
      bound := by
        intro w fees w' good mixed safe _ fair cheap out
        refine (v.bound.choose_spec _ _ w fees w' tax good mixed fair out).trans
          (le_trans ?_ left)
        rw [add_assoc]
        refine add_le_add (mul_le_mul_of_nonneg_left safe nn) ?_
        exact_mod_cast (le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ cheap) le_rfl) cash) }
  obtain ⟨s', h⟩ := t.layer P s n time
  exact ⟨t.next, s', rfl, rfl, rfl, h⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press.Tune
