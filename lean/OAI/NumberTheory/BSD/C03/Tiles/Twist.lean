module

public import OAI.NumberTheory.BSD.C03.Tiles.Tensor
public import OAI.NumberTheory.BSD.C03.Form.Twist
import OAI.NumberTheory.BSD.C03.Place.Line
import OAI.NumberTheory.BSD.Prob.Flags.Tensor

/-!
# Flag lattices with twists

Compatibility for a twist of any mass; integrality criterion converting
a uniform score gain into a saving on twists.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC.Place

variable {A : AC} [A.Tensor] (v : A.Place) {B D : A.Bundle}
  {x : F B.Cut} {y : F D.Cut}

theorem flag_zero (B : A.Bundle) : v.flag B 0 = 0 := by
  simpa using v.flag_anchor B 0

theorem flag_shift (hx : v.ValidFlag B x) (c : ℝ) :
    v.flag B (shift x c) = shift (v.flag B x) c :=
  hx.laminate_shift c

variable [A.TorsionComplete]

theorem flag_tw (L : A.Form A.G.unit) (hx : v.ValidFlag B x) :
    (v.flag (L.tw B) x).form = L.twist (v.flag B x).form := by
  let R := L.bundle.fiber.rect B.fiber
  have h (s : ℝ) : (L.twIso B).fiber.hom.map (cut (R.tensor 0 x) s) = cut x s := by
    rw [R.zero_tensor, R.push_right.cut_pushF]
    exact map_unitLeft_tens _
  have hl : v.ValidFlag L.bundle 0 := v.validFlag capped_zero
  have ht : v.ValidFlag (L.tw B) x := v.validFlag (B := L.tw B) hx.bounded
  rw [← v.transport_flag (v.validFlag_tensor hl hx) ht
    (L.twIso B) h, v.flag_tensor' hl hx, v.flag_zero, BarePlace.Lat.form_tens,
    BarePlace.Lat.form_zero, Form.bundle_form, Form.twist_eq]
  rfl

/-- Integrality after modification. If integral up to a twist `L` before,
and increasing scores by at least `c`, then integral up to the twist `L`
shifted locally by `-c`. -/
theorem integral_flag_shift
    (hx : v.ValidFlag B x) (hy : v.ValidFlag D y)
    {L : A.Form A.G.unit} {f : B.fiber ⟶ₒ D.fiber}
    (hf : B.form.Integral (L.twist D.form) f) {c : ℝ}
    (h : ∀ s, f.map (cut x s) ≤ cut y (s+c)) :
    (v.flag B x).form.Integral ((v.shift (-c) L).twist (v.flag D y).form) f := by
  have ht : v.ValidFlag (L.tw D) y := v.validFlag (B := L.tw D) hy.bounded
  have hf' : B.Integral (L.tw D) f := by
    rw [← Bundle.form_integral, L.form_tw]
    exact hf
  rw [v.shift_eq, Form.twist_assoc, ← v.shift_eq, ← v.flag_tw L hy,
    ← BarePlace.Lat.form_shift, ← v.flag_shift ht]
  refine v.integral_flag hx (ht.shift _) hf' ?_
  intro s
  rw [cut_shift, sub_neg_eq_add]
  exact h s

end OAI.NumberTheory.BSD.AC.Place
