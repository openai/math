module

public import OAI.NumberTheory.BSD.C03.Place.Bare
public import OAI.NumberTheory.BSD.C03.Form.Transport
import OAI.NumberTheory.BSD.C03.Form.Maps

/-!
# Shift action on forms

Basic lemmas on the shift action associated to a place.
Most only require a `ShiftDatum`.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} {X Y : A.G.Obj}

@[expose] public section

namespace ShiftDatum

variable (v : A.ShiftDatum)

theorem n_ne_zero : v.n ≠ 0 := v.n_pos.ne'

theorem shift_shift (s t : ℝ) (L : A.Form X) :
    v.shift s (v.shift t L) = v.shift (s + t) L :=
  (v.shift_add s t L).symm

@[simp] theorem shift_neg_shift (s : ℝ) (L : A.Form X) :
    v.shift (-s) (v.shift s L) = L := by
  rw [shift_shift, neg_add_cancel, shift_zero]

@[simp] theorem shift_shift_neg (s : ℝ) (L : A.Form X) :
    v.shift s (v.shift (-s) L) = L := by
  rw [shift_shift, add_neg_cancel, shift_zero]

@[simp] theorem integral_shift_shift_iff (s : ℝ)
    {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y} :
    (v.shift s L).Integral (v.shift s M) f ↔ L.Integral M f := by
  refine ⟨?_, v.shift_integral s⟩
  intro h
  have g := v.shift_integral (-s) h
  rwa [shift_neg_shift, shift_neg_shift] at g

theorem shift_integral_iff {s : ℝ}
    {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y} :
    (v.shift s L).Integral M f ↔ L.Integral (v.shift (-s) M) f := by
  rw [← v.integral_shift_shift_iff (-s), shift_neg_shift]

theorem integral_shift_iff {s : ℝ}
    {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y} :
    L.Integral (v.shift s M) f ↔ (v.shift (-s) L).Integral M f := by
  rw [← v.integral_shift_shift_iff (-s), shift_neg_shift]

@[simp] theorem shift_le_shift_iff (s : ℝ) {L M : A.Form X} :
    v.shift s L ≤ v.shift s M ↔ L ≤ M :=
  v.integral_shift_shift_iff s

theorem shift_le_iff {s : ℝ} {L M : A.Form X} :
    v.shift s L ≤ M ↔ L ≤ v.shift (-s) M :=
  v.shift_integral_iff

theorem le_shift_iff {s : ℝ} {L M : A.Form X} :
    L ≤ v.shift s M ↔ v.shift (-s) L ≤ M :=
  v.integral_shift_iff

theorem le_shift {s : ℝ} (hs : 0 ≤ s) (L : A.Form X) : L ≤ v.shift s L :=
  (v.shift_zero L).ge.trans (v.monotone_shift L hs)

theorem shift_le {s : ℝ} (hs : s ≤ 0) (L : A.Form X) : v.shift s L ≤ L :=
  (v.monotone_shift L hs).trans (v.shift_zero L).le

theorem shift_mono (s : ℝ) : Monotone (v.shift s (X := X)) :=
  fun _ _ => (v.shift_le_shift_iff s).mpr

theorem shift_le_shift {s t : ℝ} {L M : A.Form X} (h : s ≤ t) (hl : L ≤ M) :
    v.shift s L ≤ v.shift t M :=
  (v.monotone_shift L h).trans (v.shift_mono t hl)

/-- Shifting is an order automorphism. -/
def shiftOrderIso (s : ℝ) : A.Form X ≃o A.Form X where
  toFun := v.shift s
  invFun := v.shift (-s)
  left_inv := v.shift_neg_shift s
  right_inv := v.shift_shift_neg s
  map_rel_iff' := v.shift_le_shift_iff s

@[simp] theorem shiftOrderIso_apply (s : ℝ) (L : A.Form X) :
    v.shiftOrderIso s L = v.shift s L := rfl

@[simp] theorem shiftOrderIso_symm_apply (s : ℝ) (L : A.Form X) :
    (v.shiftOrderIso s).symm L = v.shift (-s) L := rfl

@[simp] theorem shift_inj (s : ℝ) {L M : A.Form X} :
    v.shift s L = v.shift s M ↔ L = M :=
  (v.shiftOrderIso s).injective.eq_iff

theorem shift_transport (s : ℝ) (L : A.Form X) (e : X ≅ₒ Y) :
    v.shift s (L.transport e) = (v.shift s L).transport e := by
  symm
  rw [Form.transport_eq_iff]
  exact ⟨v.shift_integral s (Form.integral_transport L e),
    v.shift_integral s (Form.integral_transport_symm L e)⟩

end ShiftDatum

namespace BarePlace

variable (v : A.BarePlace)

@[simp] theorem rank_tw (t : ℝ) (B : A.Bundle) :
    (v.tw t B).rank = B.rank := rfl

@[simp] theorem mass_tw (t : ℝ) (B : A.Bundle) :
    (v.tw t B).mass = B.mass + v.n * t * B.rank := by
  rw [← Bundle.form_mass, form_tw, v.mass_shift, Bundle.form_mass]
  rfl

@[simp] theorem integral_tw_tw (t : ℝ) (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) :
    (v.tw t B).Integral (v.tw t D) f ↔ B.Integral D f := by
  rw [← Bundle.form_integral, form_tw, form_tw, v.integral_shift_shift_iff, Bundle.form_integral]

end BarePlace

end
end OAI.NumberTheory.BSD.AC
