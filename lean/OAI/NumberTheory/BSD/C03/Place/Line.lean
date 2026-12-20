module

public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.C03.Form.TwistMaps
import OAI.NumberTheory.BSD.C03.Form.Shift
import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Bare places via line forms

On a monoidal AC, a monoidal bare place is equivalent to a monotone
one-parameter group of forms of the unit, with positive degree rate.

In one direction, take the shift on the unit. The action on any form
is twisting by the line (`shift_eq`); in particular actions commute.
Conversely, the shift action defined by a line is realizable just
by tensoring.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

public structure PlaceLine (A : AC) [A.Tensor] where
  n : ℝ
  n_pos : 0 < n
  line : ℝ → A.Form A.G.unit
  zero : line 0 = A.unit.form
  add (s t : ℝ) : line (s + t) = (line s).twist (line t)
  mass (t : ℝ) : (line t).mass = n * t
  mono : Monotone line

variable {A : AC} [A.Tensor] {X Y : A.G.Obj}

namespace BarePlace

public section

variable (v : A.BarePlace)

theorem isMonoidal_of_shift_eq (L : ℝ → A.Form A.G.unit)
    (h : ∀ t {X} (M : A.Form X), v.shift t M = (L t).twist M) :
    v.IsMonoidal :=
  ⟨fun t B D => by
    rw [v.form_tw, Bundle.tens_form, Bundle.tens_form, v.form_tw, h, h, Form.twist_tens]⟩

@[simp] theorem line_zero : v.line 0 = A.unit.form :=
  v.shift_zero A.unit.form

theorem line_mono : Monotone v.line := v.monotone_shift A.unit.form

@[simp] theorem mass_line (t : ℝ) :
    (v.line t).mass = v.n * t := by
  change (v.shift t A.unit.form).mass = _
  rw [v.mass_shift, Bundle.form_mass, Bundle.mass_unit, zero_add,
    show A.unit.fiber.vol = 1 from TensorVol.vol_unit, mul_one]

variable [v.IsMonoidal]

theorem shift_tens (t : ℝ) (L : A.Form X) (M : A.Form Y) :
    v.shift t (L.tens M) = (v.shift t L).tens M := by
  have h := IsMonoidal.form_tw_tens (v := v) t L.bundle M.bundle
  simp only [form_tw, Bundle.tens_form, Form.bundle_form] at h
  exact h

theorem shift_eq (t : ℝ) (L : A.Form X) :
    v.shift t L = (v.line t).twist L := by
  have h := v.shift_transport t (A.unit.form.tens L) X.unitLeft
  rw [Form.transport_unitLeft, shift_tens, ← Form.twist_eq] at h
  exact h

theorem shift_tens' (t : ℝ) (L : A.Form X) (M : A.Form Y) :
    v.shift t (L.tens M) = L.tens (v.shift t M) := by
  rw [shift_eq, shift_eq, Form.twist_tens']

theorem line_add (s t : ℝ) :
    v.line (s+t) = (v.line s).twist (v.line t) := by
  rw [← shift_eq]
  exact v.shift_add s t A.unit.form

theorem shift_commute (w : A.BarePlace) [w.IsMonoidal] (s t : ℝ) (L : A.Form X) :
    v.shift s (w.shift t L) = w.shift t (v.shift s L) := by
  rw [shift_eq, shift_eq, shift_eq, shift_eq, Form.twist_left_comm]

@[expose] def placeLine : A.PlaceLine :=
  ⟨v.n, v.n_pos, v.line, v.line_zero, v.line_add, v.mass_line, v.line_mono⟩

end
end BarePlace

namespace PlaceLine

variable (v : A.PlaceLine)

@[expose] public def datum : A.ShiftDatum where
  n := v.n
  n_pos := v.n_pos
  shift t _ L := (v.line t).twist L
  shift_zero L := by rw [v.zero, Form.unit_twist]
  shift_add s t _ L := by rw [v.add, Form.twist_assoc]
  shift_integral t _ _ _ _ _ h := h.twist _
  monotone_shift _ _ _ h := Form.twist_le_twist (v.mono h) le_rfl
  mass_shift t _ L := by rw [Form.mass_twist, v.mass, add_comm]

private def a (t : ℝ) (ht : t ≤ 0) : (v.line t).bundle ⟶ᵦ A.unit :=
  Bundle.Integral.lift (f := A.G.unit.id) (by
    rw [← Bundle.form_integral, Form.bundle_form]
    exact Form.le_def.mp ((v.mono ht).trans_eq v.zero))

private def inc (t : ℝ) (ht : t ≤ 0) :
    (v.line t).bundle.obj.tensLeft.NatTrans (.id A.C) where
  app X := X.unitLeft.hom ∘ₒ (v.a t ht).obj ⊗ₕ X.id
  naturality {X Y} f := by
    change (_ ∘ₒ _) ∘ₒ (v.line t).bundle.obj.id ⊗ₕ f = f ∘ₒ _ ∘ₒ _
    rw [← Hom.assoc f, ← unitLeft_nat, Hom.assoc, Hom.assoc,
      ← Hom.tens_comp, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id, Hom.id_comp, Hom.comp_id]

private theorem gen_inc (t : ℝ) (ht : t ≤ 0) (B : A.Bundle) :
    ((v.line t).tw B).gen B ((v.inc t ht).app B.obj) = B.fiber.id := by
  apply (Hom.cancel_right B.fiber.unitLeft.surjective).mp
  have h : ((v.line t).tw B).ofObj B ((v.inc t ht).app B.obj) ∘ᵦ ((v.line t).twIso B).hom =
      B.unitLeft.hom ∘ᵦ v.a t ht ⊗ₕᵦ B.id := Bundle.Hom.ext rfl
  have h := congrArg Bundle.Hom.fiber h
  change ((v.line t).tw B).gen B ((v.inc t ht).app B.obj) ∘ₒ B.fiber.unitLeft.hom =
    B.fiber.unitLeft.hom ∘ₒ A.G.unit.id ⊗ₕ B.fiber.id at h
  exact h.trans (unitLeft_nat B.fiber.id)

public theorem realizable : Nonempty v.datum.Realization := by
  refine ⟨{
    sh t := (v.line t).bundle.obj.tensLeft
    exact_sh t := inferInstance
    link t B := ((v.line t).tw B).link
    free t B := ((v.line t).tw B).free
    form t B := Form.form_tw (v.line t) B
    gen_map t B D f := ((B.ofObj D f).tw (v.line t)).comm
    inc := v.inc
    gen_inc := v.gen_inc
    range_inc := ?_
  }⟩
  intro s t h ht Z
  let b := (Form.le_def.mp (v.mono h)).lift
  have e : v.a s (h.trans ht) = v.a t ht ∘ᵦ b := Bundle.Hom.ext_fiber rfl

  have E : (v.inc s (h.trans ht)).app Z = (v.inc t ht).app Z ∘ₒ b.obj ⊗ₕ Z.id := by
    change Z.unitLeft.hom ∘ₒ (v.a _ _).obj ⊗ₕ Z.id =
      (Z.unitLeft.hom ∘ₒ (v.a _ _).obj ⊗ₕ Z.id) ∘ₒ _
    rw [e, Bundle.Hom.comp_obj, Hom.assoc, ← Hom.tens_comp, Hom.id_comp]
  rw [E, Hom.range_comp]
  exact Hom.map_le_range ..

@[expose] public def place : A.BarePlace where
  toShiftDatum := v.datum
  realizable := v.realizable

public instance : v.place.IsMonoidal :=
  v.place.isMonoidal_of_shift_eq v.line (fun _ _ _ => rfl)

@[simp] public theorem n_place : v.place.n = v.n := rfl

@[simp] public theorem shift_place (t : ℝ) (L : A.Form X) :
    v.place.shift t L = (v.line t).twist L := rfl

@[simp] public theorem line_place (t : ℝ) :
    v.place.line t = v.line t :=
  Form.twist_unit _

end PlaceLine
end OAI.NumberTheory.BSD.AC
