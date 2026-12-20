module

public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C03.Form.Transport
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.C03.Form.Maps

/-! # Tensor products of forms (binary) -/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor] {X Y Z W : A.G.Obj}

@[simp] theorem Bundle.tens_form (B D : A.Bundle) :
    (B ⊗ᵦ D).form = B.form.tens D.form := by
  have e : (B ⊗ᵦ D).fiber.id = B.fiber.id ⊗ₕ D.fiber.id := (Obj.id_tens_id ..).symm
  apply Form.eq_of_integral
  · rw [e]
    exact (B.integral_form_bundle.tens D.integral_form_bundle).form
  · rw [e]
    exact (B.integral_form_bundle'.tens D.integral_form_bundle').form

namespace Form

@[simp] theorem mass_tens (L : A.Form X) (M : A.Form Y) :
    (L.tens M).mass = L.mass * Y.vol + X.vol * M.mass := by
  rw [tens, Bundle.form_mass, Bundle.mass_tens]
  rfl

theorem Integral.tens {L : A.Form X} {M : A.Form Y} {L' : A.Form Z} {M' : A.Form W}
    {f : X ⟶ₒ Z} {g : Y ⟶ₒ W}
    (h : L.Integral L' f) (k : M.Integral M' g) :
    (L.tens M).Integral (L'.tens M') (f ⊗ₕ g) :=
  (Bundle.Integral.tens h k).form

theorem tens_mono {L L' : A.Form X} {M M' : A.Form Y}
    (h : L ≤ L') (k : M ≤ M') :
    L.tens M ≤ L'.tens M' := by
  rw [le_def, ← id_tens_id]
  exact Integral.tens h k

variable (L : A.Form X) (M : A.Form Y)

theorem transport_tens (e : X ≅ₒ Z) (d : Y ≅ₒ W) :
    (L.tens M).transport (e.tens d) = (L.transport e).tens (M.transport d) := by
  rw [transport_eq_iff, Iso.tens_symm]
  exact ⟨(integral_transport L e).tens (integral_transport M d),
    (integral_transport_symm L e).tens (integral_transport_symm M d)⟩

theorem transport_assoc (N : A.Form Z) :
    ((L.tens M).tens N).transport (X.assoc Y Z) = L.tens (M.tens N) := by
  have h := (L.bundle.assoc M.bundle N.bundle).form_transport
  simp only [Bundle.tens_form, bundle_form] at h
  exact h

theorem transport_assoc_symm (N : A.Form Z) :
    (L.tens (M.tens N)).transport (X.assoc Y Z).symm = (L.tens M).tens N := by
  rw [← transport_assoc, transport_transport_symm]

theorem transport_braid :
    (L.tens M).transport (X.braid Y) = M.tens L := by
  have h := (L.bundle.braid M.bundle).form_transport
  simp only [Bundle.tens_form, bundle_form] at h
  exact h

theorem transport_unitLeft :
    (A.unit.form.tens L).transport X.unitLeft = L := by
  have h := L.bundle.unitLeft.form_transport
  simp only [Bundle.tens_form, bundle_form] at h
  exact h

theorem transport_unitLeft_symm :
    L.transport X.unitLeft.symm = A.unit.form.tens L := by
  have h := transport_transport_symm (A.unit.form.tens L) X.unitLeft
  rwa [transport_unitLeft] at h

theorem transport_unitRight :
    (L.tens A.unit.form).transport X.unitRight = L := by
  have h := L.bundle.unitRight.form_transport
  simp only [Bundle.tens_form, bundle_form] at h
  exact h

theorem transport_unitRight_symm :
    L.transport X.unitRight.symm = L.tens A.unit.form := by
  have h := transport_transport_symm (L.tens A.unit.form) X.unitRight
  rwa [transport_unitRight] at h

end Form
end OAI.NumberTheory.BSD.AC
