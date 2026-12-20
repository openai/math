module

public import OAI.NumberTheory.BSD.C03.Form.TensorMaps
public import OAI.NumberTheory.BSD.C03.Form.Twist
import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.Wire.Unit

/-! # Twist by a form: relations, maps -/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor] {X Y : A.G.Obj}

namespace Form

variable (L : A.Form A.G.unit) (M : A.Form X)

theorem twist_eq : L.twist M = (L.tens M).transport X.unitLeft := by
  exact (L.bundle ⊗ᵦ M.bundle).transport_form X.unitLeft

@[simp] theorem form_tw (B : A.Bundle) :
    (L.tw B).form = L.twist B.form := by
  change ((L.bundle ⊗ᵦ B).transport B.fiber.unitLeft).form = _
  rw [twist_eq, Bundle.transport_form, Bundle.tens_form, bundle_form]

@[simp] theorem rank_tw (B : A.Bundle) :
    (L.tw B).rank = B.rank := rfl

@[simp] theorem mass_tw (B : A.Bundle) :
    (L.tw B).mass = L.mass * B.rank + B.mass := by
  change (L.bundle ⊗ᵦ B).mass = _
  rw [Bundle.mass_tens, show L.bundle.rank = 1 from TensorVol.vol_unit, one_mul]
  rfl

@[simp] theorem mass_twist :
    (L.twist M).mass = L.mass * X.vol + M.mass := by
  rw [twist_eq, mass_transport, mass_tens, TensorVol.vol_unit, one_mul]

@[simp] theorem unit_twist :
    A.unit.form.twist M = M := by
  rw [twist_eq, transport_unitLeft]

theorem twist_eq' :
    L.twist M = (M.tens L).transport X.unitRight := by
  rw [twist_eq, ← transport_braid, ← transport_trans]
  exact congrArg _ (Iso.ext_hom (unitLeft_braid X))

theorem twist_comm (L' : A.Form A.G.unit) :
    L.twist L' = L'.twist L := by
  rw [twist_eq L L', twist_eq' L' L,
    Iso.ext_hom (unitLeft_unit (C := A.G))]

@[simp] theorem twist_unit :
    L.twist A.unit.form = L := by
  rw [twist_comm, unit_twist]

theorem twist_tens (N : A.Form Y) :
    L.twist (M.tens N) = (L.twist M).tens N := by
  rw [twist_eq, twist_eq, ← transport_assoc, ← transport_trans,
    show (A.G.unit.assoc X Y).trans (X ⊗ₒ Y).unitLeft =
      X.unitLeft.tens (.refl Y) from Iso.ext_hom (unitLeft_tens_assoc X Y),
    transport_tens, transport_refl]

theorem twist_tens' (N : A.Form Y) :
    L.twist (M.tens N) = M.tens (L.twist N) := by
  rw [twist_eq', twist_eq', ← transport_assoc_symm, ← transport_trans,
    show (X.assoc Y A.G.unit).symm.trans (X ⊗ₒ Y).unitRight =
      (Iso.refl X).tens Y.unitRight from Iso.ext_hom (unitRight_tens_assoc_symm X Y),
    transport_tens, transport_refl]

theorem transport_twist (e : X ≅ₒ Y) :
    (L.twist M).transport e = L.twist (M.transport e) := by
  rw [twist_eq, twist_eq, ← transport_trans,
    show X.unitLeft.trans e = ((Iso.refl A.G.unit).tens e).trans Y.unitLeft from
      Iso.ext_hom (unitLeft_nat e.hom).symm,
    transport_trans, transport_tens, transport_refl]

theorem twist_assoc (L' : A.Form A.G.unit) (N : A.Form X) :
    (L.twist L').twist N = L.twist (L'.twist N) := by
  rw [twist_eq (L.twist L'), ← twist_tens, transport_twist, ← twist_eq]

theorem twist_left_comm (L' : A.Form A.G.unit) (N : A.Form X) :
    L.twist (L'.twist N) = L'.twist (L.twist N) := by
  rw [← twist_assoc, twist_comm L L', twist_assoc]

variable {M} {N : A.Form Y} {f : X ⟶ₒ Y}

theorem Integral.twist_mono {L L' : A.Form A.G.unit}
    (h : M.Integral N f) (hle : L ≤ L') :
    (L.twist M).Integral (L'.twist N) f := by
  rw [twist_eq, twist_eq, transport_integral_iff, ← unitLeft_nat]
  exact (integral_transport _ _).comp ((le_def.mp hle).tens h)

theorem Integral.twist (h : M.Integral N f) :
    (L.twist M).Integral (L.twist N) f :=
  h.twist_mono le_rfl

theorem twist_le_twist {L L' : A.Form A.G.unit} {M M' : A.Form X}
    (hl : L ≤ L') (hm : M ≤ M') :
    L.twist M ≤ L'.twist M' :=
  (le_def.mp hm).twist_mono hl

end Form

namespace Bundle

variable {B D : A.Bundle}

/-- Generic action on twisted bundles. -/
theorem gen_tw {L L' : A.Form A.G.unit} (a : L.bundle ⟶ᵦ L'.bundle) (f : B ⟶ᵦ D) :
    (L.tw B).gen (L'.tw D) (a.obj ⊗ₕ f.obj) ∘ₒ B.fiber.unitLeft.hom =
      D.fiber.unitLeft.hom ∘ₒ a.fiber ⊗ₕ f.fiber := by
  have h : ((L.tw B).ofObj (L'.tw D) (a.obj ⊗ₕ f.obj)) ∘ᵦ (L.twIso B).hom =
      (L'.twIso D).hom ∘ᵦ (a ⊗ₕᵦ f) := Hom.ext rfl
  exact congrArg Hom.fiber h

theorem gen_tw_eq {L L' : A.Form A.G.unit} (a : L.bundle ⟶ᵦ L'.bundle)
    (ha : a.fiber = A.G.unit.id) (f : B ⟶ᵦ D) :
    (L.tw B).gen (L'.tw D) (a.obj ⊗ₕ f.obj) = f.fiber := by
  apply (Obj.Hom.cancel_right B.fiber.unitLeft.surjective).mp
  rw [gen_tw, ha, Obj.unitLeft_nat]

variable (L : A.Form A.G.unit)

@[expose] def Hom.tw (f : B ⟶ᵦ D) : L.tw B ⟶ᵦ L.tw D where
  obj := L.obj.id ⊗ₕ f.obj
  fiber := f.fiber
  comm := gen_tw_eq L.bundle.id rfl f

@[simp] theorem Hom.tw_obj (f : B ⟶ᵦ D) :
    (f.tw L).obj = L.obj.id ⊗ₕ f.obj := rfl

@[simp] theorem Hom.tw_fiber (f : B ⟶ᵦ D) :
    (f.tw L).fiber = f.fiber := rfl

theorem Integral.tw {f : B.fiber ⟶ₒ D.fiber} (h : B.Integral D f) :
    (L.tw B).Integral (L.tw D) f :=
  (h.lift.tw L).integral

@[expose] def Iso.tw (e : B ≅ᵦ D) : L.tw B ≅ᵦ L.tw D where
  obj := (Obj.Iso.refl L.obj).tens e.obj
  fiber := e.fiber
  comm := (e.hom.tw L).comm

@[simp] theorem Iso.tw_obj (e : B ≅ᵦ D) :
    (e.tw L).obj = (Obj.Iso.refl L.obj).tens e.obj := rfl

@[simp] theorem Iso.tw_fiber (e : B ≅ᵦ D) :
    (e.tw L).fiber = e.fiber := rfl

end Bundle
end OAI.NumberTheory.BSD.AC
