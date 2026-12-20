module

public import OAI.NumberTheory.BSD.C03.Form.Basic
public import OAI.NumberTheory.BSD.C03.Maps

/-!
# Transport of forms

Given a generic isomorphism `e : X ≅ₒ Y` and a form `L` on `X`,
`L.transport e` is the corresponding form on `Y`.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} {X Y Z : A.G.Obj}

@[expose] public section

namespace Form.Integral

/-- Lift an integral arrow to the canonical representatives of the forms. -/
def lift {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y}
    (h : L.Integral M f) : L.bundle ⟶ᵦ M.bundle :=
  Bundle.Integral.lift h

@[simp] theorem lift_fiber {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y}
    (h : L.Integral M f) : h.lift.fiber = f :=
  rfl

@[simp] theorem zero (L : A.Form X) (M : A.Form Y) : L.Integral M 0 :=
  Bundle.Integral.zero _ _

variable {L : A.Form X} {M : A.Form Y} {f g : X ⟶ₒ Y}

theorem add (hf : L.Integral M f) (hg : L.Integral M g) : L.Integral M (f + g) :=
  Bundle.Integral.add hf hg

theorem neg (hf : L.Integral M f) : L.Integral M (-f) :=
  Bundle.Integral.neg hf

theorem sub (hf : L.Integral M f) (hg : L.Integral M g) : L.Integral M (f - g) :=
  Bundle.Integral.sub hf hg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X ⟶ₒ Y}
    (h : ∀ i ∈ s, L.Integral M (f i)) : L.Integral M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _ _
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h _ (Finset.mem_insert_self ..)).add
        (ih (fun _ hi => h _ (Finset.mem_insert_of_mem hi)))

end Form.Integral

namespace Bundle

theorem Integral.form {B D : A.Bundle} {f : B.fiber ⟶ₒ D.fiber}
    (h : B.Integral D f) : B.form.Integral D.form f :=
  (B.form_integral D f).mpr h

theorem Hom.formIntegral {B D : A.Bundle} (f : B ⟶ᵦ D) :
    B.form.Integral D.form f.fiber :=
  f.integral.form

end Bundle

namespace Form

theorem integral_iff {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y} :
    L.Integral M f ↔ L.bundle.Integral M.bundle f :=
  Iff.rfl

/-- Transport a form through a generic isomorphism. -/
def transport (L : A.Form X) (e : X ≅ₒ Y) : A.Form Y :=
  (L.bundle.transport e).form

theorem integral_transport (L : A.Form X) (e : X ≅ₒ Y) :
    L.Integral (L.transport e) e.hom := by
  have h : L.bundle.form.Integral (L.transport e) e.hom :=
    (L.bundle.transportIso e).hom.formIntegral
  rwa [bundle_form] at h

theorem integral_transport_symm (L : A.Form X) (e : X ≅ₒ Y) :
    (L.transport e).Integral L e.symm.hom := by
  have h : (L.transport e).Integral L.bundle.form e.symm.hom :=
    (L.bundle.transportIso e).symm.hom.formIntegral
  rwa [bundle_form] at h

variable {L : A.Form X} {M : A.Form Y} {N : A.Form Z}

theorem transport_integral_iff {e : X ≅ₒ Y} {f : Y ⟶ₒ Z} :
    (L.transport e).Integral N f ↔ L.Integral N (f.comp e.hom) := by
  constructor
  · exact fun h => h.comp (integral_transport L e)
  · intro h
    have eq : (f.comp e.hom).comp e.symm.hom = f :=
      Hom.ext fun x => congrArg f (e.apply_symm_apply x)
    exact eq ▸ h.comp (integral_transport_symm L e)

theorem integral_transport_iff {e : X ≅ₒ Y} {f : Z ⟶ₒ Y} :
    N.Integral (L.transport e) f ↔ N.Integral L (e.symm.hom.comp f) := by
  constructor
  · exact fun h => (integral_transport_symm L e).comp h
  · intro h
    have eq : e.hom.comp (e.symm.hom.comp f) = f :=
      Hom.ext fun x => e.apply_symm_apply (f x)
    exact eq ▸ (integral_transport L e).comp h

theorem transport_le_iff {e : X ≅ₒ Y} :
    (L.transport e) ≤ M ↔ L.Integral M e.hom :=
  transport_integral_iff (f := Y.id)

theorem le_transport_iff {e : X ≅ₒ Y} :
    M ≤ (L.transport e) ↔ M.Integral L e.symm.hom :=
  integral_transport_iff (f := Y.id)

theorem transport_eq_iff {e : X ≅ₒ Y} :
    L.transport e = M ↔ L.Integral M e.hom ∧ M.Integral L e.symm.hom := by
  rw [le_antisymm_iff, transport_le_iff, le_transport_iff]

@[simp] theorem transport_refl (L : A.Form X) : L.transport (.refl _) = L := by
  rw [transport_eq_iff]
  have eq : (Iso.refl X).symm.hom = X.id :=
    Hom.ext (Iso.refl X).apply_symm_apply
  rw [eq]
  exact ⟨Integral.id _, Integral.id _⟩

theorem transport_trans (L : A.Form X) (e : X ≅ₒ Y) (d : Y ≅ₒ Z) :
    L.transport (e.trans d) = (L.transport e).transport d := by
  apply le_antisymm
  · rw [transport_le_iff]
    exact (integral_transport _ _).comp (integral_transport _ _)
  · rw [transport_le_iff, transport_integral_iff]
    exact integral_transport L (e.trans d)

@[simp] theorem transport_transport_symm (L : A.Form X) (e : X ≅ₒ Y) :
    (L.transport e).transport e.symm = L := by
  have h : e.trans e.symm = .refl _ := Iso.ext e.symm_apply_apply
  rw [← transport_trans, h, transport_refl]

@[simp] theorem transport_symm_transport (M : A.Form Y) (e : X ≅ₒ Y) :
    (M.transport e.symm).transport e = M := by
  have h : e.symm.trans e = .refl _ := Iso.ext e.apply_symm_apply
  rw [← transport_trans, h, transport_refl]

@[simp] theorem transport_le_transport {L' : A.Form X} (e : X ≅ₒ Y) :
    L.transport e ≤ L'.transport e ↔ L ≤ L' := by
  rw [transport_le_iff, integral_transport_iff,
      show (e.symm.hom.comp e.hom) = X.id from Hom.ext e.symm_apply_apply]
  exact le_def.symm

/-- Transport is an order isomorphism. -/
def transportOrderIso (e : X ≅ₒ Y) : A.Form X ≃o A.Form Y where
  toFun L := L.transport e
  invFun M := M.transport e.symm
  left_inv L := transport_transport_symm L e
  right_inv M := transport_symm_transport M e
  map_rel_iff' := transport_le_transport e

@[simp] theorem transportOrderIso_apply (e : X ≅ₒ Y) (L : A.Form X) :
    transportOrderIso e L = L.transport e := rfl

@[simp] theorem transportOrderIso_symm_apply (e : X ≅ₒ Y) (M : A.Form Y) :
    (transportOrderIso e).symm M = M.transport e.symm := rfl

end Form

namespace Bundle

theorem Iso.form_transport {B D : A.Bundle} (e : B ≅ᵦ D) :
    B.form.transport e.fiber = D.form :=
  Form.transport_eq_iff.mpr ⟨e.hom.formIntegral, e.symm.hom.formIntegral⟩

@[simp] theorem transport_form (B : A.Bundle) (e : B.fiber ≅ₒ X) :
    (B.transport e).form = B.form.transport e :=
  (B.transportIso e).form_transport.symm

end Bundle

end
end OAI.NumberTheory.BSD.AC
