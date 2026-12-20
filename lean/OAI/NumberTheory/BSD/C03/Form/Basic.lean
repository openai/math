module

public import OAI.NumberTheory.BSD.C03.Core

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

/- Implementation. -/

variable {A : AC} {X Y Z : A.G.Obj}

-- Tiny proofs to minimize import dependencies here.
private theorem int_id (B : A.Bundle) : B.Integral B B.fiber.id := by
  refine ⟨B.obj.id, ?_⟩
  ext x
  simp [Bundle.gen, AddFun.Link.map, Iso.hom_apply]

private theorem int_comp (B D E : A.Bundle)
    {g : D.fiber ⟶ₒ E.fiber} {f : B.fiber ⟶ₒ D.fiber}
    (hg : D.Integral E g) (hf : B.Integral D f) :
    B.Integral E (g.comp f) := by
  obtain ⟨g, rfl⟩ := hg
  obtain ⟨f, rfl⟩ := hf
  refine ⟨g.comp f, ?_⟩
  ext x
  simp [Bundle.gen, AddFun.Link.map, Iso.hom_apply]

private structure Rep (A : AC) (X : A.G.Obj) where
  obj : A.C.Obj
  link : A.η.Link obj X
  free : A.Free obj

private abbrev Rep.bundle (L : Rep A X) : A.Bundle := ⟨L.obj, X, L.link, L.free⟩

private abbrev Bundle.rep (B : A.Bundle) : Rep A B.fiber := ⟨B.obj, B.link, B.free⟩

private def repSetoid (A : AC) (X : A.G.Obj) : Setoid (Rep A X) where
  r L M := L.bundle.Integral M.bundle X.id ∧ M.bundle.Integral L.bundle X.id
  iseqv := {
    refl _ := ⟨int_id _, int_id _⟩
    symm h := ⟨h.2, h.1⟩
    trans {_L M _N} h g := ⟨
      int_comp _ M.bundle _ g.1 h.1, int_comp _ M.bundle _ h.2 g.2⟩
  }

/-- Form on a fixed generic fiber. -/
public def Form (A : AC) (X : A.G.Obj) : Type 2 := Quotient (repSetoid A X)

/-- Associate the form represented by a bundle. -/
public def Bundle.form (B : A.Bundle) : A.Form B.fiber :=
  Quotient.mk _ B.rep

namespace Form

private def rep (L : A.Form X) : Rep A X := Quotient.out L

public def obj (L : A.Form X) : A.C.Obj := L.rep.obj

public def link (L : A.Form X) : A.η.Link L.obj X := L.rep.link

public theorem free (L : A.Form X) : A.Free L.obj := L.rep.free

end Form

@[expose] public section
namespace Form

/-- A bundle representative, with fiber definitionally `X`. -/
@[implicit_reducible] def bundle (L : A.Form X) : A.Bundle :=
  ⟨L.obj, X, L.link, L.free⟩

@[simp] theorem bundle_form (L : A.Form X) : L.bundle.form = L :=
  Quotient.out_eq L

/-- Integrality of a generic map between forms. -/
def Integral (L : A.Form X) (M : A.Form Y) (g : X ⟶ₒ Y) : Prop :=
  L.bundle.Integral M.bundle g

theorem Integral.id (L : A.Form X) : L.Integral L X.id :=
  int_id _

theorem Integral.comp {L : A.Form X} {M : A.Form Y} {N : A.Form Z}
    {g : Y ⟶ₒ Z} {f : X ⟶ₒ Y}
    (hg : M.Integral N g) (hf : L.Integral M f) : L.Integral N (g.comp f) :=
  int_comp _ _ _ hg hf

theorem eq_of_integral {L M : A.Form X} (h : L.Integral M X.id) (g : M.Integral L X.id) : L = M :=
  have : L.bundle.form = M.bundle.form := @Quotient.sound _ (repSetoid _ _) L.rep M.rep ⟨h,g⟩
  Eq.trans (bundle_form L).symm (Eq.trans this (bundle_form M))

instance : PartialOrder (A.Form X) where
  le L M := L.Integral M X.id
  le_refl _ := Integral.id _
  le_trans _ _ _ h g := Integral.comp g h
  le_antisymm _ _ := eq_of_integral

theorem le_def {L M : A.Form X} : L ≤ M ↔ L.Integral M X.id := Iff.rfl

theorem integral_id_iff (L M : A.Form X) : L.Integral M X.id ↔ L ≤ M := Iff.rfl

theorem Integral.mono {L L' : A.Form X} {M M' : A.Form Y} {g : X ⟶ₒ Y}
    (h : L.Integral M g) (hl : L' ≤ L) (hm : M ≤ M') : L'.Integral M' g :=
  (le_def.mp hm).comp (h.comp (le_def.mp hl))

end Form

namespace Bundle

private theorem form_bundle_integral (B : A.Bundle) :
    B.form.bundle.Integral B B.fiber.id ∧ B.Integral B.form.bundle B.fiber.id :=
  Quotient.exact (Form.bundle_form B.form)

/-- Identity to the canonical representative. -/
theorem integral_form_bundle (B : A.Bundle) : B.Integral B.form.bundle B.fiber.id :=
  (form_bundle_integral B).2

/-- Identity from the canonical representative. -/
theorem integral_form_bundle' (B : A.Bundle) : B.form.bundle.Integral B B.fiber.id :=
  (form_bundle_integral B).1

@[simp] theorem form_integral (B D : A.Bundle) (g : B.fiber ⟶ₒ D.fiber) :
    B.form.Integral D.form g ↔ B.Integral D g := by
  constructor
  · intro h
    exact int_comp B D.form.bundle D D.integral_form_bundle'
      (int_comp B B.form.bundle D.form.bundle h B.integral_form_bundle)
  · intro h
    exact int_comp B.form.bundle D D.form.bundle D.integral_form_bundle
      (int_comp B.form.bundle B D h B.integral_form_bundle')

end Bundle

namespace Form

variable (L : A.Form X)

def mass : ℝ := L.bundle.mass
def deg (U : X.Cut) : WithBot ℝ := L.bundle.deg U
def Good (U : X.Cut) : Prop := L.bundle.Good U

end Form
end
end OAI.NumberTheory.BSD.AC
