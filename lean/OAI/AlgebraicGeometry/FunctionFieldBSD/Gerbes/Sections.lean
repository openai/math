module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Model
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar

/-!
# Sections of neutral TBs

`A.vec` coordinates of a section; for neutral TB induces `Neutral.sec`.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Matrix

namespace TB

variable {X : Scheme.{0}} {M : X.Mod} {i : Type}

/-- Coordinates of sections. -/
def Coord.vec (c : Coord i M) : M.Sections →+ (i → X.R0) where
  toFun s := c.raw (fun x ↦ s x ())
  map_add' _ _ := map_add c.raw _ _
  map_zero' := map_zero c.raw

lemma Coord.vec_apply (c : Coord i M) (s) :
    c.vec s = c.raw (fun x ↦ s x ()) := rfl

lemma Coord.IsBC.vec_injective {c : Coord i M} (h : c.IsBC) : Injective c.vec := by
  intro s t e
  rw [Coord.vec_apply, Coord.vec_apply] at e
  exact Sheets.Hom.ext (funext fun x ↦ funext fun | () => congrFun (h.raw_injective e) x)

variable [Fintype i] [DecidableEq i] {A : X.TB i} {c : Coord i M}
  {R : Type} [CommRing R]

lemma Rep.reg_vec (h : A.Rep c) (s) : A.Reg (c.vec s) := h.reg_section s

lemma Rep.reg_iff_vec (h : A.Rep c) {v} : A.Reg v ↔ ∃ s, c.vec s = v :=
  ⟨h.lift_section, fun ⟨s,e⟩ ↦ e ▸ h.reg_vec s⟩

omit [Fintype i] [DecidableEq i] in
lemma Coord.vec_smul (c : Coord i M) (f : X ⟶ Sp R) (r : R) (s : M.Sections) :
    letI := Module.compHom M.Sections f.spSections
    letI := f.algR0
    c.vec (r • s) = r • c.vec s :=
  c.raw.map_smulₛₗ (f.spCoord r) (fun x ↦ s x ())

def Rep.sec (h : A.Rep c) (f : X ⟶ Sp R) :
    letI := Module.compHom M.Sections f.spSections
    M.Sections ≃ₗ[R] A.sec f :=
  letI := Module.compHom M.Sections f.spSections
  .ofBijective (show M.Sections →ₗ[R] A.sec f from {
    toFun s := ⟨c.vec s, h.reg_vec s⟩
    map_add' _ _ := Subtype.ext (map_add ..)
    map_smul' _ _ := Subtype.ext (c.vec_smul f ..)
  }) ⟨fun _ _ e ↦ h.bc.vec_injective (congrArg Subtype.val e), fun v ↦
    let ⟨s,e⟩ := h.reg_iff_vec.mp v.property
    ⟨s,Subtype.ext e⟩⟩

lemma Rep.sec_apply (h : A.Rep c) (f : X ⟶ Sp R) (s) :
    (h.sec f s).val = c.vec s := rfl

/-- Coordinates of sections. -/
abbrev vec (A : X.TB i) := A.coords.vec

lemma vec_apply (s) : A.vec s = A.coord (fun x ↦ s x ()) := rfl

namespace Neutral

lemma vec_injective (h : A.Neutral) : Injective A.vec := h.bc.vec_injective

lemma reg_vec (h : A.Neutral) (s) : A.Reg (A.vec s) := h.rep.reg_vec s

lemma reg_iff_vec (h : A.Neutral) {v} : A.Reg v ↔ ∃ s, A.vec s = v := h.rep.reg_iff_vec

def sec (h : A.Neutral) (f : X ⟶ Sp R) :
    letI := Module.compHom A.sheaf.Sections f.spSections
    A.sheaf.Sections ≃ₗ[R] A.sec f :=
  h.rep.sec f

lemma sec_apply (h : A.Neutral) (f : X ⟶ Sp R) (s) :
    (h.sec f s).val = A.vec s := rfl

lemma vec_sec_symm (h : A.Neutral) (f : X ⟶ Sp R) (s : A.sec f) :
    A.vec ((h.sec f).symm s) = s :=
  congrArg Subtype.val ((h.sec f).apply_symm_apply s)

end Neutral
end TB
end AlgebraicGeometry.Scheme
