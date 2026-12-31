module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Associate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Harmonic
public import OAI.Analysis.Langlands.Square

/-! # Symmetric square of Ω -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open Analysis.Langlands

open CategoryTheory Sites HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k] {R S T : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {g : S ⟶ T}

/-- Real symmetric square presheaf. -/
def qPre (k : Type) [Field k] [Points k] : VP (display k) where
  obj X := ModuleCat.of ℝ (Square ℝ ((Ω k).obj X))
  map f := ModuleCat.ofHom (Square.map (((Ω k).map f).hom.restrictScalars ℝ))
  map_id X := by
    rw [(Ω k).map_id]
    exact ModuleCat.hom_ext Square.map_id
  map_comp f g := by
    rw [(Ω k).map_comp]
    exact ModuleCat.hom_ext (Square.map_comp
      (((Ω k).map g).hom.restrictScalars ℝ) (((Ω k).map f).hom.restrictScalars ℝ))

/-- Real symmetric square sheaf. -/
def qSheaf (k : Type) [Field k] [Points k] : VP (display k) := (associate (qPre k)).dst

theorem isSheaf_q (k : Type) [Field k] [Points k] : Presheaf.IsSheaf (display k).J (qSheaf k) :=
  (associate (qPre k)).sheaf

/-- The symbols over a test. -/
abbrev QSym (d : Deco R) := VAt (qSheaf k) d.test

/-- Restrict square symbols. -/
def Hom.qmap (h : d.Hom d' f) : d.QSym →ₗ[ℝ] d'.QSym := resm _ h.arrow

/-- Square to sheaf. -/
def qsym (d : Deco R) : Square ℝ d.O →ₗ[ℝ] d.QSym := (associate (qPre k)).rep d.test

@[simp] lemma qmap_id (d : Deco R) : d.hom_id.qmap = LinearMap.id :=
  resm_id _ _

lemma Hom.qmap_comp (h : d.Hom d' f) (h' : d'.Hom d'' g) (x) :
    (h.comp h').qmap x = h'.qmap (h.qmap x) :=
  resm_comp_apply _ h'.arrow h.arrow x

lemma Hom.qmap_qsym (h : d.Hom d' f) (x) :
    h.qmap (d.qsym x) = d'.qsym (Square.map (h.omap.restrictScalars ℝ) x) :=
  (associate (qPre k)).res h.arrow x

lemma qsym_eq_iff {x y : Square ℝ d.O} :
    d.qsym x = d.qsym y ↔ Locally d.test fun _ f =>
      Square.map ((arrow_hom f).omap.restrictScalars ℝ) x =
        Square.map ((arrow_hom f).omap.restrictScalars ℝ) y :=
  (associate (qPre k)).eq_iff

lemma locally_qsym (z : d.QSym) : Locally d.test fun Y f =>
    ∃ x, (obj Y).qsym x = (arrow_hom f).qmap z :=
  (associate (qPre k)).loc z

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
