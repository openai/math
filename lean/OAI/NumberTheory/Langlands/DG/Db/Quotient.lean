module

public import OAI.NumberTheory.Langlands.DG.Db.Base
public import OAI.NumberTheory.Langlands.DG.Quot
public import OAI.NumberTheory.Langlands.Derived.Localization.Acyclic
import all OAI.NumberTheory.Langlands.DG.Db.Derived
import OAI.NumberTheory.Langlands.Derived.DbTransfer
import OAI.NumberTheory.Langlands.Derived.TotKill
import OAI.NumberTheory.Langlands.Derived.Heart

/-! Assemble derived category law. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Db

open _root_.CategoryTheory
attribute [local instance] linearA

variable (A : Ac.{0}) [QLinear A]

public def π : Enh (cpx A) (Db A) :=
  (cpx A).quotient (Total A)

public theorem up_eq : up A = cpx.ι A ⋙ (π A).h := Eq.refl _

variable [RoofLaw] [Base]

public theorem localization :
    Derived.Localization (C := (cpx A).triCat) (D := (Db A).triCat)
      (cpx.ι A) (π A).h where
  toComplexes := Base.complexes A
  toFractions := RoofLaw.fractions (cpx A) (Total A)
  exact := ((cpx A).quotient (Total A)).exact

private theorem heart [Abel A] : Derived.Heart (C := (Db A).triCat) (up A) :=
  (localization A).heart

variable {A}

private theorem ext [Abel A] {D : DGCat.{0}} [Stable D]
    (f : A ⥤ D.Obj) [f.Additive] (h : Fits f) :
    ∃ F : Enh (Db A) D, up A ⋙ F.h = f := by
  obtain ⟨G, hG⟩ := Base.extend f h.neg
  rw [← hG] at h ⊢
  obtain ⟨ses, neg⟩ := Derived.fits h
  have k := Derived.kills (C := (cpx A).triCat) (i := cpx.ι A) G.exact ses neg
  obtain ⟨F, hF⟩ := (cpx A).quotient_desc (Total A) G k
  use F
  rw [← hF, DGCat.Obj.comp_h]
  rfl

public theorem mk : Law where
  seed A _ _ := Derived.seed (heart A)
  effaces A _ _ := (heart A).effaces
  control A _ D _ :=
    (Base.control A D).comp ((cpx A).quotient (Total A))
      ((cpx A).quotient_qff (Total A) D)
  extend := ext
  ff F := (heart _).ff_enh F

end OAI.NumberTheory.Langlands.DG.Db
