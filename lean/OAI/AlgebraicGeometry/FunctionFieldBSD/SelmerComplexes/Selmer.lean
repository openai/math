module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.AGp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Frame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Seal

/-!
# Selmer complexes over the Laurent line

* `A.compactFrame` is the compact-support complex, using completions
  (or their constant field extensions) at both ends.
* `D.frame` (`D : Condition A`) is its variant with local conditions.

Both are packaged as a `Frame`: arithmetic and geometric complexes
with geometric Frobenius and base change.

`A.endPair`: boundary map local points → H¹ of compact.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cx
open OAI.AlgebraicGeometry.FunctionFieldBSD La Sel

variable {p : ℕ} [Fact p.Prime] (A : AGp (Sp (G p)))

namespace OAI.NumberTheory.Transcendence.AGp

lemma pocketFrob_comp_pocketBase :
    A.pocketFrob.comp A.pocketBase = A.pocketBase := by
  apply Pocket.Arrow.ext
  · dsimp only [pocketFrob, pocketBase, Pocket.Arrow.comp]
    rw [etPull_comp]
    exact etPull_congr _ _ _ (by rw [← Sp.map_comp, φG_comp_cG])
  · intro v
    dsimp only [pocketFrob, pocketBase, Pocket.Arrow.comp]
    rw [etPull_comp]
    exact etPull_congr _ _ _ (by rw [← Sp.map_comp, φL_comp_cL])

abbrev compactFrame : OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame where
  ar := A.pocket.C
  geo := A.pocketG.C
  Φ := A.pocketFrob.C
  res := A.pocketBase.C
  comm := by rw [← Pocket.Arrow.comp_C, pocketFrob_comp_pocketBase]

def endClass (v : Bool) :
    A.pt (tip p v) ≃+ (A.pocket.bank.L v).H 0 :=
  (A.ptSections _).trans (A.pocket.L v).hZero

def endClasses :
    (∀ v, A.pt (tip p v)) ≃+ A.pocket.bank.allL.H 0 :=
  (AddEquiv.piCongrRight A.endClass).trans
    (pi.HEquiv A.pocket.bank.L 0).symm

def endPair : (∀ v, A.pt (tip p v)) →+ A.pocket.C.H 1 :=
  (fiber.δ A.pocket.bank.diff rfl).comp A.endClasses.toAddMonoidHom

end OAI.NumberTheory.Transcendence.AGp

variable {A}
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Condition

variable (D : Condition A)

abbrev sealAr : Seal (EtSite (Sp (G p))) (fun _ => EtSite (Sp (L p))) where
  toPocket := A.pocket
  D v := .of (D.ar v)
  inc v := (A.ptSections _).toAddMonoidHom.comp (D.ar v).subtype

abbrev sealG : Seal (EtSite (Sp (Gg p))) (fun _ => EtSite (Sp (Lg p))) where
  toPocket := A.pocketG
  D v := .of (D.geo v)
  inc v := (A.ptSections _).toAddMonoidHom.comp (D.geo v).subtype

def sealBase : D.sealAr.Arrow D.sealG where
  toArrow := A.pocketBase
  D := D.base
  inc v x := A.onGlobal_ptSections_pull _ (tip_map_cL p v) x.val

def sealFrob : D.sealG.Arrow D.sealG where
  toArrow := A.pocketFrob
  D := D.frob
  inc v x := A.onGlobal_ptSections_pull _ (tipg_map_φL p v) x.val

lemma sealFrob_comp_sealBase : D.sealFrob.comp D.sealBase = D.sealBase :=
  Seal.Arrow.ext A.pocketFrob_comp_pocketBase fun v => AddMonoidHom.ext (D.frob_base v)

abbrev frame : Frame where
  ar := D.sealAr.diagram.tot
  geo := D.sealG.diagram.tot
  Φ := D.sealFrob.diagram.tot
  res := D.sealBase.diagram.tot
  comm := by
    rw [← Cospan.Hom.comp_tot, ← Seal.Arrow.comp_diagram, sealFrob_comp_sealBase]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Condition
