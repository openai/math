module
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Chest
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Witness

/-!
# Unload a vertical chest into calibration data
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

open Diag
open scoped Quaternion

class Unload : Prop where
  realize [UPTheory]
      {W V D : Coh} [W.Here] [V.Here] [D.Here] [D.Linear KB]
      {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
      {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L]
      {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal]
      {M : Rig F L Φ}
      {S T : Shell D.G}
      {c : ℍ → Chart S ℝ} {d : ℍ → ℍ → Chart T ℝ} {b : S.Box S T}
      {p : Palette G F L S T} (hp : p.Valid M c d b)
      {a : ℕ} {I : Type} [Fintype I] {k : Chest S T a I}
      (hk : k.Valid c d b) (hn : p.Neutral k.one.base) :
    ∃ m : C12.CalBase D a I (ZSeq G ι), m.Valid M

end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
