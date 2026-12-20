module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Output
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bake
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Comp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here] [D.C.Linear KB]
variable {S : GoodSet} {G : QGroup} {T : Tower}
variable {L : Joint U W D} {Φ : CoreAction W G}

/-- Vertical family diagonal law (only imposed at identity translate). -/
structure Vertical (x : ℕ) (K : ZSeq G ι → Pen T D.C) : Prop where
  unary (z) : Unary x (K z)
  rank : (K 1).rk = 1
  semi {u : HMat ℕ} (hu : u.Width {x}) : D.Semi ((K 1).obj u) (u.diagonal x)

/-- Vertical input; witness for representatives at the chosen UL. -/
structure VerticalInput (L : Joint U W D) (Φ : CoreAction W G)
    (x : ℕ) (K : ZSeq G ι → Pen T D.C) : Prop extends Vertical x K where
  bake : ∃ M : Rig (Strong.id W) L Φ, BakeV M K

/-- Paired test against a horizontal family. -/
structure Paired (U : Ultrafilter ι) (x : ℕ) (K : ZSeq G ι → Pen T D.C)
    (y : ℕ) (H : Pen T D.C) (g : Z G → ℝ) : Prop where
  ne : x ≠ y
  color : color x = color y
  unary : Unary y H
  rank : H.rk = 1
  deg : D.d (H.obj 0) = 0
  cont : Continuous g
  mixed (z) :
    D.d (((K z).prod H).obj (QMat.unitRow x + QMat.unitRow y).sq) = g (z.lim U)

/-- Pairing including horizontal witnesses. -/
structure PairInput (L : Joint U W D) (x : ℕ) (K : ZSeq G ι → Pen T D.C)
    (y : ℕ) (H : Pen T D.C) (g : Z G → ℝ) : Prop extends Paired U x K y H g where
  bake : BakeH (Strong.id W) L H

variable [D.Here]

/-- Extension capability, at fixed tower. -/
def Extension (T : Tower) (L : Joint U W D) (i : W.Map D) (Φ : CoreAction W G)
    (old : PhaseRF W S G → Prop) (new : PhaseRF D S G → Prop) : Prop :=
  ∀ {x K}, VerticalInput (T := T) L Φ x K →
    ∃ o : Output W D S G T, o.Valid i old new x ∧
      ∀ {y H g}, PairInput L x K y H g → o.Mixes old x y H g

end OAI.NumberTheory.BSD.RADCOM.Renew
