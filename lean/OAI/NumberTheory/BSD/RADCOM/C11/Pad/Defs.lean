module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.AmpDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnSide
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Shadow
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Realize
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Realize
open Sheet Diag

/-- Distinguished (regular) cuts on columns of words. -/
abbrev Distinguish {C : Sheet} [C.Tensor] (X : C.Ob) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
    (X.word I).Col → C.Cut → Prop

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Strict] {G : QGroup} {Φ : CoreAction W G}
  {F : W.Strong T} {L : Joint U T D} {P : Type}

structure Pad (G : QGroup) (F : W.Strong T) (L : Joint U T D) (P : Type) where
  spectator : Pack F L
  V : P → ZSeq G ι → D.C.Ob

namespace Pad

variable (p : Pad G F L P) (r : Realize G F L P)

abbrev base := p.spectator.base

/-- The new realization after padding. -/
def post : Realize G F L P where
  blank := p.spectator * r.blank
  H x := p.spectator * r.H x
  V := p.V

theorem post_obj {m} (h : WaveCfg.IsH m) :
    (p.post r).obj m = p.spectator.tgt * r.obj m := by
  cases m with
  | blank | H => rfl
  | V => exact False.elim h

theorem post_pack (m) : (p.post r).pack m = p.spectator * r.pack m := by cases m <;> rfl

variable (X : D.G.Ob) {I : Type} [Fintype I]

/-- Product of post choices rearranged so spectator factors come first. -/
def word (m : I → WaveMode G ι P) : D.C.Ob :=
  D.transport ((p.post r).wordObj m)
    (Ob.unzipTen Finset.univ (fun _ : I => p.base) (fun _ => X))

variable {X}

/-- Amplified product of post choices. -/
def column (m : I → WaveMode G ι P) (A : (X.word I).Col) : D.C.Ob :=
  D.amp (A.tensorLeft (p.base.word I)) (p.word r X m)

/-- Pad invariant. Use alongside `r.Valid X`. -/
structure Works (M : Rig F L Φ) (X : D.G.Ob) (R : Distinguish X) : Prop where
  spectator : p.spectator.NL
  rank : p.base.rk = 1
  ready (x) : ∃ c, M.Ready c (p.spectator * r.blank) (p.V x)
  slope (m) : D.slope ((p.post r).obj m) = D.slope (r.obj m)
  shadow {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (m : I → WaveMode G ι P) (A : (X.word I).Col) :
    D.Shadowing (p.base.word I) (D.amp A (r.wordObj m)) (p.column r m A) (R I A)

end Pad

/-- Existence of a working pad. -/
def Padded (r : Realize G F L P) (M : Rig F L Φ) (X : D.G.Ob)
    (R : Distinguish X) : Prop :=
  ∃ p : Pad G F L P, p.Works r M X R

end OAI.NumberTheory.BSD.RADCOM.Realize
