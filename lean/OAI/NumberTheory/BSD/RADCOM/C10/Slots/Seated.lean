module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Replay
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Probe
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Slots
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Realize
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Diag C10
open scoped Quaternion

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Strict] [V.Strict] {F : W.Strong V} {L : Joint U V D}
    {G : QGroup}

namespace Realize

variable (r : Realize G F L ℍ) {C : Type} [Fintype C]

/-- With exterior pack. -/
def letterObj (c : C → Cfg G ι) (Y : Pack F L) : D.C.Ob :=
  r.wordObj c * Y.tgt

def letterPack (c : C → Cfg G ι) (Y : Pack F L) : Pack F L :=
  r.wordPack c * Y

theorem letterPack_tgt {c : C → Cfg G ι} (hc : ∀ i, (c i).IsH) (Y : Pack F L) :
    (r.letterPack c Y).tgt = r.letterObj c Y := by
  rw [letterPack, Pack.tgt_mul, wordPack_tgt _ hc]; rfl

end Realize

namespace C10.Slots

variable {N : Sheet} {Φ : N.Map D.G}

open Cfg

structure Seated (S : Slots Φ) (ext : Φ.Link → Pack F L)
    (r : Realize G F L ℍ) : Prop where
  valid : r.Valid S.M
  H_zero : (r.H 0).Same r.blank
  V_zero (z) : r.V 0 z = r.blank.tgt
  degree {C : Type} [Fintype C] [Nonempty C] (y) (x : QCol C) :
    D.D (r.letterObj (allH x) (ext y)) = S.h C y x
  pressure {C : Type} [Fintype C] [Nonempty C] (c : C → Cfg G ι)
      {y} {I : Type} [Fintype I] {p : Pens I D.G.Cut} :
    p.Nonneg → (∀ i, S.Vis C y (p.tgt i)) → ∀ t,
      (D.D (r.letterObj c (ext y))).P p t =
        (S.h C y (probe U c)).P p t
  out {C : Type} [Fintype C] [Nonempty C] {y u} :
    S.Vis C y u → (r.letterPack (C := C) 0 (ext y)).Wit u
  wit {C A : Type} [Fintype C] [Nonempty C] [Fintype A] [Nonempty A]
      {a : A ↪ C} {y u} :
    (S.read a y).OK u → ∀ x : QCol A,
      (r.letterPack (allH ((QMat.select a).adj * x)) (ext y)).Wit u
  replay {C : Type} [Fintype C] [Nonempty C] (y) (x : QCol C) :
    Replay (S.Vis C y) (r.letterPack (C := C) 0 (ext y)).Wit
      (S.h C y x) (D.D (r.letterObj (allV x) (ext y)))

end C10.Slots
end OAI.NumberTheory.BSD.RADCOM
