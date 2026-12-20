module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.SpectrumKey
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Wash
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Nib

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory Gate Gems FQ Spectrum
open Flow (Test)

namespace Production.Panel
set_option synthInstance.maxSize 4096
variable {P : Production} {S R : P.Shape} (F : P.Panel S)
    {p : Nat.Primes} {A : P.Port p} {x : P.Ore R}
    (D : P.Trial A x F.Seats)

private abbrev line (f : R.Hom S) (i) := F.voiced x f i D.seat.1 D.seat.2

private abbrev spectro (i : (P.floor x).Ω) (d : F.Swab x) : P.L → P.K :=
  d D.seat.1 i D.seat.2 1

lemma wave_diff {f g h} (e : F.dye x h = F.dye x f - F.dye x g) :
    F.wave D h = F.wave D f - F.wave D g := by
  rw [eq_sub_iff_add_eq] at e ⊢
  have l : F.line D h + F.line D g = F.line D f := by
    funext i j; apply Subtype.ext
    exact congrFun (congrArg (F.spectro D i) e) j
  exact (blend_add _ D.hue (F.line D h) (F.line D g)).symm.trans
    (congrArg (D.c.P.blend D.hue) l)

lemma wave_nib {f g} {M : Matrix P.L P.L P.K}
    (e : F.dye x g = F.belt (fun _ => M) (F.dye x f)) :
    F.wave D g = A.nib M D.c (F.wave D f) :=
  blend_mul _ D.hue M (F.line D f) (F.line D g)
    (fun i => congrArg (F.spectro D i) e.symm)

end Production.Panel

end OAI.NumberTheory.EllipticRank.Casting
