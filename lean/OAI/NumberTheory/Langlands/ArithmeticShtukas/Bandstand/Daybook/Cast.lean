module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook.Ringing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook.ReelUp
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Payback
import OAI.NumberTheory.Langlands.Score2.NormalLaw.Doubles
import OAI.NumberTheory.Langlands.SectorAPI

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun]
variable {B : Base} [B.Valid]
variable {T : Tower B} [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R}
variable {g : Config F} {S : Finset Nat.Primes}
open EN Pulse Compression _root_.Filter Spool
variable {J κ : Type} [Fintype J] [Fintype κ] {M : Lab finiteKit}
variable {D : BandData g.setup.Main κ J g.split}
variable {z : Msg g.setup.Main Unit M} {w : PosReal}
variable (d : Daybook T f g S D z w)
variable [DecidableEq J]

omit [HaveSun] in
private lemma coprime_posts {E : GField} :
    Pairwise (fun i j : Cell E => (posts B i).Coprime (posts B j)) := by
  rintro ⟨p,v,h⟩ ⟨q,w,g⟩ ne
  apply B.coprime_fin
  dsimp
  rintro rfl
  have : p = q := h.symm.trans g
  cases this
  exact ne rfl

theorem cast [B.R.Excess] [DeviationAPI] [SpCylAPI] [f.lift.Sound]
    (tr : Traction T g S)
    (h : d.Ringing) : d.Dice := by
  intro t r hr
  have n (a) : (d.still t a).NormalLaw := (d.froth t a).gauss
  refine dial_of_repayment (coprime_posts (E := g.split)) (u := (T.levelLock S).ambient)
    (amp := amp) (Real.tendsto_exp_atTop.comp tendsto_comap) ?_ (fun a => (n a).balance hr) ?_
  · exact (n 1).top
  intro j δ hd
  obtain ⟨c,C,hc⟩ := h j t δ r hd hr
  exact ⟨_,C,tr c,fun s => ⟨hc _ rfl s, hc _ (abs_neg _) s⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook
