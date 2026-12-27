module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Tonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Prelude
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Build
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Masks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus.Palette
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Chime.Tuning
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Chime.Chorus


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial
open Chime

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}
variable {C' : Type*} [Category* C'] [Abelian C'] [Length C'] {Y : C'}
variable {I : Type} [Fintype I] {q : Quartet I}

namespace Net

theorem chimes_of_calibration [Length.Complete C] {G : Grid (End X)} {W : Weft G}
    {F : G.Frame (Fin 4)} {N : Net I Y}
    (cal : Calibrated W F) (frames : ℕ → G.Frame I)
    (along : ∀ n, (frames n).along q = F)
    (stamp : Focus.Stamp (LM I (End X)) (LM I (End Y)))
    (wr : ∀ e r a, stamp.Says (fun n => (W.net (frames n)).wr e r a) (N.wr e r a))
    (cut : ∀ s, stamp.Says (fun n => (W.net (frames n)).cut s) (N.cut s))
    (reach : ∀ m : LM (Fin 4) (End X), F.Supported m →
      ∃ y, stamp.Says (fun _ => onAxes q m) y) :
    N.Chimes q := by
  exact Reeds.chimes ⟨frames, along, stamp, wr, cut, reach⟩ cal

theorem coin_of_chimes {N : Net I X} {N' : Net I Y}
    (hc : N.Chimes q) (hX : 0 < len X)
    (len_eq : len Y = len X) (scale : N'.c = N.c)
    (graded : N'.Graded)
    (rank : ∀ (t : Term I) S, (N'.eval t).boxRank S S ≤ (N.eval t).boxRank S S) :
    ∃ (e : Edge (Fin 4)) (r s : ℝ), N'.Coincidence (e.map q) r s := by
  exact via_pairs hc hX len_eq scale graded rank

end Net

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
