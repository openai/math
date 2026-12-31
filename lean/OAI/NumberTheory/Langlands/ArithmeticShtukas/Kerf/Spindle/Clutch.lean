module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Press
public import OAI.NumberTheory.Langlands.TriCat.Cuff

/-!
# The clutch

Intermediate goal running a press. A pair of widths h≤w:
positive annual plates resize on the row, forming the square
already in Y(w). The back gesture marks plates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}


namespace Spindle

open Bench Thread TriCat

variable [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

abbrev shortX (h w : Win) : (d.X w).Obj :=
  (d.widenX h w).h.obj (d.seedX h)

variable {d} {w : Win}

namespace Reel

variable (l : d.Reel w)

abbrev T : (d.X w).triCat ⥤ (d.Y w).triCat := l.s.tgt.h

abbrev plate {a : d.wr} (f : Arr a d.box) (hf : Supported d.r f) :
    d.sk w a ⟶ l.target :=
  d.skim w _ _ f hf ≫ l.bolt

end Reel

variable (d)

structure Clutch (l : d.Stock) (h w : Win) where
  le : h ≤ w
  q : d.seedX w ⟶ d.shortX h w
  m : d.seedX w ⟶ d.seedX w
  θ : (l w).T.obj (d.shortX h w) ≅ (d.widenY h w).h.obj (l h).target
  cuffed : ∃ p, CuffPair (C := (d.X w).triCat) p q m
  square (a : d.wr) (f : Arr a d.box) (hf : Supported d.r f) :
    ∃ s, Cuffed (C := (d.Y w).triCat) s ∧
      (l w).plate f hf ≫ (l w).T.map q ≫ θ.hom =
        s ≫ (d.widenY h w).h.map ((l h).plate f hf)
  reverse (a : d.wr) (f : Arr a d.box) (hf : Supported d.r f) :
    ∃ n hn g hg, Stamp d.R d.U n ((w : ℝ) - h) ∧
      (l w).plate f hf ≫ (l w).T.map m =
        d.skim w a a n hn ≫ (l w).plate g hg
  shows : (d.widenY h w).Shows (d.price h) (d.price w) ((h : ℝ) / w)

def Runs (l : d.Stock) : Prop :=
  ∀ h w, h ≤ w → Nonempty (d.Clutch l h w)

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
