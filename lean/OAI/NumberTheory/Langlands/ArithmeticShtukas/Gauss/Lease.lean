module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal

/-!
# Licenses on films

Width-positive operations. Interface needed from display theory.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands

open Filter Topology BT
open LatticeModifications EN Lab
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}
variable {I J : Type} {U : Ultrafilter I} {V : Ultrafilter J}
section
variable {A B : Lab K} {d e : ℝ}


abbrev CineCut (R : KitRep K (FB C)) (I : Type) (A : Lab K) (d : ℝ) :=
  I → Sb (win d (R.wire A))

namespace CineCut

def still (I : Type) (S : Sb (win d (R.wire A))) : CineCut R I A d :=
  fun _ => S

def move (X : CineCut R I A d) (g : Gate A B) : CineCut R I B d :=
  fun i => ((win d).map (R.gate g).hom).push (X i)

def lower (X : CineCut R I A d) (h : d ≤ e) : CineCut R I A e :=
  fun i => (up _ h).push (X i)

def raise (X : CineCut R I A d) (h : d ≤ e) : CineCut R I A e :=
  fun i => (down _ h).pull (X i)

def box (X : CineCut R I A d) (Y : CineCut R I B d) : CineCut R I (A.prod B) d :=
  fun i => ((win d).map (R.tensIso A B).hom).push ((X i).tensor (Y i))

def pair (X : CineCut R I A d) (Y : CineCut R I B e) (hd : 0 < d) (he : 0 < e) :
    CineCut R I (A.prod B) (d+e) :=
  box (X.raise (le_add_of_nonneg_right he.le)) (Y.raise (le_add_of_nonneg_left hd.le))

def stale (X : CineCut R I A d) (B : Lab K) : CineCut R I (A.prod B) d :=
  X.box (still I ⊤)

def size (U : Ultrafilter I) (X : CineCut R I A d) : ℝ :=
  limUnder U (fun i => rk (X i))

def loss (U : Ultrafilter I) (X Y : CineCut R I A d) : ℝ :=
  limUnder U (fun i => gap (X i) (Y i))

def cost (U : Ultrafilter I) (X Y : CineCut R I A d) : ℝ :=
  loss U X Y + loss U Y X

end CineCut
end

structure Lease (R : KitRep K (FB C)) (U : Ultrafilter I) where
  Has {A d} : CineCut R I A d → Prop
  still {A d} (S : Sb (win d (R.wire A))) (hd : 0 < d) : Has (CineCut.still I S)
  closed {A d} {X : CineCut R I A d} (hd : 0 < d) :
    (∀ ε : ℝ, 0 < ε → ∃ Y, Has Y ∧ CineCut.cost U X Y ≤ ε) → Has X
  sup {A d} {X Y : CineCut R I A d} (hd : 0 < d) : Has X → Has Y → Has (X ⊔ Y)
  inf {A d} {X Y : CineCut R I A d} (hd : 0 < d) : Has X → Has Y → Has (X ⊓ Y)
  lower {A d e} {X : CineCut R I A d} (hd : 0 < d) (h : d ≤ e) : Has (X.lower h) ↔ Has X
  raise {A d e} {X : CineCut R I A d} (hd : 0 < d) (h : d ≤ e) : Has (X.raise h) ↔ Has X
  move {A B d} {X : CineCut R I A d} (hd : 0 < d) (g : Gate A B) : Has X → Has (X.move g)
  pair {A B d e} {X : CineCut R I A d} {Y : CineCut R I B e} (hd : 0 < d) (he : 0 < e) :
    Has X → Has Y → Has (X.pair Y hd he)
  erase {A d} {X : CineCut R I A d} (hd : 0 < d) :
    (∀ ε : ℝ, 0 < ε → ∃ B Y, Has Y ∧ CineCut.cost U (X.stale B) Y ≤ ε) → Has X

structure Lease.Screen (L : Lease R U) (V : Ultrafilter J) where
  sp {A d} : CineCut R I A d → CineCut R J A d → Prop
  source {A d} {X : CineCut R I A d} {Y} : sp X Y → L.Has X
  target {A d} {X : CineCut R I A d} (hd : 0 < d) : L.Has X → ∃ Y, sp X Y
  size {A d} {X : CineCut R I A d} {Y} (hd : 0 < d) :
    sp X Y → CineCut.size U X = CineCut.size V Y
  mono {A d} {X X' : CineCut R I A d} {Y Y'} (hd : 0 < d) :
    sp X Y → sp X' Y' → CineCut.loss U X X' = 0 → CineCut.loss V Y Y' = 0
  still {A d} (S : Sb (win d (R.wire A))) (hd : 0 < d) :
    sp (CineCut.still I S) (CineCut.still J S)
  lower {A d e} {X : CineCut R I A d} {Y} (hd : 0 < d) (h : d ≤ e) :
    sp X Y → sp (X.lower h) (Y.lower h)
  raise {A d e} {X : CineCut R I A d} {Y} (hd : 0 < d) (h : d ≤ e) :
    sp X Y → sp (X.raise h) (Y.raise h)
  move {A B d} {X : CineCut R I A d} {Y} (hd : 0 < d) (g : Gate A B) :
    sp X Y → sp (X.move g) (Y.move g)
  pair {A B d e} {X : CineCut R I A d} {Y : CineCut R I B e} {X' Y'}
      (hd : 0 < d) (he : 0 < e) :
    sp X X' → sp Y Y' → sp (X.pair Y hd he) (X'.pair Y' hd he)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
