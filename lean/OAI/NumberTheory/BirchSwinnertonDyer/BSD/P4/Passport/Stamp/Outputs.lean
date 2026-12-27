module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp.Inputs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Fly

/-! # Stamped single-edge protocol -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp

open Columns Interp Common P2 Filter
open scoped Topology

variable {ι : Shape}

/-- Sector labels for one edge. -/
abbrev Roll (S : Span) (F : Height ι) (t : Trial) :=
  LocallyConstant ArchSector (Seal S F t)

/-- Stamping device. Produces unitriangular travel matrices, preserving
intertwining laws between the reference and sector labels. A local Seal yields
a local echo. Clear seals yield joint cost control. -/
structure Anvil (R : Realization) [R.World] (F : Height ι) where
  ink {S t} (M : Manual S F t) (m : ℕ+) (h : (m : ℕ) ∣ t.N) :
    Matrix ι ι (Op (R.sWire t.x))
  print {S t} (s : Roll S F t) : Matrix ι ι (Notes R t)
  ink_unitri {S t} (M : Manual S F t) (m h) :
    F.Unitri (ink M m h)
  print_unitri {S t} (s : Roll S F t) : F.Unitri (print s)
  files {S t} (s : Roll S F t) (y : PlaceOver arch)
    (M : Manual S F t) (m h H H') (hi : (s (sector y)).Inks M m h H H') :
    H.map (dye _ m) * Matrix.of (fun i j => drip m (print s i j y)) =
      (ink M m h).map (drip m) * H'.map (dye _ m)
  ink_paid {S t C B} (M : Manual S F t) (hc : Charged S.s C B) (m h i j) :
    (ink M m h i j).Admits (t.β (5*C) ((5:ℝ) • B) m)
  print_paid {S t C B} (s : Roll S F t) (hc : Charged S.s C B) (i j) :
    Paid (t.α (5*C)) (print s i j)
  echo {S t C B} (s : Roll S F t) (hc : Charged S.s C B)
    (y : PlaceOver arch) (hl : (s (sector y)).Local (sector y)) (i j) :
    Hush y (t.α (5*C)) ((print s - 1) i j)
  print_trade {I : Type} {b} {t : I → Trial} {S : I → Span} {C B}
    (s : ∀ i, Roll (S i) F (t i)) (hC : 1 ≤ C)
    (ht : Budgeted b t) (hc : ∀ i, Charged (S i).s C B)
    (hs : ∀ i γ, (s i γ).Clear C γ) (a k : I → ι) :
    Proxy.Trade b (fun i => (t i).α (5*C)) (fun i => print (s i) (a i) (k i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp
