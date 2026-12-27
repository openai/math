module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DiskTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.LegTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Finish

/-!
# Jet compatibility of the Laurent transport

On simultaneous jets the cleared transport identifies the two inverse jets
at legs below the frame frequencies.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.IsClear

open Common Hodge Disk P3
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : LocalRep p ι} {h : EdgeProfile p} {o : Dir}
    {B C : MIso ι ι (Mer p)} {i j l r : ℤ}
    {w : h.R} {T : Matrix ι ι h.R} {m : ℕ}
    {S : Type} [CommRing S] {f : h.R →+* S} {x y : BDRPlus p →+* S}

lemma jet (ht : X.IsClear h o B C w T)
    (hw : X.DRWeights 0 m) (hB : X.IsFrame i B) (hC : X.IsFrame j C)
    (hc : o.Covers h i j)
    (test : h.LegTest l r f x y) (hl : l < i) (hr : r < j)
    (v : DR (base p) X.V) :
    let u := x ∘ X.jet l B v
    let u' := y ∘ X.jet r C v
    T.map f *ᵥ o.src u u' = f w • o.dest u u' := by
  exact jet_proof ht hw hB hC hc test hl hr v

lemma jets (ht : X.IsClear h o B C w T)
    (hw : X.DRWeights 0 m) (hB : X.IsFrame i B) (hC : X.IsFrame j C)
    (hc : o.Covers h i j)
    (test : h.LegTest l r f x y) (hl : l < i) (hr : r < j)
    {κ : Type} (b : κ → DR (base p) X.V) :
    let U := (X.jets l B b).map x
    let U' := (X.jets r C b).map y
    T.map f * o.src U U' = f w • o.dest U U' := by
  dsimp only
  apply Matrix.ext_col
  intro k
  cases o <;> exact ht.jet hw hB hC hc test hl hr (b k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.IsClear
