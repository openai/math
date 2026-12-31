module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.SimultaneousDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Offer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Invoiced.Invoice

/-!
# Bid API

A toric marker family (actually arbitrary projectively liftable apples)
on the first machine: any positive shape, any positive width,
the root mate covers all bands, all pits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac


variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

def HasCones (D : ScorePair (Cut M W a F) L) : Prop :=
  ∀ (c : F.G) (I : Band) (P : Mark g), Over F P →
    ∀ (v : Vec g), 0 ≤ v → ∀ h, ∃ y, D.rel (cone M W a c I P v h) y

lemma HasCones.pit_cut {D : ScorePair (Cut M W a F) L} (d : HasCones D)
    (hp : Over F P) {v : Vec g} (hv : 0 ≤ v) :
    ∃ y, D.cut (pit M W a c I P v h) y := by
  obtain ⟨_,dy⟩ := d c I P hp v hv h
  exact ⟨_,_,_,dy,cone_gt_zero hv,rfl⟩

class BidAPI : Prop where
  bid {g : ℕ} {τ : PlaceTower} {M : Press g τ} {W : Width g} {a : Vec g}
    {B : Base} [B.R.Coherent] [B.R.Complete]
    (offer : M.Offer B) (full : M.Full) (invoice : M.Invoiced)
    (k : ℕ) (ha : Pos a) (hw : 0 < W.w) {r : ℝ} (hr : 0 < r) :
    ∃ X D, M.Return B k (axes a) W r X D ∧ HasCones D

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
