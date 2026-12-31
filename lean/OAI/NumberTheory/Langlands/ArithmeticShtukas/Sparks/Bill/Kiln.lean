module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks.Bill.Ashpan
public import OAI.Combinatorics.Langlands.GapSup
public import OAI.NumberTheory.Langlands.LengthRanked

/-! Gap comparisons at the rate of the positive marker. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks.Bill

open Combinatorics.Langlands

open Filter
open scoped Topology Ac

variable {I : Type} {U : UFrame I} {b : Bill U}

section
variable {L : I → Type} [∀ i, Lattice (L i)] [∀ i, Ranked (L i)]
variable {x y z : ∀ i, L i}

/-- Approximate inclusion. -/
def Fits (b : Bill U) (x y : ∀ i, L i) :=
  b.Cheap (fun i => gap (x i) (y i))

structure Close (b : Bill U) (x y : ∀ i, L i) : Prop where
  le : b.Fits x y
  ge : b.Fits y x

lemma fits (b : Bill U) (h : ∀ᶠ i in U.f, x i ≤ y i) : b.Fits x y :=
  b.zero.mono (h.mono fun _ a => gap_nonpos.mpr a)

lemma small (b : Bill U) (x) : b.Fits (L := L) x x :=
  b.fits (.of_forall fun _ => le_rfl)

lemma close (b : Bill U) (x) : b.Close (L := L) x x := ⟨b.small _, b.small _⟩

namespace Fits

lemma cost (h : b.Fits x y) : b.Cheap (fun i => gap (x i) (y i)) := h

lemma trans (h : b.Fits x y) (g : b.Fits y z) : b.Fits x z :=
  (h.cost.add g.cost).down fun _ => gap_triangle ..

lemma left (h : b.Fits y z) (e : ∀ i, x i ≤ y i) : b.Fits x z :=
  (b.fits (.of_forall e)).trans h

lemma right (h : b.Fits x y) (e : ∀ i, y i ≤ z i) : b.Fits x z :=
  h.trans (b.fits (.of_forall e))

lemma sup {w} (h : b.Fits x y) (g : b.Fits z w) :
    b.Fits (fun i => x i ⊔ z i) (fun i => y i ⊔ w i) :=
  (h.cost.add g.cost).down fun _ => gap_sup₂ ..

lemma inf {w} (h : b.Fits x y) (g : b.Fits z w) :
    b.Fits (fun i => x i ⊓ z i) (fun i => y i ⊓ w i) :=
  (h.cost.add g.cost).down fun _ => gap_inf₂ ..

lemma join (h : b.Fits x z) (g : b.Fits y z) : b.Fits (fun i => x i ⊔ y i) z :=
  (h.sup g).right fun _ => sup_le le_rfl le_rfl

lemma meet (h : b.Fits x y) (g : b.Fits x z) : b.Fits x (fun i => y i ⊓ z i) :=
  (h.inf g).left fun _ => le_inf le_rfl le_rfl

lemma reverse (h : b.Fits x y) (g : b.Match (fun i => rk (x i)) (fun i => rk (y i))) :
    b.Close x y :=
  ⟨h, (h.cost.add g.rev).down fun i => le_of_eq <| by
    rw [gap, gap, inf_comm]
    ring⟩

end Fits

lemma Close.symm (h : b.Close x y) : b.Close y x := ⟨h.ge, h.le⟩

lemma Close.trans (h : b.Close x y) (g : b.Close y z) : b.Close x z :=
  ⟨h.le.trans g.le, g.ge.trans h.ge⟩

lemma Close.score (h : b.Close x y) :
    b.Match (fun i => rk (x i)) (fun i => rk (y i)) :=
  ⟨h.le.cost.down fun _ => sub_rk_le_gap ..,
   h.ge.cost.down fun _ => sub_rk_le_gap ..⟩

lemma Close.sup {w} (h : b.Close x y) (g : b.Close z w) :
    b.Close (fun i => x i ⊔ z i) (fun i => y i ⊔ w i) :=
  ⟨h.le.sup g.le, h.ge.sup g.ge⟩

lemma Close.gaps {w} (h : b.Close x y) (g : b.Close z w) :
    b.Match (fun i => gap (x i) (z i)) (fun i => gap (y i) (w i)) := by
  simp only [gap_eq]
  exact (h.sup g).score.diff g.score

end

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable {X Y : ∀ i, C i}

lemma Fits.push {x y : ∀ i, Sb (X i)} (h : b.Fits x y) (f : ∀ i, Mor (X i) (Y i)) :
    b.Fits (fun i => (f i).push (x i)) (fun i => (f i).push (y i)) :=
  h.cost.down fun _ => Mor.gap_push ..

lemma Close.push {x y : ∀ i, Sb (X i)} (h : b.Close x y) (f : ∀ i, Mor (X i) (Y i)) :
    b.Close (fun i => (f i).push (x i)) (fun i => (f i).push (y i)) :=
  ⟨h.le.push f, h.ge.push f⟩


lemma Fits.pull {x y : ∀ i, Sb (Y i)} (h : b.Fits x y) (f : ∀ i, Mor (X i) (Y i)) :
    b.Fits (fun i => (f i).pull (x i)) (fun i => (f i).pull (y i)) :=
  h.cost.down fun _ => Mor.gap_pull ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks.Bill
