module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.Warp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Tender.Tender
public import OAI.NumberTheory.Langlands.LatticeModifications.Covers
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TellerRetake
import OAI.NumberTheory.Langlands.DoorPay

/-!
# Transporting tender along dyed ribbons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac

open Coat Cloud PIT Supply
variable [Wires.ExtensionKit.{0,0}]

namespace Courier
variable (q : Courier) (w : Height)

abbrev before : Tender := ⟨q.D.B,q.R,_,q.eye w⟩
abbrev after : Tender := ⟨q.D'.B,q.R',_,q.eye' w⟩

def wetSlip (u : (q.before w).slip) : (q.after w).slip :=
  ⟨u.root,u.rest,q.wetCoin u.rest u.fee⟩

lemma wet_valid {u : (q.before w).slip} {A} (m : u.Valid A) : (q.wetSlip w u).Valid A :=
  ⟨m.principal,m.rest,q.wet_mint _ _ m.mint⟩

variable {w}
variable (l : (q.before w).Label) (r : (q.after w).Label)
variable {T : Tokens}
variable (h : ∀ A, A ⊆ T → A.Plain → (q.row A).dye w (l A) = r A)
include h

lemma wet_signed (A) (s : A ⊆ T) {u : (q.before w).slip} (m : u.Valid A) :
    (q.row A).dye w (((q.before w).fare l).signed () A u) =
      ((q.after w).fare r).signed () A (q.wetSlip w u) :=
  q.dye_signed w u.root u.rest A u.fee _ _ (h _ (m.principal.subset.trans s) m.principal.plain)

lemma wet_atom (t : Atom q.N Grade) (s : Housed T t.g)
    {u : (q.before w).slip} (m : u.Valid (word t)) :
    (q.part t).dye w (((q.before w).fare l).atom () t u) =
      ((q.after w).fare r).atom () ((q.atom t).right ()) (q.wetSlip w u) := by
  unfold Plate.atom
  rw [Lamp.wr_eq_fitted _ (q.D.socket w).fit (q.D.rich w),
    Lamp.wr_eq_fitted _ (q.D'.socket w).fit (q.D'.rich w)]
  have k := q.dye_atom w t (word t) _ _ (q.wet_signed l r h (word t)
    (Reprint.housed_word (M := (q.before w).m) (i := ()) (t := t) s) m)
  exact k

lemma wet_due (p : q.PP) (s : p.Housed T) (c) (m : (q.before w).Due l p c) :
    (q.after w).Due r (q.pkt p) ((q.spool p).dye w c) := by
  obtain ⟨u,m,rfl⟩ := m
  refine ⟨fun i => q.wetSlip w (u i),fun i => q.wet_valid w (m i),?_⟩
  exact q.dye_packet w p _ _ fun i => q.wet_atom l r h (p.term i) (s i) (m i)

end Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
