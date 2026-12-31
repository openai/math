module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Bias.Seam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Packed
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip

/-!
# Wiring in any equipped warehouse. Slots literally finite positions (`Slots`).
Foundry ribbon = pure P1 coherent ribbon times a coherent
book of rank-one neutral pads, which can even be viewed as
slots in any bank.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac
open LatticeModifications

open ArithmeticIntersections Arith Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

theorem fuel_calibrant (q : Fuel) : Bias.Calibrant q.ribbon where
  pos := q.ribbon_pos
  unit := Finset.prod_empty
  join c := by rw [← c.eq]; exact Finset.prod_union c.disj

variable [HaveSun]
variable (W : Warehouse S)
variable [W.Equipped]

abbrev BiasJoint (i : Bias W.B.R) :=
  i.Joint (W.bg.fuel S).ribbon W.foundry.ribbon

theorem biasJoint (i : Bias W.B.R) : Nonempty (BiasJoint W i) :=
  i.joint _ _ W.foundryReady.ribbon (fuel_calibrant _) (by
    intro w
    rw [← W.foundryReady.calibration, W.rank_eq])

theorem slot_pads {i} (q : BiasJoint W i) {b} (hb : W.store.Bank b) :
    ∃ (d : SocketList W.book Sigil)
      (iso : ∀ w, IsoA ((d.glued W.M).v w) (q.book.v w)),
      (∀ w, W.book.loc (d.idx w) ≤ b) ∧
      ∀ w, Book.IsHom w (d.glued W.M) q.book (fun A => (iso A).hom) :=
  packed W.M W.rich hb q.book q.strong (by rw [W.rank_eq]; exact fun _ => q.rank _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
