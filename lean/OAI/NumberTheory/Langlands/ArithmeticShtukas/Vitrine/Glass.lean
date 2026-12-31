module

public import OAI.NumberTheory.Langlands.VitrineSpin
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Shine
public import OAI.NumberTheory.Langlands.Reamp
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost

/-!
# Coefficient glass of a year

Identifies an active armor-viewer's coefficient heart, arrows and
cuts, with the slot amplification on an explicit passive-base
porthole. Viewer already has `Backlit`: its heart consists exactly
of wire subquotients (see Recognition for a uniqueness criterion).
Physical slot dictionary in `VitrineSpin`.

* `Glass` over the passive wires, vectors of slots in a pack, actual
  amp.
* `stocks` and `represented`: viewer arrows in bank exactly arrows
  on explicit slots there; exactly viewed arrows of active bench
  there.
* `Inlet` records how a `Shine` (also: a leg lifting passive
  specialization to this active view) sits on this slot dictionary.
  This distinguishes physical meaning from just *some* coherent
  map with storage support. Its `emb` makes literal which physical
  porthole the passive step of Shine sees.

In rank years we take all wires; in wide years there can be many
more than come from the inputs to Shine.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac
open LatticeModifications

open WireSys Couture

variable {a : Armor} {v : a.View} {C : Ac.{0}} [Abel C] [Measured C]
    {F : AF a.B.N C} {p : Porthole F}

/-- The slot pane over a concrete porthole. `p` gives physical meaning
to each coefficient and passive tensor formula before spectator
slots. -/
structure Glass (v : a.View) (p : Porthole F) where
  book : ChartBook a.B.S
  pack : PackOn book a.B.N
  amp : p.sys.Amplifier pack (a.port v).sys
  full : amp.Full
  dances : amp.Dances (.id _) (a.ctrl v).storage

namespace Glass

variable (g : Glass v p) {X Y : a.B.N}

theorem rank (g : Glass v p) (X) : p.rank X = a.B.rank X := by
  rw [← p.mass_eq, g.amp.base.mass_eq, Porthole.mass_eq, a.rank]

theorem stocks (f : Mor ((a.eye v).eval X) ((a.eye v).eval Y))
    {b} (hb : a.B.S.Bank b) :
    (a.eye v).store.Supports b f ↔ ∃ i, g.book.loc i ≤ b ∧ ∃ c, g.amp.spin i c = f := by
  rw [← (a.socket v).fit.supports_graph_iff, (a.socket v).fit.ctrl.supports_graph_iff]
  exact g.dances.arrow_support_iff g.full hb _

theorem represented (f : Mor ((a.eye v).eval X) ((a.eye v).eval Y))
    {b} (hb : a.B.S.Bank b) :
    (∃ i, g.book.loc i ≤ b ∧ ∃ c, g.amp.spin i c = f) ↔
      ∃ h : a.B.Arr X Y, (a.eye v).map h = f ∧ a.B.s.Supports b h := by
  rw [← g.stocks f hb]
  exact ⟨(a.rich v).onto_bank hb, by rintro ⟨_,rfl,h⟩; exact (a.eye v).supports_map h⟩

/--
Physical disjointness even starting with **invariant** supports
which aren't banks. For instance, shrink given disjoint supports
of a collection of arrows to tiny ones; assign physical slots for
each arrow in turn, with the extra slots in any chosen bank and
avoiding all these tiny supports + all previously used slots,
summarized by obstacle `t`. Recall `B.loc i` is itself tiny.
Use a separate assignment for each occurrence, even if the
same arrow is repeated: two assignments of course present the same
physical arrow on the union (faithfulness and `spin_prefix`).
-/
theorem clear_obstacle {f : Mor ((a.eye v).eval X) ((a.eye v).eval Y)}
    {r} (hf : (a.eye v).store.Supports r f)
    {b} (hb : a.B.S.Bank b) {t} (ht : a.B.S.Tiny t) :
    ∃ i, g.book.loc i ≤ r ⊔ (b \ t) ∧ ∃ c, g.amp.spin i c = f :=
  (g.stocks f ((hb.sdiff ht).mono le_sup_right)).mp (hf.mono le_sup_left)

end Glass

variable {L : Ac.{0}} [Tensor L] {S : Store.{0}} {B : ChartBook S}
    {W : WireSys L} {z : TFun L a.B.N}
    {u : W.Spec ((a.port v).pull z).sys} {M : PackOn B L}

/-- The physical semantics of an entering `Shine`. -/
structure Inlet (g : Glass v p) (sh : Shine M u) where
  emb : sh.sys.Emb (p.pull z).sys
  onto {X} (x : (p.pull z).sys.pred X) : ∃ y, emb y = x
  slot : B.Morphism g.book sh.ρ
  changes : M.Transport g.pack slot z
  embeds {X} (x : sh.sys.pred X) : sh.amp.base x = g.amp.base (emb x)
  closes (i) {X} (x : sh.sys.pred (M.bat i ⊗ₒ X)) :
    sh.amp.close i x = g.amp.close (slot i)
      (p.sys.map (Amplifier.adapter changes i X).inv (emb x))

namespace Inlet

variable {g : Glass v p} {sh : Shine M u} (r : Inlet g sh) {X : L}

/-- Actual meaning in the porthole *before* any slots. -/
def reads : W.Spec (p.pull z).sys := r.emb.spec.comp sh.step

theorem reads_base (x : W.pred X) : u.sp x = g.amp.base (r.reads.sp x) :=
  (sh.path x).symm.trans (r.embeds _)

/-- The entire outgoing leg of a passive specialization, even when
not crystal, on *all* viewed source cuts. Applied with `A` the full
rank-dress amplification on these slots. -/
theorem leg {P Q : WireSys L} {A : P.Amplifier M Q} (h : A.Full)
    (e : P.Spec W) (i) (x : P.pred (M.bat i ⊗ₒ X)) :
    (h.liftSpec sh.amp (sh.step.comp e)).sp (A.close i x) =
      g.amp.close (r.slot i) (p.sys.map (Amplifier.adapter r.changes i X).inv
        (r.reads.sp (e.sp x))) :=
  (Amplifier.liftSpec_close ..).trans (r.closes _ _)

end Inlet

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
