module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse.Parade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Film.Transom
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Shutter

/-!
# Paid exhibition at an Actual podium

Given a fitting/full stage (credentials independently), for *any*
back, negative literal slot semantics. In particular the Glass is
on precisely the podium speaker port (Watch), and the positive
gate-pair ticket means physical negative cut interpreted in the
active viewer.

Use also the width-change criterion `Film.transom`, with Scalars
here. Thus, e.g., a broadening of a reading of a slot cut will give,
after pulling along reduce, precisely the reading of its physical
pullback.

These equations apply to a Glass at **any** exhibited route, with
the entering Shine amp semantics via `LampHouse.inlet`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac
open LatticeModifications

open scoped WindowOp
open Low LatticeModifications.Place

variable [Wires.ExtensionKit.{0,0}]
    {B : Backdrop} [QLinear B.N]
    {a : Podium B} (D : Dock a.A a.R.F)
    (fit : D.Fits a.R.door) (full : a.R.Full) (b : a.R.Back)

attribute [local instance] Podium.minusQ

/-- Pair stage back with a dock. -/
def house : LampHouse D where
  door := b.minus.door
  pair hd _ p := (b.pair hd p _).mpr (by
    have h := (full hd p).pair
    rw [fit hd h]
    exact h)

namespace House

variable (V : D.Burst) (c d : Width) {X : a.armor.B.N}

/-- Film specifically on the speaker gear. -/
abbrev showFilm : Film a.A.op (a.speaker b) :=
  (house D fit full b).film V

local notation "m" => showFilm D fit full b V
local notation "A" => a.A.op

theorem ticket (p : Sb (win d (a.speaker b X))) :
    (a.pay b c d).showCut p = ((m).amp d).base p := by
  erw [(house D fit full b).film_base]
  rfl

theorem gate_pair_iff (p : Sb (win d (a.speaker b X))) (q : Sb ((A).center.W.eval d X)) :
    (a.gate b).Pair d.property p q ↔
      q = ((A).widen d).sb (((m).amp d).base p) := by
  erw [(house D fit full b).film_base]
  have h : (a.gate b).Pair d.property p ((a.gate b).cut d.property p) :=
    ((house D fit full b).on d.property p).pair
  have he : ((A).widen d).sb (((house D fit full b).bulb d) p) =
      (a.gate b).cut d.property p := (house D fit full b).widen d p
  rw [he]
  exact ⟨fun h => h.cut.symm, fun e => e.symm ▸ h⟩

theorem paid_scalar (s : ℝ) (i) :
    ((m).amp d).spin i (X := X) (Y := X) (tau s _) =
      ((a.pay b c d).alpha s).app (((A).armor.eye d).eval X) :=
  (house D fit full b).spin_scalar V d s i X

theorem depth : (m).Scalars :=
  fun d s i _ => paid_scalar D fit full b V d d s i

theorem slot_length (i)
    (p : Sb (win d (a.speaker b ((m).pack.bat i ⊗ₒ X)))) :
    (len _).sb (((m).amp d).close i p) = (len _).sb p / d := by
  have e := ((m).amp d).rk_close (X := X) i p
  change (len _).sb (((m).amp d).close i p) / ((A).armor.port d).W = _ at e
  rw [Armor.w, div_one] at e
  exact e

end House

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
