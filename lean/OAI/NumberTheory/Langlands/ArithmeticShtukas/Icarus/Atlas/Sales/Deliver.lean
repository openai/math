module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Peg.Buoy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Horizon

/-!
# Delivering sail-mail

Work at each D year. First in absence of a carrier: sail for **any**
supported candidate (negative active predicate), for the given
projection. It only depends on the coefficient of the mail at the width,
is preserved through cabin changes, and implies we'll pass the ink test.

Now specialize to the carrier-pick candidate from the Icarus file.
Redeem so the produced mail has actual ambient claim backup, without changing
the coefficient at the width. This preserves both money and ink.
For cabin changes the roof must travel (the transported proposal already
does, by Cargo assumptions).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

open scoped Ac
namespace Icarus.Atlas.Sales
open Place Display Carrier Peg

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V}
variable {n : x.Fleet} {k : x.Voyages} {i : I} {s : x.Store i}
variable {c c' : Cabin} {j : J}

local notation "Pod" => x.t.here (x.host c j)

section

variable {X Y : B.N.op} {r : (x.active c j).pred Y} {g : Mor Y X}
    {p : (x.actor c j).Msg X Y}

def Floats (r : (x.active c j).pred Y) (g : Mor Y X)
    (p : (x.actor c j).Msg X Y) :=
  Sail (Lid := x.t.slide (x.band j)) (U := c.V)
    (wind Pod (x.weight j) r) ((Pod).emb.map g.unop) (pos Pod (x.weight j) p)

theorem Floats.win (h : Floats r g p) (e) :
    Win (x.mark e j) c (t := x.t) r g p := h

theorem Floats.range (h : Floats r g p) :
    (x.actor c j).range (x.weight j) p ≤ r :=
  (wind_le Pod (x.weight j) r _).mp
    (h.le_ker.trans (wind_range Pod (x.weight j) p).symm.le)

theorem Floats.ok (h : Floats r g p) : (x.dye c j).ok p := by
  intro z
  have k := (Cloud.Spree.op_print_op_iff
    (((x.valid.valid (x.band j)).holds c.V).ep_scalar z)).mpr (h.displayed z)
  exact k

theorem Floats.congr (h : Floats r g p) {q : (x.actor c j).Msg X Y}
    (e : ((x.actor c j).eye (x.weight j)).map q =
      ((x.actor c j).eye (x.weight j)).map p) :
    Floats r g q := by
  rw [Floats, pos_congr Pod _ e]
  exact h

theorem float (ports : x.Ports) (safe : safe (x.actor c j) (x.weight j) r) (g : Mor Y X) :
    ∃ p, Floats r g p ∧ bank (x.actor c j) p := by
  obtain ⟨q,sq,hq⟩ := sail (U := c.V) (x.valid.valid (x.band j)) (ports.sep j)
    (ports.staffed c j).seeds (wind_supports Pod _ _ safe) ((Pod).emb.map g.unop)
  refine ⟨rev Pod q, ?_, rev_bank Pod q sq⟩
  erw [Floats, pos_rev]
  exact hq

variable {ρ : c'.Reindex c}

theorem Floats.move (h : Floats r g p)
    {r' : (x.active c' j).pred Y} {q : (x.actor c' j).Msg X Y}
    (he : x.MovesCut ρ j r r') (hq : x.MovesMail ρ j p q) :
    Floats r' g q := by
  change (x.pull ρ j).arr (pos Pod _ p) = pos (x.t.here (x.host c' j)) _ q at hq
  change (x.pull ρ j).sub (wind Pod _ r) = wind (x.t.here (x.host c' j)) _ r' at he
  erw [Floats, ← he, ← hq]
  exact h.incl (x.valid.valid (x.band j)) ρ

theorem shift_inf {a b : (x.active c j).pred Y}
    {a' b' : (x.active c' j).pred Y} (ha : x.MovesCut ρ j a a')
    (hb : x.MovesCut ρ j b b') :
    x.MovesCut ρ j (a ⊓ b) (a' ⊓ b') :=
  (congrArg ((x.pull ρ j).sub) (wind_inf Pod (x.weight j) a b)).trans <|
  ((x.pull ρ j).sub_sup _ _).trans <|
  (congrArg₂ (· ⊔ ·) ha hb).trans
    (wind_inf (x.t.here (x.host c' j)) (x.weight j) a' b').symm

end

open _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Order

section

variable (o : Order n s)

/-- Proposed reply in the staging chest, prior to projection. -/
abbrev cargo (c) (j) : (x.active c j).pred o.box :=
  s.lift (o.src.send (x.now i) o.f) c j

variable {o}

abbrev proposal (d : o.Posts c j) : (x.active c j).pred o.box :=
  Carrier.pick (x := x.actor c j) (x.weight j) d (cargo o c j)

abbrev Winds (d : o.Posts c j) (p : o.Mail c j) :=
  Floats (proposal d) bip.fst p

theorem deliver (ports : x.Ports) (opened : Open k n s) (money : bank (x.old.actor i) o.f.arr)
    (d : o.Posts c j) :
    ∃ p, Winds d p ∧ Ready d p := by
  have safe : safe (x.actor c j) (x.weight j) (proposal d) :=
    d.pick_safe _ (opened.safe _ (o.src.send_safe _ _ money) c j)
  obtain ⟨p,hp,bp⟩ := float ports safe bip.fst
  have h' := hp.congr (d.redeem_seen _ (hp.range.trans inf_le_right))
  exact ⟨_, h', d.redeem_backed p, h'.ok, d.redeem_bank bp⟩

theorem shift (opened : Open k n s) {ρ : c'.Reindex c}
    {d : o.Posts c j} {d' : o.Posts c' j} {p} {p'}
    (he : x.MovesCut ρ j (roofAt d) (roofAt d'))
    (hp : x.MovesMail ρ j p p') (h : Winds d p) :
    Winds d' p' :=
  h.move (shift_inf (opened.rebase _ ρ j) he) hp

end

end Icarus.Atlas.Sales

end OAI.NumberTheory.Langlands.ArithmeticShtukas
