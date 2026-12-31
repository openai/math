module

import OAI.NumberTheory.Langlands.Propagation

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Peg.Variance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Sail

/-!
# Projection bound by reading a sail

Given candidate cut r and projection j, sail-mail has two main properties.

* Each arm reading gives a ping («report») cut ≤ the washed r.
  In fact by `wind_read` this cut is exactly the kernel of
  the arrow in positive variance obtained by that reading.
* EP reading: after projection there is equality.
  Slot reading: after projection, lower bound the ping rank
  by comparing to the washed-r rank for a suitable rotated EP.
  This uses the scaling in normalizing slot readings as well as
  the rotation lemma for the rank of an *arrow*: here the
  projected raw mail.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

open scoped Ac

namespace Icarus.Peg

private theorem score {C : Ac} [Abel C] [Measured C] {X Y Z : C}
    (j : Mor X Y) (q : Mor Y Z) (w : ℝ) :
    (len C).sb (⊤ : Sb X) / w - (len C).sb (j.pull q.ker) / w =
      (len C).rk (j ≫ₐ q) / w := by
  rw [← Mor.ker_seq, Length.sb_top, ← (len C).ker_add_rk (j ≫ₐ q)]
  rw [add_div, add_sub_cancel_left]

open Place Display

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} [QLinear B.N]
variable {ℓ : Nat.Primes} {m : Actual B ℓ} {t : Timbral m}
variable (v : t.Valid) (n : RX.Mark ℓ) (c : Cabin)

local notation "D" => RX.seat t n c
local notation "R" => Slide.rig (t.slide n.a) c.V
local notation "Lo" => c.V.brew fun _ => m.A
local notation "Hi" => c.V.brew fun _ => t.V.brew fun _ => m.A

variable {X Y : B.N.op}

/-- Read out the range of a mail from the sign (graph),
not from the range in the active chamber. -/
abbrev ping (a : Arm t.slots n.a c.V) (p : Msg D X Y) :=
  (RX.glass t n c a).map bip.snd ((RX.wash v n c a).sp (flag D n.w p))

variable {p : Msg (RX.seat t n c) X Y}

theorem ping_ep (z) {q} (h : ((R).ep z).Rel n.w (pos D n.w p) q) :
    ping v n c (.ep z) p = RX.bead t n c (.ep z) (X := Y.unop) q.ker := by
  erw [ping, RX.wash_eq (X := (bip X Y).unop)]
  exact congrArg (RX.bead t n c (.ep z) (X := Y.unop)) (wind_read _ _ _ p h)

theorem ping_slot {K} (s : Shot t.slots n.a c.V K) {q}
    (h : ((R).slot s).Rel n.w (pos D n.w p) q) :
    ping v n c (.slot s) p = RX.bead t n c (.slot s) (X := Y.unop) q.ker := by
  erw [ping, RX.wash_eq (X := (bip X Y).unop)]
  exact congrArg (RX.bead t n c (.slot s) (X := Y.unop)) (wind_read _ _ _ p h)

def Win (r : (RX.shields D n.w).pred Y) (j : Mor Y X) (p : Msg D X Y) :=
  Sail (Lid := t.slide n.a) (U := c.V) (wind D n.w r) ((D).emb.map j.unop) (pos D n.w p)

variable {n c}
variable {r : (RX.shields (RX.seat t n c) n.w).pred Y} {j : Mor Y X}

theorem Win.ping_le (h : Win n c r j p) (a) : ping v n c a p ≤ (RX.wash v n c a).sp r := by
  erw [RX.wash_eq (X := Y.unop)]
  cases a with
  | ep z =>
    obtain ⟨q,hq⟩ := h.displayed z
    rw [ping_ep v n c z hq]
    exact (((R).ep z).mono h.le_ker).trans hq.le_ker
  | slot s =>
    obtain ⟨q,hq⟩ := ((v.valid n.a).receives_slot s).print h.displayed
    rw [ping_slot v n c s hq]
    exact (((R).slot s).mono h.le_ker).trans hq.le_ker

theorem Win.equal (h : Win n c r j p) (z) :
    (RX.glass t n c (.ep z)).map j ((RX.wash v n c (.ep z)).sp r) =
      (RX.glass t n c (.ep z)).map j (ping v n c (.ep z) p) := by
  obtain ⟨q,hq⟩ := h.displayed z
  erw [RX.wash_eq (X := Y.unop), ping_ep v n c z hq]
  have e := (h.ep hq).symm
  rw [Mor.ker_seq] at e
  exact congrArg (RX.bead t n c (.ep z) (X := X.unop)) e

/-- There exists an allowed EP at which the projected washed proposal
is no larger than the projected report. -/
theorem Win.bound (h : Win n c r j p) {a : Arm t.slots n.a c.V}
    (ha : n.Allows a) :
    ∃ z, n.Allows (Arm.ep (S := t.slots) (U := c.V) z) ∧
      rk ((RX.glass t n c (.ep z)).map j ((RX.wash v n c (.ep z)).sp r)) ≤
      rk ((RX.glass t n c a).map j (ping v n c a p)) := by
  cases a with
  | ep z =>
    refine ⟨z, ha, ?_⟩
    rw [h.equal v]
  | slot s =>
    let i := (D).emb.map j.unop
    obtain ⟨g,hg⟩ := rotate_rk (v.valid n.a) s (((D).A.W.eval n.w).map i ≫ₐ pos D n.w p)
    let z := n.a.rotate s.z g
    refine ⟨z, n.allows_ep _ _ (ha.orbit.mono (n.orbit_rotate s.z g)), ?_⟩
    obtain ⟨qs,hs⟩ := ((v.valid n.a).receives_slot s).print h.displayed
    obtain ⟨qz,hz⟩ := h.displayed z
    rw [h.equal v, ping_slot v n c s hs, ping_ep v n c z hz]
    refine (score (((Lo).W.eval n.w).map i) qz n.w).le.trans
      (le_trans ?_ (score (((Hi).W.eval n.w).map (s.F.map i)) qs (n.w * s.scale)).ge)
    rw [mul_comm, ← div_div]
    apply div_le_div_of_nonneg_right _ n.w.property.le
    exact hg ((((R).ep z).rel_map _ i).seq hz) ((((R).slot s).rel_map _ i).seq hs)

end Icarus.Peg

end OAI.NumberTheory.Langlands.ArithmeticShtukas
