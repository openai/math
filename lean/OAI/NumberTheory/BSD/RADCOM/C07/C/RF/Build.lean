module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Descend
import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Carry
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Assembling RF reset laws

The coupon laws at a generic vertex lift from those on the neutral
ballot via the wire.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Rot
open Sheet Pen Filter

section
open Wires

variable [Laws] {T : Tower} [T.Laws] {r : Recipe}
  {W : Coh} [W.Here] [W.Linear KB] {P : GoodSet} [W.RRegular P]
  {U : W.N.Ob} {l : Filter (Reset T r U)} {Y : Tests T W.G}
  (t : Wires W P) (h : Rebase W.νη Y r U l)
include h

private theorem coupon (hy : Y.Valid)
    {v : Voter T (W.R P) r} {c : Coupon T W.G} {a}
    (hv : v.Valid) (hc : c.Valid (W.gv P a) v) :
    ∀ᶠ R in l,
      (c.spect (W.νη.ob U)).Accepts Y r.x
        (((t.descend R).act v).push (W.gv P a))
        (c.finalPrice (W.gv P a) Y v) := by
  have p : c.Route v (ballot v a) (W.gv P a) W.νη (t.wire v a) :=
    ⟨hv, ballot_valid hv a, hc, t.wire_across hv a, fun d _ => t.wire_iso v a d⟩
  filter_upwards [t.aligned h hv, t.fine h hv, h.fine p.tgt,
    h.coupon p.tgt p.valid] with R ha hf hg hc
  exact p.spect_accepts hy (hf.pushT _) rfl rfl
    (hg.pushT W.νη) (R.supp _) (R.dom _)
    ((t.vote_after R v a).of_eqOn (t.descend_vote R v ha a) (.refl ..))
    ⟨hc.1, hc.2⟩

private theorem series (hy : Y.Valid) :
    Series Y r U (l.map t.descend) where
  rank := by rw [← W.νη.rk_ob (by wt), h.rank]
  neBot := h.neBot.map _
  all ha := eventually_map.mpr (h.simultaneous fun i => eventually_map.mp (ha i))
  fine hv := eventually_map.mpr (t.fine h hv)
  natural hv hw hf := eventually_map.mpr (t.natural h hv hw hf)
  coupon hv hc := eventually_map.mpr <| (coupon t h hy hv hc).mono fun _ g =>
    ⟨g.flat, g.price⟩

end

public theorem rfRotation [Pen.Laws] [SlotTheory] : RTheory where
  build {T} _ {W} _ _ _ hy hu P _ r := by
    obtain ⟨t⟩ := wires W P
    obtain ⟨_, _, h⟩ := hu r
    exact ⟨_, _, series t h hy⟩

end OAI.NumberTheory.BSD.RADCOM.Rot
