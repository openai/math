module

public import OAI.NumberTheory.BSD.C07.Fridge.Chill
public import OAI.NumberTheory.BSD.C04.Packet.Ultra
public import OAI.NumberTheory.BSD.Central.Arith.Build
public import OAI.NumberTheory.BSD.Central.Arith.Pull
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.RF.UI
import OAI.NumberTheory.BSD.Central.Arith.Diag
import OAI.NumberTheory.BSD.Central.Arith.Trim
import OAI.NumberTheory.BSD.C04.Packet.Descend
import OAI.NumberTheory.BSD.C07.Fridge.Finite
import OAI.NumberTheory.BSD.C07.Fridge.Bridge
import OAI.NumberTheory.BSD.C04.Packet.MarkerUL
import OAI.NumberTheory.BSD.C03.Strong.Equivalence

/-!
# Freezing in a common extension

Finite thaws on demand in the starting system. Take a single
ultrahull of that system and trim. Packet systems limit and descend,
even the full mark; thus we can limit jars. The finite refrigerators
then give full refrigerators in that one extension.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07
open Trial RankCircuits.EC Filter

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.PacketSys.ULAPI]
  [_root_.OAI.NumberTheory.BSD.ArithSys.Pull] [_root_.OAI.NumberTheory.BSD.RFUI]
  [_root_.OAI.NumberTheory.BSD.SlotAPI] [_root_.OAI.NumberTheory.BSD.Horiz.PktAPI]

private theorem limit (E : Geo) {S T : ArithSys} {u : Ultrafilter ℕ}
    (P : ArithSys.Transport u (fun _ => S) T) :
    Cooling.Limit P.F T.trimExt.F E where
  lifts := by intro _ _ _ _ l m; exact l.surjective_map m
  jar X := by
    let h := RFUI.rfProps P.F (S.goodEnv E) (T.goodEnv E)
      (fun p => (P.place p).bare)
    -- Limit the marked system.
    obtain ⟨Y, ⟨l⟩⟩ := PacketSys.exists_ulink_of_valid h
      (fun n => (X n).pkt) (.of_forall fun n => (X n).good)
    have hy := l.valid P.data (.of_forall fun n => (X n).good)
    have rl := MarkerAct.rel_transport l.link (fun n => (X n).mark)
    have m := l.markValid P.linear.C rl (.of_forall fun n => (X n).valid)
    -- Descend.
    obtain ⟨Z, k, hz, lift⟩ := PacketSys.exists_descend T.trimExt hy
    obtain ⟨a, rk, valid⟩ := lift m
    -- Both links give a temperature bridge.
    exact ⟨⟨Z, a, hz, valid⟩, ⟨{
      diag x := {
        app v := ⟨_, (l.dlink (.diag x)).app v, (k.d (.diag x)).app v⟩
        arrow f := ⟨_, (l.dlink _).arrow f, (k.d _).arrow f⟩
      }
      pkt x b w i g r := ⟨_, l.pkt (.diag x) b w (.axis i) g r, k.pkt ..⟩
      wall q x y v := ⟨_, (h.dlink_relHom ..).mp
        (l.wall q (.diag x) (.diag y)) v, k.wall ..⟩
      mark i s x y v := ⟨_, (h.dlink_relHom ..).mp
        ((rl (s.pad (axisEmb i))).run (.diag x) (.diag y)) v, rk ..⟩
    }⟩⟩

variable [ArithSys.Build]

public theorem chill : Chill where
  build {S E} _ _ h fuel hn hp := by
    obtain ⟨K, hK, h⟩ := h
    obtain ⟨T, P, _⟩ := ArithSys.exists_limit (Filter.hyperfilter ℕ) (fun _ => S)
    refine ⟨T.trim, P.diagId.narrow, K, inferInstance, inferInstance, hK, ?_⟩
    intro fuel' link ι _
    have z (i) : Bridge P.F T.trimExt.F (fun _ => fuel i) (fuel' i) := by
      let l := T.trimExt.F.root (fuel' i)
      exact ⟨_, P.F.diagIdAccompanies.link (fun _ => AC.Map.Link.id _) (l.comp (link i)), l⟩
    let t : Tank S.A Index := ⟨Cooling.width, fuel, fun i => i.1.1.aq_pos, hn, hp⟩
    apply (limit E P).fridge (s := fun i => (t.r i)⁻¹) z Nat.hyperfilter_le_atTop
    intro I
    obtain ⟨X, v, m, mv⟩ := h (ι ⊕ I)
    exact Cooling.finite_ready t rfl ⟨X, m, v, mv⟩

end OAI.NumberTheory.BSD.C07
