module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Symmetrize
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateLimit

/-!
# Seed with full permutation symmetry via the machine
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer
open Sheet Filter

public theorem seed [UPTheory] [PacketRF.Transport] : Seed where
  start := by
    intro W _ _ P _ E C K q H init
    have hq : Seed.Chorus q 1 K := ⟨zero_le_one, fun s => (init s).1, fun s => (init s).2⟩
    let G n := FPerm.supported (Finset.range n)
    choose d hd hf using fun n => Seed.symmetrize hq (G n)
    let U := hyperfilter ℕ
    have h : Admissible C U d (fun n => G n) := by
      refine ⟨hd, ?_, ?_⟩
      · intro σ
        obtain ⟨s,hs⟩ := σ.exists_on
        refine ((eventually_gt_atTop (s.sup id)).filter_mono (FreeUl.le_atTop U)).mono ?_
        exact fun n hn => hs.mono fun i hi =>
          Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hi) hn)
      · intro s r hr
        exact ⟨_, .of_forall fun n => (hf n s).priceBound (C.valid hr)⟩
    obtain ⟨M,l⟩ := H.simple U
    exact ⟨_, l.state_valid h, fun s => by
      rw [Machine.window_state]
      exact l.full (.of_forall fun n => hf n s)⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
