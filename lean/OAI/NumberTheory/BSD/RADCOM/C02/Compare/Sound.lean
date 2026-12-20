module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Act
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Roll

/-!
# Soundness of trade via repeated protocols
-/

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk


public theorem tradeProof [WardAPI] [EconomicsAPI] [ProduceAPI] : TradeAPI where
  sound hA _ _ _ _ _ _ _ _ hs hu _ trade z hb hp v := by
    obtain ⟨k,hk,w⟩ := ProduceAPI.repeat_victory hs trade
    let : NeZero k := ⟨hk.ne'⟩
    rw [← Play.roll_eq] at w
    refine EconomicsAPI.close hA hs (by unfold runup; positivity)
      (by exact_mod_cast hk) w z hb ?_ v
    intro l v d
    rw [Play.tab_glance, Play.get_roll, cost_repeatBy, hp]
    simp [EReal.nsmul_eq_mul]
  duo_cost G ξ _ _ _ _ hs hk o d e l v j := by
    rw [← tab_stash, map_add, ← Play.glance_eq, Play.glance_duo, stash_stamp]
    exact (WardAPI.day G v j).double_price ξ o d e (factor_pos hs l) (cut_pos hk l)

end OAI.NumberTheory.BSD.RADCOM.CT
