module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.BoxViaPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated.ColorUnram
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import OAI.NumberTheory.Langlands.RootDiscrMono
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Places and sector lemmas used with colors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open _root_.NumberField

theorem botPlaces : BotPlaces where
  prime := p_botPrime
  valid h := by
    have g := h.good h.bot
    exact ⟨fun _ => (g.weight _).trans (bot_weight _),
      fun _ _ ne => g.coprime (botPrime_injective.ne ne), fun _ => g.spec _⟩
  rate x := by
    have : rootDiscr (⊥ : GField) = 1 := le_antisymm
      ((rootDiscr_mono LField.botEquiv.toRingHom).trans_eq rootDiscr_rat)
      (one_le_rootDiscr _)
    rw [Price.rate, this, Real.log_one, zero_div, zero_add]

theorem projKit : Seated.ProjKit where
  ep h := h.partOut_epic
  incidence h _ p _ _ _ _ _ k := by
    rw [← h.len_partOut p, Mor.push_sup, sup_of_le_right k, h.len_partOut p]
  detect {R _ v ι w} h {a b X} U t := by
    have := h.finite
    let := Fintype.ofFinite ι
    apply top_unique
    intro x _
    rw [← Mor.aid_apply x, ← h.api.sum_proj (v.isLocal_reduce ..), Mor.sum_apply]
    refine U.sum_mem (fun i _ => ?_)
    rw [← (h.sector i).api.out_in, Mor.seq_apply, ← Mor.mem_pull,
      ← (h.sector i).partOut_push, t]
    exact Sb.mem_top _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
