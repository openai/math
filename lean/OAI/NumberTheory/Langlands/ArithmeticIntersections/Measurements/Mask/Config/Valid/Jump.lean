module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Peak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Ladder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.LayersBuild

/-!
# Repeatable bids for strip upgrades
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical World Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L I J W : Type}
variable [Engine] [Nontrivial N] [Finite L] {D : Stage p N (.fixed L)}
variable {w v : World D} {a : Apt N} {B : ℝ}
variable {r : Config I J W} {hr : r.Valid}

namespace Config.Valid

variable {s : Bool} {X : FixedRaw p L} {F G : Plane → ℝ}

open Assembly.Model

lemma jumping (hr : r.Valid) (hf : r.Tariff s F) (hg : r.Tariff s G)
    (hx : w.Compact X) (hl : Layers a (w.el X) (r.band s) G) :
    w.Ladder (r.jump s F G) (fun v => Layers a (v.el X) (r.band s) F) where
  extend hv hu k := k.extend (hx.extend hv) hu
  run hv := by
    rw [Config.jump, ← hr.coe_wing]
    have hg' := hl.extend hx hv
    rw [← hr.coe_wing] at hg'
    refine (raise (hr.not_wing _) (hr.compact_wing _) ?_ hf.pw hg.pw hg').map
      (fun u hu k => ?_)
    · rw [hr.coe_wing]
      exact (hf.int.sub hg.int).pos_part
    · simpa only [el,Good.map_val hu ((hx.extend hv).live 0)] using k

lemma jumping_on (hr : r.Valid) (hf : r.Tariff s F) (hg : r.Tariff s G)
    (hx : w.Compact X) (ho : (D.model.cuts w 0 a).On (hr.wing s) (w.el X))
    (hl : Layers a (w.el X) (r.band s) G) :
    w.Ladder (r.jump s F G) (fun v => v.High a X F) where
  extend hv hu k := k.extend (hx.extend hv) hu
  run hv := ((hr.jumping hf hg hx hl).run hv).map fun u hu k => by
    rw [← hr.coe_wing] at k
    refine high_of_layers ?_ k
    rw [CellCuts.On, el, ← Good.map_val (hv.trans hu) (hx.live 0),
      ← Good.map_cuts, ho.proj_eq]

end Config.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
