module
public import OAI.NumberTheory.EllipticRank.Low.Performance

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

theorem maps_strut (x y M) (k : Descends (z.V x) (z.V y) (a.grid.strut M)) :
    ∃ k' : Descends (a.sheets.V x) (a.sheets.V y) (a.lineup.strut M),
      (a.gate x).Maps (a.gate y) k.hom k'.hom :=
  ⟨_,(a.pale x).maps (a.pale y) (a.lineup.strut M) k⟩

theorem crew : Crew a.kit.out := by
  let := a.pages
  exact {
    fly_mask_le := fun {s p m} hs hp hm U f =>
      (a.gem s p m).stable (a.performance.fly s p m m _)
        (fun W => z.fly_mask_le hs hp hm W f) U
    Y_off := fun h p m => a.gem_off h p m
    ht_v := fun x => a.b.beat_zero (a.cold_v x) (a.hit_v x) (z.ht_v x)
    vx_desc := fun {x y A} h =>
      let ⟨k,e⟩ := z.vx_desc (a.performance.pass h)
      ⟨_,(a.performance.vx x y A).eq
        ((a.pale x).maps (a.pale y) (a.engine.track A) k) e⟩
    vy₂_desc := fun {p x y A} hp h => by
      obtain ⟨k,e⟩ := z.vy₂_desc hp (a.performance.pass h)
      have m : (a.gateD x p).Maps (a.gateD y p) (z.vy₂ p x y A) (a.kit.out.vy₂ p x y A) :=
        a.performance.vy₂ p x y A
      rw [gateD_eq,gateD_eq] at m
      exact ⟨_,m.eq ((a.ruby x p).maps (a.ruby y p) (a.engine.track A) k) e⟩
  }

theorem pass_pages : Pages a.kit.out :=
  letI := a.pages
  a.performance.pages a.crew

theorem ht_MM (s x y A) :
    (a.kit.out.height (a.kit.out.MM s x y A)).val ≤ₐ[r.L.v]
      (z.height (z.MM s x y A) / z.unit).val := by
  have m := ((a.performance.ev s x).prod (a.performance.ev s y)).preimage
    (a.performance.br s A).graph
  have eq : (a.performance.V x).prod (a.performance.V y) = _ :=
    (a.pale x).gate_prod (a.pale y)
  rw [eq] at m
  have k := (Lamp.Lit.test _).mp m
  exact a.b.beat ⟨k.has,a.funds.mm s x y A⟩ k

end Ask
