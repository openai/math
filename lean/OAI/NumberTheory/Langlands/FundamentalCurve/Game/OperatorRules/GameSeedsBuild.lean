module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GameSeeds
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model.Coin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules.GameBench
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.ProjectorsBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Lab.MaskPlace
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Bench.Feather.BenchPacks
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Bench.BenchDetect

/-!
# Clock supply for the game
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
open Shadow Forms TimeGroup Filter Topology

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {g : Game G k} {s : Scores A g.R} (h : g.OperatorRules s) [s.Play g.model]
  {c : Context G.Z}

open Pairing CategoryTheory

local notation "OneCtx" => Context.free G.Z 1

include h in
private theorem fresh_mask {i p} (hp : Projectors g.model s i p)
    (D : Set g.pool.I) (hd : D.Countable) :
    ∃ j ∉ D, ∃ m, (g.stage OneCtx).Light id (fun _ => s) m j := by
  refine (h.lab OneCtx).place i (fun S _ => p S) (fun S => ?_) (fun S T => ?_)
    (fun _ => hp) D hd
  · let l : (Context.free G.Z 1).Label := Context.coord _ (0 : Fin 1)
    have he : (fun _ => p S) = (fun x => s.tr (l.eval x) (p S)) :=
      funext fun _ => (s.tr_clear _ (hp.clear S)).symm
    rw [he]
    exact h.unary l (hp.mem S) (hp.clear S).strict
  · exact funext fun _ => show p S * p T = p T * p S by rw [← hp.inf, ← hp.inf, inf_comm]

private theorem map_light {d : Context G.Z} {m i}
    (hm : (g.stage d).Light id (fun _ => s) m i)
    (u : c ⟶ d) (r : g.Plan u) :
    (g.stage c).Light id (fun _ => s) (m.map (g.map r).toRingHom) (r i) := by
  refine ⟨fun S => ?_, fun x S => ?_, fun x S => ?_⟩
  · have hmem := (g.subst u).map_mem (hm.mem S) r
    rw [Finset.map_singleton] at hmem
    exact hmem
  · change s.Clear (g.read x (g.map r (m S)))
    rw [g.read_map]
    exact (s.pres_move _).clear (hm.clear _ S)
  · change s.rank (g.read x (g.map r (m S))) ≤ _
    rw [g.read_map, (s.pres_move _).rank, mul_one]
    exact hm.rank _ S

include h

theorem seeds
    (hc : g.model.CompleteWord s) (hs : g.model.SliceBound s)
    (hcoin : g.model.HasCoin s) (hm : g.model.Reshuffle s) :
    g.Seeds s := by
  obtain ⟨i,p,hp⟩ := exists_projectors g.model s hcoin hm hc
  intro r hcop
  obtain ⟨D,hd,hseed⟩ := (h.lab OneCtx).bench.seed
    (fun a u v => h.affordable hc (((h.cap_height a).add (h.cap_height u)).add
      (h.cap_height v))) r hcop
  obtain ⟨j,hj,m,hlight⟩ := h.fresh_mask hp D hd
  obtain ⟨C, he, he', he''⟩ := hseed j hj m ((h.lab OneCtx).feather (fun _ => hs) hlight)
  subst m
  subst j
  refine ⟨C,he,?_⟩
  intro c u t I hi f w hf hw hu
  obtain ⟨b,hb,hb'⟩ := h.cap_uniform hw hu
  exact ((h.lab c).feather (fun _ => hs) (map_light hlight u t)).packs hi
    (h.affordable hc hb) f w hf hw hb'

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
