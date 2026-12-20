module
public import OAI.NumberTheory.BSD.C10.Pair.API
public import OAI.NumberTheory.BSD.C10.Decouple.API
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.Query.Finite
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C09.Vol.SilkAPI
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
import OAI.NumberTheory.BSD.C10.Pair.Puzzle
import OAI.NumberTheory.BSD.C10.Pair.FromFusion
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-! Pair seed existence for any full section engine. -/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open C09 ShaFiniteness Stage Transport
open scoped ShaFiniteness.Stage.Transport.External

namespace Pair
open Attach

section
variable [DSL] (e : Engine) [e.Good]
variable (n : ℕ) {c : Cfg} (g : (base.pow two).cfg.Hom c)

private theorem tip_eval (b) :
    (tip2 e n b).eval g =
      (gate (half e.N n b) e c (Puzzle.peg (place.trans g.anc) b)).range := by
  rw [tip2, tip, Formula.eval_tr, Attach.eval]
  rfl

private theorem twins_eval (z : (wings e n).Cut) (i : Ind) :
    ((twins e n z).eval g).fin i =
      left ((wing e n true).fin i)
        ((gate (half e.N n false) e c (Puzzle.peg (place.trans g.anc) false)).fin i).range ⊓
      right ((wing e n false).fin i)
        ((gate (half e.N n true) e c (Puzzle.peg (place.trans g.anc) true)).fin i).range ⊓
      (⊤ : ((e.sec c).fin i).Cut) ⊗ₛ z.fin i := by
  rw [twins, ← External.Slot.iso_braid_comp_left, Formula.grow_comp, Formula.grow_iso,
    Formula.grow_left, Formula.grow_left, Formula.eval_inf, Formula.eval_inf, Formula.eval_map,
    Formula.eval_cyl, Formula.eval_cyl, Formula.eval_const, tip_eval, tip_eval]
  rfl
end

private theorem fusible [DSL] [SilkAPI] [ArenaAPI]
    {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full] :
    Fusible A.engine := by
  intro n
  obtain ⟨m⟩ := CovarianceLaws.model (static_ok two)
  let j : Bool ↪ m.q.cfg.A := place.trans m.view.hom.anc
  obtain ⟨z,hz,ap⟩ := Puzzle.bridges A n j
  choose k hk using fun i => Puzzle.solve A n i j (z i) (hz i)
  let edge : (wings A.engine n).Cut := ⟨z, _, rfl⟩
  let u : output A.engine n ≅ₓ wings A.engine n := ⟨k, _, Link.rel_mapIso ..⟩
  refine ⟨⟨.iso u, edge, UniformApprox.limit (X := wing A.engine n false)
    (Y := wing A.engine n true) A.engine.ultra.toLimit edge ap, m, ?_⟩⟩
  apply congrArg External.Cut.lim
  refine External.Cut.ext fun i => ?_
  rw [twins_eval, Formula.grow_iso, Formula.eval_map, eval_lump]
  exact (hk i).symm

end Pair

public theorem pairAPI [DSL] [QueryAPI] [FiniteQuery] [Decouple] [NoiseExistence]
    [SilkAPI] [ArenaAPI] : PairAPI where
  pairSeed A _ _ h := by
    have := FiniteQuery.queryable A
    exact Pair.from_fusion (Pair.fusible A) h

end OAI.NumberTheory.BSD.C10
