module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge
public import OAI.NumberTheory.Langlands.PairSamples
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Picking a sensor signal out of Studio gauge data

If a seed arrow is read as a quotient, the zeroth recording sees precisely
the quotient kernel, and the target is pure here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open _root_.CategoryTheory DG LatticeModifications Pair
open scoped Ac

variable {ι : Type} {U : Studio ι} {L : Lab ι} {m : Seal.Mode} {K : Heart}
variable {g : U.Gauge L m K} (r : g.Ready)

local notation "X" => Scene.gen (U.stage L) m
local notation "C" => Lab.Venue.C (Scene.sec (U.stage L) m)

set_option backward.isDefEq.lazyProjDelta false

include r

private lemma purity (p) (J : (C).Obj) (Z : U.heart.C)
    (j : (g.atEye p).obj J ≅ g.ink.up.obj Z) :
    Above (g.Γ p) 0 J ∧ Below (g.Γ p) 0 J := by
  have t : DG.Exact (g.atEye p) :=
    g.look.exact.comp (U.test.atPacket _ p).exact
  let P := g.Y.metal.price
  have h : P.Ioc (-1/2) (-1/2 + 1) (g.ink.up.obj Z) :=
    (g.ink.lift Z).property
  have h : P.Ioc _ _ ((g.atEye p).obj J) :=
    ⟨P.high_iso h.1 j.symm, P.low_iso h.2 j.symm⟩
  exact ⟨((r.tails.zeroth.ge_pre t).mpr (P.high_ge h.1)).step_zero (by norm_num),
    ((r.tails.zeroth.low_pre t).mpr h.2).step_zero (by norm_num)⟩

theorem pickup (h : g.view.Exact) {x p} (hx : U.roll.live x p)
    {J : (C).Obj} (f : (X).obj x ⟶ J)
    (Z : Sb (U.roll.obj x p))
    (reads : ∃ j : (g.atEye p).obj J ≅ g.ink.up.obj Z.quot,
      (g.atEye p).map f ≫ j.hom = (r.step x p hx).hom ≫ g.ink.up.map Z.proj) :
    (Above (g.Γ p) 0 J ∧ Below (g.Γ p) 0 J) ∧
    ((g.Γ p).map f).ker = (r.snap x p hx).hom.pull (g.view.sub Z) := by
  obtain ⟨j,eq⟩ := reads
  refine ⟨purity r p J _ j, ?_⟩
  let t := (g.Y.H0.iso (acIso j)).trans (r.tails.settle.app (g.view Z.quot))
  have m : (g.Γ p).map f ≫ₐ t.hom =
      (r.snap x p hx).hom ≫ₐ g.view.map Z.proj := by
    -- as in Studio.Gauge.Ready
    have eq' : (g.atEye p).map f ≫ₐ j.hom =
        (r.step x p hx).hom ≫ₐ g.Y.rise.map (g.view.map Z.proj) := eq
    change g.Y.H0.map ((g.atEye p).map f) ≫ₐ g.Y.H0.map j.hom ≫ₐ _ = (_ ≫ₐ _) ≫ₐ _
    erw [← raₐ% AF.map_seq,eq',AF.map_seq,Mor.seq_assoc,Mor.seq_assoc]
    exact congrArg (g.Y.H0.map (r.step x p hx).hom ≫ₐ ·)
      (r.tails.settle.natural (g.view.map Z.proj))
  erw [← t.hom_monic.ker_seq ((g.Γ p).map f), m, Mor.ker_seq, ← h.sub_ker, Z.ker_proj]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
