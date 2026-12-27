module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Songbird

/-!
# Archimedean comparison input for the arithmetic torsion theorem
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open Filter Depth P3 Vol

abbrev foldedCenter (B : Basin) (Y : Primary) (w : Speed)
    (S : Finset Nat.Primes) (hs : Guarded S) (hy : Entry S Y) :=
  Fold.terminal ((OpenPort.analytic B S hs).obj ⟨Y,hy⟩) w 0

open _root_.CategoryTheory CategoryTheory

namespace Prism

open Log

lemma map_smul (B : Basin) {x y : Raw (End B.R.W.arch)} (f : x ⟶ y) (a : ℝ) :
    (Nest.arch B).map (a • f) = a • (Nest.arch B).map f := by
  exact map_smul_api B f a

lemma dim (B : Basin) :
    (B.R.W.evalA.obj (Nest.wick B)).arch.dim = 1 := by
  exact dim_api B

end Prism

namespace Quorum.Call

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι] {Q : Quorum B Y ι}
variable {s : Soundings} {S : Finset Nat.Primes} (h : Q.Call s S)

abbrev cx (w : Speed) := foldedCenter B Y w S h.guard h.entry

open Landing Nest in
/-- Read all marking periods on the reduced pair via a common arrow.
Input `x` for each is its column in reduction (paint projected back
onto the reduced lanes). -/
lemma flash (k : h.Load) :
    ∃ f : (k.N.term 1).out.arch ⟶ (target B Y).arch,
      ∀ (m : Marking Y) (_ : Entry S m.E) (x : (tune B ι).oil ⟶ k.N.term 1),
      (Seed.plant B.R.sat).map x =
        (ballastR B.R).map ((h.paint m).raiseStrong (h.potent_paint m)) ≫ k.move.hom 1 →
      ((Seed.forget B.R.sat).map x).arch ≫ f =
        (Nest.arch B).map (B.pool.wickCol m) := by
  exact h.flash_api k

variable [DecidableEq ι] {M : Matrix ι ι ℝ}
  (hm : M.det ≠ 0) (hr : Q.Readout M)

include hm hr

theorem toll (k : h.Load)
    (ha : k.listen.Returned)
    (w : Speed) :
    Dyad.Acyclic (h.cx w) ∧ Dyad.τ (h.cx w) =
      2 * (k.listen.shift + Real.log |M.det|) := by
  exact h.voyage hm hr k ha w

end Quorum.Call
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
