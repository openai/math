module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ensign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLogLoop

/-!
Evaluation on loops by primitives upstairs.

Apply to an invariant differential on an algebraic group.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Plate Sing

noncomputable section

namespace BSD.Plate

/-- Evaluate the smooth period on a loop by differences of a primitive upstairs. -/
public lemma Sing.evalLoop_period {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Stage X} {N : Stage Y} {u : X → Y} (hu : M.Smooth N u)
    {a} (ha : N.Holds a) {f} (hf : M.Smooth (Room ℂ) f)
    (h : M.pull N u a = M.df f)
    {y z x} (hs : u y = x) (ht : u z = x) (p : PathQ y z) :
    evalLoop ((p.push hu.continuous).cast hs.symm ht.symm) (N.period a) = f z - f y := by
  rw [N.period_cl ha]
  exact Stage.evalLoop_per hu hf ha.form ha.cycle h hs ht p

end BSD.Plate

public section

namespace BSD.Common.GS

open scoped Analytic

variable (G : GS ℂ) [G.IsSmooth] [G.FiniteType] [G.Separated]
  (ℓ : Module.Dual ℂ G.Lie)

lemma holds_ensign :
    (G.scene (.id ℂ)).Holds (G.ensign ℓ) :=
  ⟨G.good_ensign ℓ,G.d_ensign ℓ⟩

lemma deg_period_ensign :
    (Betti _ ℂ).Deg 1 ((G.scene (.id ℂ)).period (G.ensign ℓ)) :=
  Stage.period_deg _ (G.holds_ensign ℓ) (G.deg_ensign ℓ)

variable [G.GeomConnected]

lemma evalLattice_period {a} (ha : (G.scene (.id ℂ)).Holds a)
    {f} (hf : (Room G.Lie).Smooth (Room ℂ) f)
    (h : (Room G.Lie).pull (G.scene (.id ℂ)).toStage G.exp a = (Room G.Lie).df f)
    (x : G.lattice) :
    G.evalLattice ℂ ((G.scene (.id ℂ)).period a) x = f x - f 0 := by
  rw [evalLattice_apply]
  exact evalLoop_period G.hol_exp.smooth ha hf h (map_zero _) x.prop (.mk (Path.segment _ _))

lemma evalLattice_period_ensign (x : G.lattice) :
    G.evalLattice ℂ ((G.scene (.id ℂ)).period (G.ensign ℓ)) x = ℓ x := by
  rw [G.evalLattice_period (G.holds_ensign ℓ) (Scene.hol_linear ℓ).smooth (G.pull_exp_ensign ℓ),
    map_zero,sub_zero]

end BSD.Common.GS

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
