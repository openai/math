module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Runner.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Dictionary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ScopeBuild
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ArenaInsert

/-!
# Running at a donor

Derive `Runner` by applying cyclic theorem to basic eigenfunctions,
using the determinant and creator results.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG AG.Space LatticeModifications MarkCH Step

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

variable [HaveDictionary]

abbrev atlasOfScope : Atlas F p S.n where
  Emb := S.Emb
  perm := l.perm
  above := l.above
  surjective := l.above_surjective
  above_eq_iff := l.above_eq_iff
  card := l.dict.card
  emb := l.dict.emb
  isometry_emb := l.dict.isometry_emb
  rise := l.dict.equiv.symm
  unit := l.dict.localize_mem
  gauge_rise := l.dict.gauge_rise
  res := l.dict.res
  digit_zero := l.dict.digit_zero
  range_res := l.dict.range_res

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k S.n S.Emb]
  [CorrMatrix p.val l.ground.k S.n S.Emb]

variable [ChowPointAPI l.ground.k]
  [ChainOrientation p.val l.ground.k S.n S.Emb]
  [ChainOrientationLaws p.val l.ground.k S.n S.Emb]
  [PairProper p.val l.ground.k S.n S.Emb]
  [CorrMatrixLaws p.val l.ground.k S.n S.Emb]
  [Crossing p.val l.ground.k S.n S.Emb]
  [CrossingLaws p.val l.ground.k S.n S.Emb]

variable [TileOrientation p.val l.ground.k S.n S.Emb]
  [InsertionLaws p.val l.ground.k S.n S.Emb]

theorem buildRunner [HaveLocale]
    (coord : CoordinateExists) (det : DeterminantStates.{1}) (cyc : CyclicAction (atlasOfScope l)) :
    Runner l := by
  intro d B roots hr
  have h : Spherical (atlasOfScope l) l.weightRep (B.weight l) roots := by
    refine ⟨B.fixed_weight l, fun v r hv => ?_⟩
    rw [hr v]
    classical
    exact B.eigen_weight l v l.rise l.dict.localize_rise r hv
  obtain ⟨s, hs⟩ := scope_diagonal (atlasOfScope l) roots
  have h' : Spherical (atlasOfScope l) (l.setting Unit).wtRep (l.weightsUnit (B.weight l)) roots :=
    spherical_map (atlasOfScope l) _ _ l.weightsUnit.toLinearEquiv.toLinearMap
      (fun j => l.weightsUnit_rep (fun _ => j)) h
  exact successful_of_generates coord det S.hn (cyc.compatible _) (cyc.generates _ h' hs) hs d


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
