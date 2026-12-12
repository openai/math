module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.BoundaryConditions
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.InitialConditions
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainLaws
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Realize
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Level
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Descend
import OAI.AlgebraicGeometry.ZilberPink.AG.Compactify
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Jacobi boundary supply
-/

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary

open Pink AG

private lemma compactifications : Coning.Compactifications := by
  constructor
  intro X _ h _
  obtain ⟨M,_,u,p,o,b⟩ := compactify h (.of_affine _)
  obtain ⟨I,_,k,c⟩ := projective_iff.mp p
  exact ⟨M,inferInstance,I,inferInstance,u,k,o,c,b.smooth⟩

variable [Needs] [DomainLaws]

private lemma tableExists {n : Type} [Fintype n] [DecidableEq n] {S : Seed n}
    {s : System} (T : S.Setup s) :
    Nonempty (Table s S.jac S.pure S.big.pure T.KJ T.KS T.KB) := by
  have := compactifications
  exact ⟨{
    toCell := S.cell T.k
    primeS := S.prime
    primeB := S.big.prime
    crispJ := T.crispJ
    crispS := T.crispS
    crispB := T.crispB
    R := T.R
    grp := S.groupsOk T.k
    dom := S.domOk T.k
    level := T.levelOk
    arc_dep := fun ha hb y _ hz => Seed.dep T.crispS T.crispB ha hb (S.at_zero T.k y hz).2
    descends := T.descends
  }⟩

public theorem supply : Supply := by
  intro s A
  let S := initial A
  refine ⟨S.jac,S.pure,S.big.pure,realized A,S.centerless,S.prime,S.big.prime,
    fun _ _ _ cj cs cb => ?_⟩
  obtain ⟨T,rfl,j,b⟩ := S.setup_exists s cj cs cb
  exact ⟨_,_,j,b,tableExists T⟩

end OAI.AlgebraicGeometry.ZilberPink.Boundary
