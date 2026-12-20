module

public import OAI.NumberTheory.BSD.C03.ExtD.Costs
public import OAI.NumberTheory.BSD.Cat.Cyl.Ambient
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree

/-!
# Degree hypotheses to go with reconstruction

We have costs in the ambient stage with background of volume one, and
a retention predicate. We will reconstruct a tensor category with
precisely the retained cuts as cuts on generators.

Here are the degree hypotheses to obtain tilted convolution for the
costs restricted to the retained cuts. Separately, to obtain density
of regular cuts, we need the corresponding density among retained cuts.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C03.ExtD.Costs
open HeckeWeil.AR ShaFiniteness Stage Cat
open scoped ShaFiniteness.AddSeed

variable {S : AddSeed} {G : Stage} [G.Tensor] {m : S.Model G} {A : Ambient m}
         (c : Costs A.model) (ret : ∀ x, (A.obj x).Cut → Prop)

/-- Penalty optimizers can be found among retained cuts (if the targets are retained). -/
def MaxKept : Prop :=
  ∀ (x : S.Obj) (p : Penalty (A.obj x).Cut), (∀ U ∈ p, ret x U) →
    ∀ t, ∃ U, ret x U ∧ ((c.d x).penalize p).Opt t U

/-- Density among retained cuts. -/
def RetDense : Prop :=
  ∀ (x : S.Obj) (U : (A.obj x).Cut), ret x U →
    U ∈ closure {U | ret x U ∧ (c.d x).reg U}

variable [S.Tensor] [m.Monoidal]

/-- Cylinder lower bound. By braiding, one side suffices. -/
def RightLower : Prop :=
  ∀ (x y : S.Obj) (U : (A.obj x).Cut), ret x U → (c.d x).reg U →
    (c.d (x ⊗ₚ y)).reg (A.right y U) ∧
    (c.d x).d U * (m.obj y).vol + len U * (c.d y).d ⊤ ≤
      (c.d (x ⊗ₚ y)).d (A.right y U)

/-- The convolution upper bound for calls with independent penalties. -/
def CallUpper : Prop :=
  ∀ (x y : S.Obj) (p : Penalty (A.obj x).Cut) (q : Penalty (A.obj y).Cut),
    (∀ U ∈ p, ret x U) → (∀ V ∈ q, ret y V) → ∀ t,
    ((c.d (x ⊗ₚ y)).penalize (p.push (A.right y) + q.push (A.left x))).call t ≤
      (((c.d x).penalize p).law * ((c.d y).penalize q).law).call t

end OAI.NumberTheory.BSD.C03.ExtD.Costs
