module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Psi

/-!
# Path-column setup on a concrete bead

Definitions of `B.act`, `B.path` for importing the path-column theorem
into the Lie approximation argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Lie

open _root_.CategoryTheory CategoryTheory Log
variable (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R] (X : Raw R)

/-- From endomorphisms to matrices, preserving all but unit. -/
def endMatrix : End X →ₙₐ[K] Matrix X.shape X.shape R where
  toFun f := f.coeHom.matrix
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma endMatrix_apply (f : End X) : endMatrix K X f = f.coeHom.matrix := rfl

end BSD.P5.Lie

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory P5.Lie

variable {C : Context} (B : Bead C) (V : Primary) (p : Nat.Primes)

/-- Matrix form of scalar actions. -/
def act (τ : ℕ := 1) : ScalarAction C.R.AQ (End C.R.W.arch) (B.S τ).shape where
  arith := (endMatrix ℚ _).comp (B.formalMap τ)
  theta := (endMatrix ℝ _).comp (B.thetaMap τ)

/-- Band for the Lie approximation proof. -/
@[instance_reducible]
def path (τ : ℕ := 1) : PathBand (C.R.lie p) V.obj.ι where
  s := (B.S τ).shape
  x := (B.L V τ).shape
  cut := (B.S τ).rational.proj
  beta i := (B.beta V p i τ).matrix
  psi i := ((B.asc V τ).real ≫ B.psi V i τ).matrix
  support := C.R.aqSupport (physical B.support)
  act := B.act τ

variable (τ : ℕ)

lemma path_s : (B.path V p τ).s = (B.S τ).shape := rfl
lemma path_x : (B.path V p τ).x = (B.L V τ).shape := rfl
lemma path_act : (B.path V p τ).act = B.act τ := rfl

lemma path_cut : (B.path V p τ).cut = (B.S τ).rational.proj := rfl

lemma path_beta (i) : (B.path V p τ).beta i = (B.beta V p i τ).matrix := rfl

lemma path_psi (i) :
    (B.path V p τ).psi i = ((B.asc V τ).real ≫ B.psi V i τ).matrix := rfl

lemma path_support :
    (B.path V p τ).support = C.R.aqSupport (physical B.support) := rfl

lemma act_arith (z) :
    (B.act τ).arith z = (B.formal z τ).matrix := rfl

lemma act_theta (z) :
    (B.act τ).theta z = (B.theta z τ).matrix := rfl

lemma act_alpha (z) :
    (B.act τ).alpha z = (B.alpha z τ).matrix := rfl

lemma act_complex (z) :
    (B.act τ).complex z = (B.theta (algebraMap ℂ (Sect ℂ) z) τ).matrix := rfl

lemma path_arith (z) :
    (B.path V p τ).act.arith z = (B.formal z τ).matrix := rfl

lemma path_theta (z) :
    (B.path V p τ).act.theta z = (B.theta z τ).matrix := rfl

lemma path_alpha (z) :
    (B.path V p τ).act.alpha z = (B.alpha z τ).matrix := rfl

lemma path_complex (z) :
    (B.path V p τ).act.complex z = (B.theta (algebraMap ℂ (Sect ℂ) z) τ).matrix := rfl

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
