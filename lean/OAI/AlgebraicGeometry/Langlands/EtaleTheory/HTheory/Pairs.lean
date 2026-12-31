module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shared
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Kernel

/-!
# Transportation on kernels

A transport map on cohomology carrying external products along
two transport maps on the factors relates kernel operators. The maps
needn't be isomorphisms. We allow a coefficient field map and a change
of trace normalization.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {o : Space ℤ}

def Box (X Y : Over o) : Over o :=
  Over.mk (pb.fst X.hom Y.hom ≫ X.hom)

def leftProj {X Y : Over o} : Box X Y ⟶ X :=
  Over.homMk (pb.fst _ _) rfl

def rightProj {X Y : Over o} : Box X Y ⟶ Y :=
  Over.homMk (pb.snd _ _) (pb.condition _ _).symm

lemma boxSq (X Y : Over o) :
    IsPullback leftProj.left rightProj.left X.hom Y.hom :=
  pb.isPullback _ _

def paired {X Y Z : Over o} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ Box X Y :=
  Over.homMk (pb.lift f.left g.left ((Over.w f).trans (Over.w g).symm)) (Over.w f)

variable {K L R S : Type} [Field K] [Field L] [Field R] [Field S]
variable {X Y : Over (spec K)} {X' Y' : Over (spec L)}
variable {d e i j k : ℕ}

lemma SPD.box [ProjectiveFacts K] (hx : SPD X d) (hy : SPD Y e) :
    SPD (Box X Y) (d+e) :=
  hx.product hy (boxSq X Y)


variable (T : HTheory K R) (U : HTheory L S)

/-- External product. -/
abbrev exterior (X Y : Over (spec K)) :=
  T.cross (X := X) (Y := Y) leftProj rightProj

abbrev opr (X Y : Over (spec K)) :=
  T.operator (X := X) (Y := Y) leftProj rightProj

abbrev vol (X Y : Over (spec K)) :=
  T.external (X := X) (Y := Y) leftProj rightProj

abbrev Pairing (X Y : Over (spec K)) :=
  GMod.Kunneth (T.exterior X Y)

variable {T}

lemma Basic.pairing [ProjectiveFacts K] (ht : T.Basic)
    (hx : SPD X d) (hy : SPD Y e) : T.Pairing X Y :=
  ht.kunneth hx.toSP hy.toSP (hx.box hy).toSP (boxSq X Y)

variable {U} {σ : R →+* S}

lemma redirect_semi (f : GAlg.Semi σ (T.H X) (U.H X'))
    (i j : ℕ) (x : T.H X i) :
    U.redirect X' i j (f _ x) = f _ (T.redirect X i j x) := by
  by_cases h : i = j
  · subst j; simp
  · simp [redirect_zero _ h]

/-- Trace normalization compatibility. -/
def ScaleIntegral
    (T : HTheory K R) (U : HTheory L S)
    (f : GAlg.Semi σ (T.H X) (U.H X')) (d : ℕ) (c : S) : Prop :=
  ∀ x, U.integral X' d (f _ x) = c * σ (T.integral X d x)


variable (T U)

/-- A product-transport square. -/
structure TensorTransport
    (f : GAlg.Semi σ (T.H X) (U.H X'))
    (g : GAlg.Semi σ (T.H Y) (U.H Y'))
    (w : GAlg.Semi σ (T.H (Box X Y)) (U.H (Box X' Y'))) : Prop where
  src : T.Pairing X Y
  tgt : U.Pairing X' Y'
  left : f.Square w (T.pull leftProj) (U.pull leftProj)
  right : g.Square w (T.pull rightProj) (U.pull rightProj)

variable {T U}
variable {f : GAlg.Semi σ (T.H X) (U.H X')}
    {g : GAlg.Semi σ (T.H Y) (U.H Y')}
    {w : GAlg.Semi σ (T.H (Box X Y)) (U.H (Box X' Y'))}
    {c : S}

lemma ScaleIntegral.integ (h : ScaleIntegral T U f d c)
    (x : T.H X i) :
    U.integ X' d _ (f _ x) = c * σ (T.integ X d _ x) := by
  rw [HTheory.integ, LinearMap.comp_apply, redirect_semi, h]
  rfl

namespace TensorTransport

variable (t : TensorTransport T U f g w)
include t

lemma cross (p : i+j=k) (x : T.H X i) (y : T.H Y j) :
    w _ (T.exterior X Y p x y) = U.exterior X' Y' p (f _ x) (g _ y) := by
  simp only [exterior,HTheory.cross,GAlg.cross_apply,w.map_cup]
  rw [t.left,t.right]


lemma act (h : ScaleIntegral T U f d c)
    (z : T.H (Box X Y) k) (i j : ℕ) (x : T.H X i) :
    U.opr X' Y' d k i j (w _ z) (f _ x) =
      c • g _ (T.opr X Y d k i j z x) := by
  induction z using t.src.induction with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp [h₁,h₂]
  | pure p a b =>
    rw [t.cross]
    unfold opr exterior
    rw [U.operator_cross t.tgt,T.operator_cross t.src, ← f.map_cup,
      h.integ, redirect_semi, LinearMap.map_smulₛₗ, mul_smul]

end TensorTransport
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
