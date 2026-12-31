module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Rational
public import OAI.NumberTheory.Langlands.ED.Square
public import OAI.NumberTheory.Langlands.AG.SpaceBaseChange

/-!
# The elliptic point module
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open CategoryTheory AG Space ED

variable [Curve] {k : Type} [Field k] [Algebra K0 k] {R S T : CommAlgCat.{0} k}

variable (k) in
def Ek : Space k := E.baseChange (algebraMap K0 k)

instance : AddCommGroup (Ek k R) := Curve.addCommGroup _

instance : Module GaussianInt (Ek k R) := Curve.moduleGaussian _

def ekMap (f : R ⟶ S) : Ek k R →ₗ[GaussianInt] Ek k S :=
  eMap (restrictMap _ f)

def plus : Ek k ×ₛ Ek k ⟶ Ek k := eAdd.baseChange (algebraMap K0 k)
def minus : Ek k ×ₛ Ek k ⟶ Ek k := eSub.baseChange (algebraMap K0 k)
def rot : Ek k ⟶ Ek k := (eMul gi).baseChange (algebraMap K0 k)
def neg : Ek k ⟶ Ek k where
  app x := -x
  naturality f x := (map_neg (ekMap f) x).symm

lemma rot_rot (x : Ek k R) : rot.app (rot.app x) = -x := by
  change gi • gi • x = _
  rw [← mul_smul, show gi * gi = -1 by decide, neg_one_smul]

lemma rot_add (x y : Ek k R) : rot.app (x + y) = rot.app x + rot.app y :=
  smul_add gi x y

variable (R) in
/-- The elliptic points tensor ℚ. -/
def RPt : Type := Rational (Ek k R)
deriving AddCommGroup, Module ℚ

namespace RPt

def of : Ek k R →+ RPt R := Rational.of

lemma den (p : RPt R) : ∃ (n : ℕ), 0 < n ∧ ∃ x, n • p = of x := Rational.den p

lemma frac (p : RPt R) : ∃ (q : ℚ) (x : Ek k R), p = q • of x := Rational.frac p

def map (f : R ⟶ S) : RPt R →ₗ[ℚ] RPt S := Rational.map (ekMap f).toAddMonoidHom

def i : RPt R →ₗ[ℚ] RPt R :=
  Rational.map (AddMonoidHom.mk' rot.app rot_add)

@[simp] lemma map_of (f : R ⟶ S) (x) : map f (of x) = of ((Ek k).map f x) :=
  Rational.map_of ..

@[simp] lemma i_of (x : Ek k R) : i (of x) = of (rot.app x) :=
  Rational.map_of ..

@[simp] lemma map_id (p : RPt R) : map (𝟙 _) p = p := by
  obtain ⟨q, x, rfl⟩ := frac p; simp

@[simp] lemma map_comp (f : R ⟶ S) (g : S ⟶ T) (p : RPt R) :
    map (f ≫ g) p = map g (map f p) := by
  obtain ⟨q, x, rfl⟩ := frac p; simp

@[simp] lemma i_i (p : RPt R) : i (i p) = -p := by
  obtain ⟨q, x, rfl⟩ := frac p; simp [rot_rot]

@[simp] lemma map_i (f : R ⟶ S) (p : RPt R) : map f (i p) = i (map f p) := by
  obtain ⟨q, x, rfl⟩ := frac p; simp [rot.naturality]

end RPt

variable (k) in
class Good : Prop where
  inj {R S : CommAlgCat.{0} k} {f : R ⟶ S} :
    Function.Injective f → Function.Injective ((Ek k).map f)
  bijective {ι : Type} [Finite ι] {R} {S : ι → CommAlgCat.{0} k} (f : ∀ j, R ⟶ S j) :
    Function.Bijective (fun r : R => fun j => f j r) →
    Function.Bijective (fun p => fun j => (Ek k).map (f j) p)

namespace RPt

variable [Good k]

lemma map_injective {f : R ⟶ S} (h : Function.Injective f) : Function.Injective (map f) :=
  Rational.map_injective _ (Good.inj h)

lemma bijective {ι : Type} [Finite ι] {S : ι → CommAlgCat.{0} k} (f : ∀ j, R ⟶ S j)
    (h : Function.Bijective (fun r : R => fun j => f j r)) :
    Function.Bijective (fun p => fun j => map (f j) p) :=
  Rational.bijective_pi _ (Good.bijective f h)

instance [Subsingleton R] : Subsingleton (RPt R) := by
  have h := bijective (fun _ : Empty => 𝟙 R)
    ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  exact ⟨fun _ _ => h.injective (Subsingleton.elim ..)⟩

end RPt

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
