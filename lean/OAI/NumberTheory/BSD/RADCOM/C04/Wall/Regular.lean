module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep

open Sheet Filter

variable {C : Sheet} {J : Type}
variable (W : WallRep C J)

/-- Every Koszul pair on alternate labels is left exact. -/
def Lex (D : WallDom) : Prop :=
  ∀ ⦃A⦄ ⦃p q : Wall J⦄, D.Valid A → D.Step p → D.Step q → p.Alt q →
    IsPullback (W.d p A) (W.d q A) (W.d q (A + p.wt)) (W.d p (A + q.wt))

section Length

/-- Length applies to all objects on the domain. -/
def IsLocal (D : WallDom) (ℓ : C.LocLen) : Prop :=
  ∀ ⦃A⦄, D.Valid A → ℓ.Local (W.X A).full

/-- Along this line, the length has a clipped affine profile. -/
def GrowsAt (D : WallDom) (ℓ : C.LocLen) (A : HMat ℕ) (v : QRow ℕ) : Prop :=
  ∃ a c : ℝ, 0 ≤ c ∧ ∀ t, D.Scalar t →
    ℓ.obj (W.X (A + t • v.sq)) = c * max (a + t) 0

/-- Everywhere in this direction the length has a clipped affine profile. -/
def Grows (D : WallDom) (ℓ : C.LocLen) (v : QRow ℕ) : Prop :=
  ∀ ⦃A⦄, D.Valid A → W.GrowsAt D ℓ A v

/-- Along this line, constant length. -/
def ConstantAt (D : WallDom) (ℓ : C.LocLen) (A : HMat ℕ) (v : QRow ℕ) : Prop :=
  ∀ t, D.Scalar t → ℓ.obj (W.X (A + t • v.sq)) = ℓ.obj (W.X A)

/-- Regularity of length along rays. By the one-ray arguments,
this ties `Lex` to `Cover` (taking length strict). -/
structure Regular (D : WallDom) (ℓ : C.LocLen) : Prop where
  isLocal : W.IsLocal D ℓ
  shape {A v} : D.Valid A → D.Ray v → W.GrowsAt D ℓ A v ∨ W.ConstantAt D ℓ A v

end Length

/-- This step acts invertibly. -/
def Inverts (D : WallDom) (p : Wall J) : Prop :=
  ∀ ⦃A⦄, D.Valid A → (W.d p A).Iso

/-- This step acts by zero; all alternates act invertibly. -/
structure Kills (D : WallDom) (p : Wall J) : Prop where
  zero {A} : D.Valid A → W.d p A = (W.X A).zero (W.X (A + p.wt))
  alt {q} : D.Step q → p.Alt q → W.Inverts D q

/-- Freezing a wall step: killing and stabilization along its ray.
Gives a universal arrow (assuming closed domain, valid step,
alternate label, laws for source and target).

The predicate is chosen to transport along e.g. exact functors and to
not depend on any *choice* of alternate label for stabilization. -/
structure Freeze (D : WallDom) (p : Wall J) (W' : WallRep C J)
    (f : HMat ℕ → C.Arr) : Prop extends W.Hom D W' f where
  kills : W'.Kills D p
  ker {A} : D.Valid A → (f A).ker = W.im p A
  epi {A} : D.Valid A → ∀ᶠ n : ℕ in atTop, (f (A + n • p.v.sq)).Epi

/-- Stabilizing (without prior quotient). -/
structure Stabilize (D : WallDom) (r : Wall J) (W' : WallRep C J)
    (f : HMat ℕ → C.Arr) : Prop extends W.Hom D W' f where
  inverts : W'.Inverts D r
  iso {A} : D.Valid A → ∀ᶠ n : ℕ in atTop, (f (A + n • r.wt)).Iso

end OAI.NumberTheory.BSD.RADCOM.WallRep
