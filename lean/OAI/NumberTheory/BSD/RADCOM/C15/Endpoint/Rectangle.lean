module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Wall
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
open LitMult AG Space Filter

variable {a : ℕ} {E : Curve}

def diagonal (z m : Fin a → ℕ) : HMat ℕ :=
  ∑ i, (m i : ℚ) • (QMat.unitRow (z i)).sq

def dec (z : Fin a → ℕ) (p : Fin a × Coord) : HMat ℕ :=
  p.2.width (z p.1) 2

def sh (E : Curve) (z : Fin a → ℕ) (x : Fin a → Coord → Option KB)
    (p : Fin a × Coord) : LitMult E :=
  p.2.ell E (z p.1) (x p.1 p.2) 2

def Site (x : Coord → Option KB) (P : E.Point KB) : Prop :=
  ∀ Q : E.Point KB, (∀ d : Coord, d.label Q = x d) → Q = P

def Thick (z : Fin a → ℕ) (P : Fin a → E.Point KB) (D : ℕ)
    {R : LR KB} (w : E.world R) : Prop :=
  ∀ i, E.zAt (P i).toProj (E.projE (z i) w) ^ (4*D^2) = 0

class Rectangle : Prop where
  decompose {a : ℕ} {E : Curve} {z m : Fin a → ℕ} {x : Fin a → Coord → Option KB}
    {P : Fin a → E.Point KB} :
    Function.Injective z → (∀ i, color (z i) = .E) → (∀ i, 10 < m i) →
    (∀ i, Site (x i) (P i)) →
    ∀ᶠ D in divFilter, ∀ f ∈ (E.dLine D (diagonal z m)).sects,
      (∀ {R : LR KB} (w : E.world R), Thick z P D w → f w = 0) →
      ∃ g : Fin a × Coord → E.world.Fn,
        (∀ p, g p ∈ (E.dLine D (diagonal z m - dec z p)).sects) ∧
        f = ∑ p, sh E z x p D * g p

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
