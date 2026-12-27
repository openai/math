module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Zigzag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Space.Analytic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Specification for cohomology

`Reads` (at the end) certifies that a rational space identifies with
Betti cohomology on a given diagram, with:
* Galois action in p-adic coefficients;
* complex conjugation;
* Hodge filtration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

set_option autoImplicit false


open scoped TensorProduct Abelian

/-- Data about a cohomology space. -/
structure Packet where
  space : Type
  [group : AddCommGroup space]
  [modQ : Module ℚ space]
  [finite : FiniteDimensional ℚ space]
  F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] space)
  gal (p : Nat.Primes) : G → Module.End ℚ_[p] (ℚ_[p] ⊗[ℚ] space)
  real : Module.End ℚ space

attribute [instance] Packet.group Packet.modQ Packet.finite

namespace Reader

abbrev Box (b : ℕ) := Fin b → unitInterval

def face {b : ℕ} (i : Fin (b+1)) (u : unitInterval) : Box b → Box (b+1) :=
  i.insertNth (α := fun _ => unitInterval) u

def Degenerate {b : ℕ} {X : Type} (c : Box b → X) : Prop :=
  ∃ i, ∀ x y, (∀ j, j ≠ i → x j = y j) → c x = c y

/-- The theory of normalized singular cochains (values only matter on smooth cubes). -/
structure Singular (j : Qbar →+* ℂ) (M : Type) [AddCommGroup M] where
  T : Theory
  eval (X : Site) (b : ℕ) : (T.obj X).A →+ ((Box b → X.val.pt j) → M)
  part (X b x c) : X.val.SmoothCube j c →
    eval X b ((T.obj X).part b x) c = eval X b x c
  normalized (X b x c) : X.val.SmoothCube j c → Degenerate c → eval X b x c = 0
  bijective (X b) (φ : (Box b → X.val.pt j) → M) :
    (∀ c, X.val.SmoothCube j c → Degenerate c → φ c = 0) →
    ∃! x, (T.obj X).Deg b x ∧ ∀ c, X.val.SmoothCube j c → eval X b x c = φ c
  natural (X Y f y b c) : X.val.SmoothCube j c →
    eval X b (T.pull X Y f y) c = eval Y b y (f.app j ∘ c)
  faces (X b x c) : X.val.SmoothCube j c →
    eval X (b + 1) ((T.obj X).d x) c =
      ∑ i : Fin (b+1), (-1:ℤ)^i.val •
        (eval X b x (c ∘ face i 1) - eval X b x (c ∘ face i 0))

structure Models where
  singular (j : Qbar →+* ℂ) (M : Type) [AddCommGroup M] : Singular j M
  point : (Space.point Qbar).OnSite

variable (S : Models) (j j' : Qbar →+* ℂ)

abbrev Models.pt : Site := ⟨Space.point Qbar, S.point⟩
abbrev Models.T (M : Type) [AddCommGroup M] := (S.singular j M).T
abbrev Models.rat := S.T j ℚ

/-- Rational space calibrated by total cohomology. -/
structure Basis (D : Diagram) (n : ℤ) (P : Packet) where
  rep : P.space → (S.rat j).Total D.geo
  cocycle (v) : (S.rat j).Cocycle D.geo n (rep v)
  add (v w) : (S.rat j).Boundary D.geo n (rep (v+w) - (rep v + rep w))
  injective (v) : (S.rat j).Boundary D.geo n (rep v) → v = 0
  surjective (x) : (S.rat j).Cocycle D.geo n x →
    ∃ v, (S.rat j).Boundary D.geo n (x - rep v)

/-- Identify the points at different embeddings, using diagram defined over ℚ. -/
def same (X : Space ℚ) : (geo X).pt j → (geo X).pt j' :=
  X.map (.id ℂ) (Subsingleton.elim _ _)

variable {M M' : Type} [AddCommGroup M] [AddCommGroup M']

/-- Coefficient change on cochains, from j to j'. -/
def Maps (D : Diagram) (h : M → M')
    (x : (S.T j M).Total D.geo) (y : (S.T j' M').Total D.geo) : Prop :=
  ∀ i b c, (geo (D.X i)).SmoothCube j' c →
    h ((S.singular j M).eval (D.geo.term i) b (x i) (same j' j (D.X i) ∘ c)) =
      (S.singular j' M').eval (D.geo.term i) b (y i) c

/-- Decorated reduction of a cochain. -/
structure Reduction (D : Diagram) (n : ℤ) (h : M → M') (one : M')
    (x : (S.T j M).Total D.geo) where
  y : (S.T j M').Total D.geo
  cocycle : (S.T j M').Cocycle D.geo n y
  reduces : Maps S j j D h x y
  u : ((S.T j M').obj S.pt).A
  zeroCocycle : ((S.T j M').obj S.pt).Cocycle 0 u
  normalized : ∀ c, S.pt.val.SmoothCube j c →
    (S.singular j M').eval S.pt 0 u c = one

variable {S j} {D : Diagram} {n : ℤ} {P : Packet}

def Reduction.stage {h : M → M'} {one : M'} {x : (S.T j M).Total D.geo}
    (r : Reduction S j D n h one x) : Stage D.geo S.pt n :=
  ⟨S.T j M', r.y, r.cocycle, r.u, r.zeroCocycle⟩

/-- Reading in other coefficients via rational linear functionals. -/
def Basis.Read (B : Basis S j D n P) {K : Type} [Field K] [CharZero K]
    (r : Qbar →+* ℂ) (v : K ⊗[ℚ] P.space) (coeff : M → K)
    (x : (S.T r M).Total D.geo) : Prop :=
  (S.T r M).Cocycle D.geo n x ∧
  ∀ l : K →ₗ[ℚ] ℚ, ∃ y, Maps S r j D (l ∘ coeff) x y ∧
    (S.rat j).Boundary D.geo n (y - B.rep ((TensorProduct.lid ℚ _) ((l.rTensor _) v)))

def cyclo (p : Nat.Primes) (g : G) : ℚ_[p] :=
  ((cyclotomicCharacter Qbar p g.toRingEquiv).val : ℤ_[p])

/-- Galois action via zigzags. Clear denominators, lift both classes to
integral singular cohomology, and compare all reductions. -/
def GaloisCheck (B : Basis S j D n P) (t : ℤ) : Prop :=
  ∀ (p : Nat.Primes) (g : G) (v w : ℚ_[p] ⊗[ℚ] P.space),
    let k := j.comp g.toAlgHom.toRingHom
    w = cyclo p g ^ (-t) • P.gal p g v ↔
      ∃ a : ℚ_[p], a ≠ 0 ∧
        ∃ x y, B.Read j (a • v) (fun z : ℤ_[p] => (z : ℚ_[p])) x ∧
          B.Read k (a • w) (fun z : ℤ_[p] => (z : ℚ_[p])) y ∧
          ∀ e, ∃ (r : Reduction S j D n (PadicInt.toZModPow e) 1 x)
            (r' : Reduction S k D n (PadicInt.toZModPow e) 1 y), Joined r.stage r'.stage

def conjugate (j : Qbar →+* ℂ) (X : Space ℚ) : (geo X).pt j → (geo X).pt j :=
  X.map (starRingEnd ℂ) (Subsingleton.elim _ _)

/-- Action of complex conjugation. -/
def RealCheck (B : Basis S j D n P) (t : ℤ) : Prop :=
  ∀ v, ∃ x : (S.rat j).Total D.geo,
    (∀ i b c, (geo (D.X i)).SmoothCube j c →
      (S.singular j ℚ).eval (D.geo.term i) b (x i) c =
        (S.singular j ℚ).eval (D.geo.term i) b (B.rep v i) (conjugate j (D.X i) ∘ c)) ∧
    (S.rat j).Boundary D.geo n (x - B.rep (((-1 : ℚ) ^ (-t)) • P.real v))

/-- Hodge filtration. -/
def FiltrationCheck (B : Basis S j D n P) (t : ℤ) : Prop :=
  ∀ p v, v ∈ P.F p ↔
    ∃ x, B.Read j v id x ∧
      ∀ i b, (geo (D.X i)).FWitness j (p+t)
        ((S.singular j ℂ).eval (D.geo.term i) b (x i))

end Reader

open Reader

/-- Certificate for degree n cohomology of D with Tate twist t.
Specifies also that Galois actions give continuous representations,
compatible with complex conjugation. -/
structure Reads (S : Models) (j : Qbar →+* ℂ) (D : Diagram) (n t : ℤ) (P : Packet)
    extends Basis S j D n P where
  galois : GaloisCheck toBasis t
  real : RealCheck toBasis t
  filtration : FiltrationCheck toBasis t
  one (p) : P.gal p 1 = 1
  mul (p g h) : P.gal p (g*h) = P.gal p g * P.gal p h
  continuous (p : Nat.Primes) (v) (l : Module.Dual ℚ_[p] (ℚ_[p] ⊗[ℚ] P.space)) :
    Continuous (fun g => l (P.gal p g v))
  compatible : ∃ c : G, (∀ x, j (c x) = star (j x)) ∧
    ∀ p : Nat.Primes, P.real.baseChange ℚ_[p] = P.gal p c

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
