module
public import OAI.NumberTheory.BSD.C02.Tape.Base
public import OAI.NumberTheory.RankCircuits.EC.Extend

/-!
# Tables: matrices acting on tape coordinates
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open NumberField RankCircuits

namespace NF

/-- Basis index type for flattening. -/
abbrev Ix (K : NF) := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

/-- Integral basis. -/
abbrev ib (K : NF) : Module.Basis K.Ix ℚ K :=
  integralBasis K

lemma card_ix (K : NF) : Fintype.card K.Ix = K.deg :=
  (Module.finrank_eq_card_basis K.ib).symm

namespace Pl

variable {K : NF}

private lemma extendCp (v : K.Pl) :
    ∃ e : ℂ ≃+* Cp v.1, ∀ x : K, e x = v.2 x := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  exact EC.extend_pair_Cp K.field.val.toRingHom v.2

/-- Extend a finite-place embedding to all ℂ. -/
@[no_expose] def lift (v : K.Pl) : ℂ ≃+* Cp v.1 :=
  (extendCp v).choose

@[simp] lemma lift_coe (v : K.Pl) (x : K) : v.lift x = v.2 x :=
  (extendCp v).choose_spec x

/-- Precompose a place with a Galois automorphism. -/
abbrev twist (v : K.Pl) (g : K.Gal) : K.Pl :=
  ⟨v.1, v.2.comp g.toRingEquiv.toRingHom⟩

end Pl
end NF

variable {s : Scale}

namespace Coord

/-- Flatten coordinates in the chosen basis. -/
abbrev base (X : Coord s) (K : NF) := X.times K.Ix

lemma mult_base (X : Coord s) (K : NF) :
    (X.base K).mult = X.mult * K.deg := by
  simp [base, NF.card_ix]

end Coord

/-- Rectangular matrix varying with level. In emitter orientation, maps row coordinates
to column coordinates. -/
abbrev Tbl (X Y : Coord s) (R : Type) :=
  ∀ n, Matrix (X n) (Y n) R

namespace Tbl

open Classical

variable {X Y Z : Coord s} {R : Type}

/-- Identity table, without global DecidableEq requirements. -/
def ident (X : Coord s) (R : Type) [Zero R] [One R] : Tbl X X R := fun _ => 1

@[simp] lemma ident_apply [Zero R] [One R] (n : ℕ+) [DecidableEq (X n)] :
    ident X R n = 1 := by
  ext i j
  simp [ident, Matrix.one_apply]

/-- Diagonal scalar, without DecidableEq requirements. -/
def scalar (X : Coord s) [Zero R] (a : ℕ+ → R) : Tbl X X R :=
  fun n => Matrix.diagonal fun _ => a n

@[simp] lemma scalar_apply [Zero R] (a : ℕ+ → R) (n : ℕ+) [DecidableEq (X n)] :
    scalar X a n = Matrix.diagonal (fun _ => a n) := by
  ext i j
  simp [scalar, Matrix.diagonal_apply]

/-- Rectangular multiplication. -/
def mul [Mul R] [AddCommMonoid R] (a : Tbl X Y R) (b : Tbl Y Z R) : Tbl X Z R :=
  fun n => a n * b n

@[simp] lemma mul_apply [Mul R] [AddCommMonoid R] (a : Tbl X Y R) (b : Tbl Y Z R) (n : ℕ+) :
    a.mul b n = a n * b n := rfl

def over (R : Type) [IntCast R] (a : Tbl X Y ℤ) : Tbl X Y R :=
  fun n => (a n).map Int.cast

@[simp] lemma over_apply (R : Type) [IntCast R] (a : Tbl X Y ℤ)
    (n : ℕ+) (i : X n) (j : Y n) :
    a.over R n i j = (a n i j : R) := rfl

open HeckeWeil.Ent

/-- Action at fixed modulus. -/
def dmap (a : Tbl X Y ℤ) (N : Modulus) : Value (Y.lab N) (X.lab N) :=
  fun n => (a.over (ZMod (N.val n)) n).mulVec

lemma dmap_apply (a : Tbl X Y ℤ) (N : Modulus) (n : ℕ+) (x : Y.lab N n) :
    a.dmap N n x = (a.over (ZMod (N.val n)) n).mulVec x := rfl

open Filter

/-- Coefficients defined over `K` (eventually). -/
def Based (K : NF) (a : Tbl X Y ℂ) : Prop :=
  ∀ᶠ n in divF, ∀ i j, a n i j ∈ K.field

/-- Integral over `K` in tape coordinates. -/
structure Intg (K : NF) (a : Tbl X Y ℂ) : Prop where
  based : a.Based K
  isIntegral : ∀ᶠ n in divF, ∀ i j, IsIntegral ℤ (a n i j)

/-- Integrality and asymptotic archimedean size. This is the pricing condition
for tape arrows losing width `t`. -/
structure Price (K : NF) (a : Tbl X Y ℂ) (t : ℝ) : Prop where
  intg : a.Intg K
  nonneg : 0 ≤ t
  bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in divF, ∀ i j, ∀ σ : ℂ ≃+* ℂ,
    ‖σ (a n i j)‖ ≤ Real.exp ((t + ε) * n)

/-- Local integrality at a finite place. -/
structure Local {K : NF} (v : K.Pl) (a : Tbl X Y ℂ) : Prop where
  based : a.Based K
  bound : ∀ᶠ n in divF, ∀ i j, ‖v.lift (a n i j)‖ ≤ 1

end Tbl
end OAI.NumberTheory.BSD.C02
