module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SampleIVWind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Warm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Upper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClearSamples
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ManifestTwin

/-!
# Horizontal inputs at high marks

* Integrality by the Frobenius inverse.
* Delivery on the Gaussian-induced marking via the projection calculation
  and residual test (Twin); descend by trace.

Integrality and residual separation in extensions. For a fixed place p and
nearly all coefficient primes ℓ, we'll have g in decomposition with
1-g invertible integrally on the kernel of the marked projection. Then on
the integer lattice there's an identity

  id = L (1-g) + R π.

Indeed 1-g on the kernel has an inverse, which we extend across the mark
using a splitting. Subtract off the resulting operator and factor the
difference through the quotient.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

section

set_option autoImplicit false

open _root_.Matrix Matrix _root_.CategoryTheory CategoryTheory Filter

namespace BSD.P4

open Common

section
variable {m n k R : Type} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Ring R]

private lemma partition {i : Matrix n m R} {π : Matrix k n R} (s : Splitting i π)
    {A : Matrix m m R} {B : Matrix n n R} (h : B * i = i * A) (ha : IsUnit A) :
    ∃ L D, L * B + D * π = (1 : Matrix n n R) := by
  obtain ⟨a,rfl⟩ := ha
  let L := i * ((a⁻¹:_) : Matrix m m R) * s.r
  have hi : (1 - L * B) * i = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc L, h]
    dsimp only [L]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc s.r, s.ri, Matrix.one_mul, Matrix.mul_assoc,
      Units.inv_mul, Matrix.mul_one, sub_self]
  have e := congrArg ((1 - L * B) * ·) s.id
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hi, Matrix.zero_mul, zero_add, Matrix.mul_one] at e
  exact ⟨L,(1 - L * B) * s.s, by rw [Matrix.mul_assoc _ s.s, e, add_sub_cancel]⟩

end

namespace Coeff

variable {p ℓ : Nat.Primes} {A B C : Coeff} {i : A ⟶ B} {π : B ⟶ C}

/-- An integral operator separates invariants even in the residue field. -/
def Separates (A : Coeff) (p ℓ : Nat.Primes) : Prop :=
  ∃ g, IsUnit (1 - (A.atPrime p ℓ).act g)

private lemma Separates.extract (h : Separates A p ℓ)
    (s : Splitting i.matrix π.matrix) {R : Type} [Ring R] (f : ℤ_[ℓ] →+* R)
    (x) (hx : ∀ g, ((B.atPrime p ℓ).act g).map f *ᵥ x = x) :
    ∃ D : Matrix B.ι C.ι ℤ_[ℓ],
      D.map f *ᵥ π.matrix.castInt R *ᵥ x = x := by
  obtain ⟨g,hg⟩ := h
  let a := (A.atPrime p ℓ).act g
  let b := (B.atPrime p ℓ).act g
  have hi : (1 - b) * i.matrix.castInt _ = i.matrix.castInt _ * (1 - a) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    exact congrArg (_ - ·) (i.act ℓ ((ratPlace p).loc g))
  obtain ⟨L,D,e⟩ := partition (s.map (Int.castRingHom ℤ_[ℓ])) hi hg
  replace e := congrArg (fun M => M.map f *ᵥ x) e
  rw [Matrix.map_add f (_root_.map_add _), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_one f (_root_.map_zero _) (_root_.map_one _), add_mulVec,
      one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at e
  have hb : b.map f *ᵥ x = x := hx g
  have hπ : (π.matrix.map (Int.castRingHom ℤ_[ℓ])).map f = π.matrix.castInt R :=
    Matrix.ext fun _ _ => map_intCast f _
  rw [Matrix.map_sub f (_root_.map_sub _), Matrix.map_one f (_root_.map_zero _) (_root_.map_one _),
    sub_mulVec, one_mulVec, hb, sub_self, mulVec_zero, zero_add, hπ] at e
  exact ⟨D,e⟩

lemma Separates.integral (h : Separates A p ℓ) (s : Splitting i.matrix π.matrix)
    (x) (hx : ∀ g, (B.atPrime p ℓ).V.ρ g x = x) (j : C.ι)
    (hj : (π.atPrimeV p ℓ).hom x = Pi.single j 1) (k) :
    ∃ z : ℤ_[ℓ], (z : ℚ_[ℓ]) = x k := by
  obtain ⟨D,e⟩ := h.extract s (algebraMap ℤ_[ℓ] ℚ_[ℓ]) x hx
  change π.matrix.castInt ℚ_[ℓ] *ᵥ x = _ at hj
  rw [hj,mulVec_single_one] at e
  exact ⟨_,congrFun e k⟩

end Coeff

open Hodge Coeff.Register

/-- Assemble a leaf; for its safety we use the induced calculation. -/
lemma Coeff.Warm.has_input {A B : Primary}
    {i : A.obj ⟶ B.obj} {π : B ⟶ Primary.unit} (h : Coeff.Warm π.hom)
    (d : Coeff.Stamp i π.hom) (a : A.obj.Sticker) (r : A.obj.Lucid) (p)
    (hs : ∀ᶠ ℓ in cofinite, A.obj.Separates p ℓ)
    (hp : ∀ᶠ ℓ in cofinite, Fax.PacketAt A.obj p ℓ) :
    Nonempty (Fax.Input π p) := by
  obtain ⟨s⟩ := d.split
  choose v hv hf using h.fixed_lift p
  obtain ⟨x,hx,hπ⟩ := h.period_lift p
  let z : (slip p).sec B.obj :=
    (⟨fun ℓ => ⟨v ℓ ℓ.property,hf ℓ _⟩, (mem_limited ..).mpr
      (hs.mono fun ℓ e he => e.integral s _ (hf ℓ he) _ (hv ℓ he))⟩, ⟨x,fun _ => hx⟩)
  have e : (slip p).map π.hom z = oneSlip p :=
    Prod.ext (Subtype.ext (funext fun ℓ => Subtype.ext (funext fun _ =>
      (congrFun (hv ℓ ℓ.property) ()).trans (Pi.single_eq_same ..)))) (Subtype.ext (D.ext hπ))
  exact ⟨(ready_high (A:=A) (B:=B) (i:=i) (π:=π.hom) r hp z e d a).input (π:=π) e⟩

end BSD.P4

end

namespace BSD.P6.SampleSeed

open P4 Common Common.Hodge _root_.CategoryTheory CategoryTheory Filter

variable {Y : SampleSeed} {n : ℕ}

private lemma separates (h : 0 < n) (p : Nat.Primes) :
    ∀ᶠ ℓ in cofinite, (Y.obj n).Separates p ℓ :=
  (Y.residual_all n (Y.major_succ h) p 1 zero_lt_one).mono
    fun _ e => ⟨_, e (WeilP.frob p) (by simp)⟩

private lemma has_input [HighOn] (h : 0 < n) {B : Primary}
    (i : Y.obj n ⟶ B.obj) (π : B ⟶ Primary.unit)
    (w : Coeff.Warm π.hom) (d : Coeff.Stamp i π.hom) (p : Nat.Primes) : Nonempty (Fax.Input π p) :=
  w.has_input (A := Y.primary n) d (Coeff.Sticker.shift Y.low n h) (Y.lucid n) p (separates (Y := Y) h p)
    ((eventually_cofinite_ne p).mono fun _ => Y.packet n h)

public noncomputable def input [HighOn] (h : 0 < n) {B : Primary}
    (i : Y.obj n ⟶ B.obj) (π : B ⟶ Primary.unit)
    (w : Coeff.Warm π.hom) (d : Coeff.Stamp i π.hom) (p : Nat.Primes) : Fax.Input π p := by
  exact (has_input h i π w d p).some

end BSD.P6.SampleSeed

end OAI.NumberTheory.BirchSwinnertonDyer
