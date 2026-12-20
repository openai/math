module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Digit

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt
open Tape OAI.NumberTheory.HeckeWeil.Ent Filter Topology
open Digit.Pos (pull)
open PosLat (Same)

/-- Positive model lattice laws; all p and scales. -/
class DigitAPI : Prop where
  laws {p : Nat.Primes} {M : WeightPlan} (D : Digit p M) : PosLat.Laws D.Pos
  tendsto_nlen {p : Nat.Primes} {M : WeightPlan} {D : Digit p M} (x : D.Pos) :
    Tendsto x.nlen limFilter (𝓝 (PosLat.len x))
  attain_depth {p : Nat.Primes} {i : ℕ} (m : Mesh p i) (s : ℝ) : Attain p (m.depth s)
  val_sup {p : Nat.Primes} {M : WeightPlan} {D : Digit p M} (x y : D.Pos) (i : ℕ) (m : Mesh p i) :
    (x ⊔ y).val i m = x.val i m ⊓ y.val i m
  val_inf {p : Nat.Primes} {M : WeightPlan} {D : Digit p M} (x y : D.Pos) (i : ℕ) (m : Mesh p i) :
    (x ⊓ y).val i m = x.val i m ⊔ y.val i m
  val_shift {p : Nat.Primes} {M : WeightPlan}
      {D : Digit p M} (x : D.Pos) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) (m : Mesh p i) :
    (PosLat.shift x s).val i m = shift (x.val i m) (m.depth s)
  val_pull {p : Nat.Primes} {M : WeightPlan} (D : Digit p M) {E : Digit p M} (f : RHom D.reg E.reg)
      (y : E.Pos) (i : ℕ) (m : Mesh p i) :
    (pull D f y).val i m = (y.val i m).comap (ambMap p (f i))
  shift_prod {p : Nat.Primes} {M : WeightPlan}
      {D E : Digit p M} (x : D.Pos) (y : E.Pos) {s : ℝ} (hs : 0 ≤ s) :
    Same (PosLat.shift (x.prod y) s) ((PosLat.shift x s).prod (PosLat.shift y s))
  len_prod {p : Nat.Primes} {M : WeightPlan} {D E : Digit p M} (x : D.Pos) (y : E.Pos) :
    PosLat.len (x.prod y) = PosLat.len x + PosLat.len y
  prod_bot {p : Nat.Primes} {M : WeightPlan} (D E : Digit p M) :
    Same ((⊥ : D.Pos).prod (⊥ : E.Pos)) ⊥
  shift_pull {p : Nat.Primes} {M : WeightPlan} (D : Digit p M) {E : Digit p M}
      (g : RIso D.reg E.reg) (y : E.Pos) {s : ℝ} (hs : 0 ≤ s) :
    Same (PosLat.shift (pull D g.hom y) s) (pull D g.hom (PosLat.shift y s))
  pull_bot {p : Nat.Primes} {M : WeightPlan} (D E : Digit p M) (f : RHom D.reg E.reg) :
    Same (pull D f ⊥) ⊥
  pull_shear {p : Nat.Primes} {M : WeightPlan} {D : Digit p M} {x y : D.Pos} (h : x ≤ y)
      (g : RHom (D.reg ×ₑ D.reg) (D.reg ×ₑ D.reg))
      (hg : ∀ i a b, g i (a,b) = (a,b+a)) :
    Same (pull (D.prod D) g (y.prod x)) (y.prod x)
  twist_sup {p : Nat.Primes} {M : WeightPlan}
      {D E : Digit p M} (x : D.Pos) (y : E.Pos) (f : RHom D.reg E.reg)
      (g : RHom (E.reg ×ₑ D.reg) (D.reg ×ₑ E.reg))
      (hg : ∀ i b a, g i (b,a) = (a,b+f i a)) :
    Same (pull (E.prod D) g (x.prod y) ⊔ y.prod x) (y.prod (x ⊔ pull D f y))

attribute [instance] DigitAPI.laws

end OAI.NumberTheory.BSD.RADCOM.Witt
