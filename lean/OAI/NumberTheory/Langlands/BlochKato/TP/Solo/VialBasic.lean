module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level
public import OAI.NumberTheory.Langlands.BlochKato.TP.Puissance

/-!
# Criterion for mode transversality

Abstract scale algebra input for the arithmetic argument.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo
open Scale Filter

/-- Scalars represented by quasipolynomially bounded sequences.
For convenience we haven't quotiented. -/
def raindrop : Subring (ℕ → ℝ) where
  carrier := {a | QP' a}
  zero_mem' := qp_zero
  add_mem' {a b} ha hb := @QP.add epochIndex epoch (uf.cls a) (uf.cls b) ha hb
  neg_mem' {a} ha := @QP.neg epochIndex epoch (uf.cls a) ha
  one_mem' := qp_one
  mul_mem' {a b} ha hb := @QP.mul epochIndex epoch (uf.cls a) (uf.cls b) ha hb

def raindrop.const : ℝ →+* raindrop where
  toFun x := ⟨fun _ => x, qp_std x⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl


variable {R P X : Type} [Ring R] [AddCommGroup P] [Module R P]
  [AddCommGroup X] [Module R X]

/-- Left inverse up to a denominator, modulo M, for a matrix of hyperintegers. -/
def Seamless {α : Type} [Fintype α] [DecidableEq α] (T : Matrix α α HZ) : Prop :=
  ∃ (c : HZ) (B C : Matrix α α HZ), Den c ∧ B * T = c • (1 : Matrix α α HZ) + M • C

/-- Criterion for paired X, P modules to supply a strong transversality property.

In the application, the modules will be slot cohomology groups; we're asking that
on *classes*, not cochains, applying T/d to the X column of a vector of pairs,
and T to the P column, cannot simultaneously hit zero unless the X column was zero.
The clearing denominator d must not be too high. The matrix itself need only be
invertible tolerating *arbitrarily large* denominators.
-/
structure Vial {p : ℕ} [Fact p.Prime] (pair : P → X → Prop)
    (x : raindrop →+* Module.End R X)
    (y : (ℕ → ℤ_[p]) →+* Module.End R P) : Prop where
  tiny (z : raindrop) : QP (topCut * uf.cls z.val) → x z = 0
  trunc (z : ℕ → ℤ_[p]) : (∀ᶠ n in uf.f, (p : ℤ_[p]) ^ height p n ∣ z n) → y z = 0

  joint {α : Type} [Fintype α] [DecidableEq α] {d : HZ}
    (den : Den d) (gap : ∀ z, QP z → z * d.intReal < Q.intReal)
    (T : Matrix α α (ℕ → ℤ)) (t : Matrix α α raindrop)
    (ratio : ∀ i j, (uf.cls (T i j)).intReal = d.intReal * uf.cls (t i j).val)
    (left : Seamless (T.map uf.cls))
    (a : α → X) (b : α → P)
    (h : ∀ i, pair (b i) (a i))
    (hx : ∀ i, ∑ j, x (t i j) (a j) = 0)
    (hy : ∀ i, ∑ j, y (fun n => ↑(T i j n)) (b j) = 0) : a = 0

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
