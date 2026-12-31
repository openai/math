module

public import OAI.NumberTheory.Langlands.ED.Row
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.FreshParam

/-!
# Framed points on the division tower

A framed point assigns ring elements to width-arrows, preserving the basic operations,
with twice-origin pairs going to coprime pairs. Geometrically this data arises from an
ordinary point with bases for all the width-lines at it. The explicit arrow data is
particularly convenient for constructing points on operator rings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Division

variable [Division]
variable (k : Type) [Field k] [Algebra K0 k]

/-- A framed point over a commutative algebra. -/
@[ext]
structure Framed (d : Type) [Fintype d] (R : Type) [CommRing R] [Algebra k R] where
  eval {W V : Width d} : Arrow W V → R
  eval_id (W : Width d) : eval (Division.id W) = 1
  eval_comp {W V U : Width d} (a : Arrow W V) (b : Arrow V U) :
    eval (comp a b) = eval a * eval b
  eval_add {W V : Width d} (a b : Arrow W V) :
    eval (a + b) = eval a + eval b
  eval_smul {W V : Width d} (c : K0) (a : Arrow W V) :
    eval (c • a) = (algebraMap K0 k c) • eval a
  coprime (W : Width d) (x : d → GaussRat) :
    IsCoprime (eval (sqS W x)) (eval (sqT W x))

namespace Framed

open FundamentalCurve

variable {k} {d e : Type} [Fintype d] [Fintype e]
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T]

/-- Change the coefficient ring. -/
def map (f : R →ₐ[k] S) (p : Framed k d R) : Framed k d S where
  eval a := f (p.eval a)
  eval_id W := by rw [p.eval_id, map_one]
  eval_comp _ _ := by rw [p.eval_comp, map_mul]
  eval_add _ _ := by rw [p.eval_add, map_add]
  eval_smul _ _ := by rw [p.eval_smul, map_smul]
  coprime W x := (p.coprime W x).map f.toRingHom

@[simp] theorem eval_map (p : Framed k d R) (f : R →ₐ[k] S) {W V : Width d} (a : Arrow W V) :
    (p.map f).eval a = f (p.eval a) := rfl

@[simp] theorem map_id (p : Framed k d R) : p.map (AlgHom.id _ _) = p := rfl

theorem map_comp (p : Framed k d R) (f : R →ₐ[k] S) (g : S →ₐ[k] T) :
    p.map (g.comp f) = (p.map f).map g := rfl

/-- Is the external product on split widths. -/
def Splits (p : Framed k (d ⊕ e) R) (x : Framed k d R) (y : Framed k e R) : Prop :=
  ∀ {W V : Width d} {W' V' : Width e} (a : Arrow W V) (b : Arrow W' V'),
    p.eval (Division.box a b) = x.eval a * y.eval b

theorem Splits.map {p : Framed k (d ⊕ e) R} {x : Framed k d R} {y : Framed k e R}
    (h : p.Splits x y) (f : R →ₐ[k] S) :
    (p.map f).Splits (x.map f) (y.map f) := by
  intro _ _ _ _ a b
  simp only [eval_map, h a b, map_mul]

/-- Interface: extension of framed products after adding a fresh parameter. -/
class ProductLaw : Prop where
  exists_product {k : Type} [Field k] [Algebra K0 k]
      {d e : Type} [Fintype d] [Fintype e]
      {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (x : Framed k d R) (y : Framed k e R) (f : R →ₐ[k] S)
      {c : S} (hc : Trop.FreshParam f.toRingHom c) :
    ∃ p : Framed k (d ⊕ e) S, p.Splits (x.map f) (y.map f)

end Framed
end OAI.NumberTheory.Langlands.ED
