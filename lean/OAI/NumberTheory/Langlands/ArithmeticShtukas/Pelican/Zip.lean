module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Leg
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Tracking leg values
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open CategoryTheory DG DG.Brand Hall

set_option backward.isDefEq.lazyProjDelta false

variable {X Y Z : Pier}

/-- Compatibility zip across η with ends marked ξ,ζ. -/
def Zip (X : Pier) (ξ ζ : Brand X.O.Obj)
    (a : Brand X.A.Obj) (o : Brand X.O.Obj) :=
  push X.η a * ζ = ξ * o

/-- Value across a leg, given the input and its horizontal word ξ. -/
def tip (f : Leg X Y) (x : X.A.Obj) (ξ : Brand X.O.Obj) :=
  vertex x f.tag * push f.o ξ

variable {ξ ζ ρ : Brand X.O.Obj} {a b : Brand X.A.Obj} {v w : Brand X.O.Obj}
    {f : Leg X Y}

lemma tip_fits {x x'} (h : f.Fits) (e : Fits ξ (X.η.ob x) x') :
    Fits (tip f x ξ) (Y.η.ob (f.a.ob x)) (f.o.ob x') :=
  (Brand.Fits.vertex h _).trans (e.push _)

lemma tip_comp (g : Leg Y Z) (f : Leg X Y) (x : X.A.Obj) (ξ) :
    tip (g.comp f) x ξ = tip g (f.a.ob x) (tip f x ξ) := by
  simp only [tip, Leg.comp, map_mul, vertex_pre, vertex_post,push_comp,mul_assoc]

lemma tip_refl (x : X.A.Obj) (ξ) : tip (Leg.refl X) x ξ = ξ := by
  simp [tip,Leg.refl,push_eta]

lemma Zip.refl : Zip X ξ ξ 1 1 := by simp [Zip]

lemma Zip.trans (h : Zip X ξ ζ a v) (k : Zip X ζ ρ b w) :
    Zip X ξ ρ (a * b) (v * w) := by
  rw [Zip,map_mul,mul_assoc,k, ← mul_assoc,h,mul_assoc]

lemma Zip.leg {x y : X.A.Obj} (h : Zip X ξ ζ a v)
    (d : f.Fits) (e : Fits a x y) :
    Zip Y (tip f x ξ) (tip f y ζ) (push f.a a) (push f.o v) := by
  have k := naturality d e
  rw [push_comp,push_comp] at k
  rw [Zip,tip,tip, ← mul_assoc,k,mul_assoc, ← map_mul,h,map_mul,mul_assoc]

lemma zip_tip {g : Leg X Y} {u d} (h : f.Compares g u d) {x x'}
    (e : Fits ξ (X.η.ob x) x') :
    Zip Y (tip f x ξ) (tip g x ξ) (vertex x u) (vertex x' d) := by
  rw [Zip, tip, tip, ← mul_assoc, ← vertex_post, ← map_mul, ← h.square,
    map_mul,vertex_pre, mul_assoc,mul_assoc,naturality h.right e]

lemma Zip.solve (h : Zip X ξ ζ a v) :
    (push X.η a)⁻¹ * (ξ * v) = ζ := by
  rw [← h, inv_mul_cancel_left]

lemma Zip.symm (h : Zip X ξ ζ a v) : Zip X ζ ξ a⁻¹ v⁻¹ := by
  rw [Zip,map_inv, ← h.solve, mul_assoc, mul_inv_cancel_right]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
