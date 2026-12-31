module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
public import Mathlib.Analysis.Matrix.Normed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Matrix rules for bounded rewriting

Complements the estimate rules (`est`, hence also `bdrew`).

* Mat: Delta rules, alongside Dom and Bd from Geo.Tensor.Bd. As usual,
  `*` on Mat is pointwise; use `mm` for matrix multiplication.
* Matrix: elementwise sup norm. Open `MatrixEst` scope for
  Dom, Bd and Delta rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section

open scoped Est

/-! ## Mat -/

namespace Gauge.Delta
variable {G : Gauge} {a b c d : ℋ ℝ} {i j k : ℕ}

section
variable {x x' : ℋ (Mat i j)} {y y' : ℋ (Mat j k)}

@[est] theorem tp (h : G.Delta x x' a) : G.Delta x.tp x'.tp a := h.dom.tp

@[est 1001] theorem mm_left (hx : G.Delta x x' a) (hy : G.Dom y d) :
    G.Delta (x.mm y) (x'.mm y) (a * d) :=
  (hx.dom.mm hy).congr (Ev.all (Mat.sub_mm ..))

@[est 1001] theorem mm_right (hy : G.Delta y y' b) (hx : G.Dom x c) :
    G.Delta (x.mm y) (x.mm y') (c * b) :=
  (hx.mm hy.dom).congr (Ev.all (Mat.mm_sub ..))

@[est] theorem mm (hx : G.Delta x x' a) (hy : G.Delta y y' b)
    (sx : G.Dom x c) (sy : G.Dom y' d) :
    G.Delta (x.mm y) (x'.mm y') (|c * b| ⊔ |a * d|) :=
  via (x.mm y') (hy.mm_right sx) (hx.mm_left sy)

end

section
variable {x x' : ℋ (Mat i j)} {y y' : ℋ (X j)}

@[est 1001] theorem mv_left (hx : G.Delta x x' a) (hy : G.Dom y d) :
    G.Delta (x.mv y) (x'.mv y) (a * d) :=
  (hx.dom.mv hy).congr (Ev.all (Mat.sub_mv ..))

@[est 1001] theorem mv_right (hy : G.Delta y y' b) (hx : G.Dom x c) :
    G.Delta (x.mv y) (x.mv y') (c * b) :=
  (hx.mv hy.dom).congr (Ev.all (Mat.mv_sub ..))

@[est] theorem mv (hx : G.Delta x x' a) (hy : G.Delta y y' b)
    (sx : G.Dom x c) (sy : G.Dom y' d) :
    G.Delta (x.mv y) (x'.mv y') (|c * b| ⊔ |a * d|) :=
  via (x.mv y') (hy.mv_right sx) (hx.mv_left sy)

@[est] theorem bil {z z' : ℋ (X i)}
    (h : G.Delta (z ⬝ᵥ x.mv y) (z' ⬝ᵥ x'.mv y') a) :
    G.Delta (x.bil z y) (x'.bil z' y') a := by
  simpa only [Mat.bil_eq_dot]

end

variable {x x' : ℋ (Mat i)}

@[est] theorem pull {y y' : ℋ (Mat i j)}
    (h : G.Delta (y.tp.mm (x.mm y)) (y'.tp.mm (x'.mm y')) a) :
    G.Delta (x.pull y) (x'.pull y') a := h

@[est] theorem tr (h : G.Delta x x' a) : G.Delta x.tr x'.tr a :=
  h.dom.tr.congr (Ev.all (by intro; simp only [Mat.tr, Pi.sub_apply, Finset.sum_sub_distrib]))

@[est] theorem det (h : G.Delta x x' a) (hx : G.Dom x c) (hx' : G.Dom x' d) :
    G.Delta x.det x'.det ((|c| ⊔ |d|) ^ (i - 1) * a) :=
  (hx.mono_sup_left _).det_sub (hx'.mono_sup_right _) h.dom

@[est] theorem mat_inv (h : G.Delta x x' a) (hx : G.Dom x.inv c) (hx' : G.Dom x'.inv d)
    (p : Ev (x.det ≠ 0)) (q : Ev (x'.det ≠ 0)) :
    G.Delta x.inv x'.inv (c * a * d) :=
  hx.mat_inv_sub hx' p q h.dom

end Gauge.Delta

/-! ## Matrix (elementwise norm) -/

section

open scoped Matrix Matrix.Norms.Elementwise

variable {E : ℋ (Type*)} {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
  {G : Gauge} {a b c d : ℋ ℝ} {K : Scale} {p q : ℝ}

section
variable {i j : ℕ} {x y : ℋ (Mat i j)}

theorem Gauge.Dom.el_to (h : G.Dom x a) : G.Dom x.toMatrix a := h

theorem Gauge.Delta.el_to (h : G.Delta x y a) :
    G.Delta x.toMatrix y.toMatrix a := h

theorem Scale.Bd.el_to (h : K.Bd p x) : K.Bd p x.toMatrix := h

end

section
variable [∀ [Cur], SeminormedAddCommGroup E]
  {x y : ℋ (Matrix m n E)} {v w : ℋ (m → n → E)}

namespace Gauge.Dom

theorem el_of (hv : G.Dom v a) : G.Dom (Matrix.of v) a := hv

theorem el_at (h : G.Dom x a) (i : ℋ m) : G.Dom (x i) a :=
  h.mono_left (Ev.all (norm_le_pi_norm ..))

theorem el_tp (h : G.Dom x a) : G.Dom xᵀ a :=
  h.mono_left (Ev.all (Matrix.norm_transpose _).le)

theorem el_conjTP [∀ [Cur], StarAddMonoid E] [∀ [Cur], NormedStarGroup E]
    (h : G.Dom x a) : G.Dom xᴴ a :=
  h.mono_left (Ev.all (Matrix.norm_conjTranspose _).le)

theorem el_rows (h : ∀ i : m, G.Dom (x i) a) : G.Dom x a :=
  tuple h

end Gauge.Dom

namespace Gauge.Delta

theorem el_of (hv : G.Delta v w a) : G.Delta (Matrix.of v) (Matrix.of w) a := hv

theorem el_at (h : G.Delta x y a) (i : ℋ m) : G.Delta (x i) (y i) a :=
  h.dom.el_at i

theorem el_tp (h : G.Delta x y a) : G.Delta xᵀ yᵀ a :=
  h.dom.el_tp

theorem el_conjTP [∀ [Cur], StarAddMonoid E] [∀ [Cur], NormedStarGroup E]
    (h : G.Delta x y a) : G.Delta xᴴ yᴴ a :=
  h.dom.el_conjTP.congr (Ev.all (Matrix.conjTranspose_sub ..))

end Gauge.Delta

namespace Scale.Bd

theorem el_of (hv : K.Bd p v) : K.Bd p (Matrix.of v) := hv

theorem el_at (h : K.Bd p x) (i : ℋ m) : K.Bd p (x i) :=
  of_dom (h.dom.el_at i)

theorem el_tp (h : K.Bd p x) : K.Bd p xᵀ :=
  of_dom h.dom.el_tp

theorem el_conjTP [∀ [Cur], StarAddMonoid E] [∀ [Cur], NormedStarGroup E]
    (h : K.Bd p x) : K.Bd p xᴴ :=
  of_dom h.dom.el_conjTP

end Scale.Bd

-- Optional: descend to entries in Matrix.of rather than treating
-- its argument as a matrix-sized function.

theorem Gauge.Dom.el_of' (h : ∀ i j, G.Dom (v i j) a) :
    G.Dom (Matrix.of v) a :=
  tuple (fun i => tuple (h i))

theorem Gauge.Delta.el_of' (h : ∀ i j, G.Delta (v i j) (w i j) a) :
    G.Delta (Matrix.of v) (Matrix.of w) a :=
  Gauge.Dom.el_rows fun i => Dom.tuple (fun j => (h i j).dom)

theorem Scale.Bd.el_of' (h : ∀ i j, K.Bd p (v i j)) :
    K.Bd p (Matrix.of v) :=
  of_dom (Gauge.Dom.el_of' (fun i j => (h i j).dom))

end

variable [∀ [Cur], NonUnitalSeminormedRing E]

namespace Gauge.Dom

theorem el_mulVec {x : ℋ (Matrix m n E)} {y : ℋ (n → E)} (hx : G.Dom x a) (hy : G.Dom y b) :
    G.Dom (x *ᵥ y) (a * b) :=
  tuple (fun i => (hx.el_at i).dot hy)

theorem el_vecMul {x : ℋ (m → E)} {y : ℋ (Matrix m n E)} (hx : G.Dom x a) (hy : G.Dom y b) :
    G.Dom (x ᵥ* y) (a * b) :=
  tuple (fun j => hx.dot (hy.el_tp.el_at j))

theorem el_mul {x : ℋ (Matrix m n E)} {y : ℋ (Matrix n r E)} (hx : G.Dom x a) (hy : G.Dom y b) :
    G.Dom (x * y) (a * b) :=
  el_rows (fun i => (hx.el_at i).el_vecMul hy)

end Gauge.Dom

section
variable {x x' : ℋ (Matrix m n E)} {y y' : ℋ (n → E)}

theorem Scale.Bd.el_mulVec (hx : K.Bd p x) (hy : K.Bd q y) :
    K.Bd (p + q) (x *ᵥ y) :=
  of_dom_bd (.el_mulVec .self_norm .self_norm) (hx.norm.mul hy.norm)

namespace Gauge.Delta

theorem el_mulVec_left (hx : G.Delta x x' a) (hy : G.Dom y d) :
    G.Delta (x *ᵥ y) (x' *ᵥ y) (a * d) :=
  (hx.dom.el_mulVec hy).congr (Ev.all (Matrix.sub_mulVec ..))

theorem el_mulVec_right (hy : G.Delta y y' b) (hx : G.Dom x c) :
    G.Delta (x *ᵥ y) (x *ᵥ y') (c * b) :=
  (hx.el_mulVec hy.dom).congr (Ev.all (Matrix.mulVec_sub ..))

theorem el_mulVec (hx : G.Delta x x' a) (hy : G.Delta y y' b)
    (sx : G.Dom x c) (sy : G.Dom y' d) :
    G.Delta (x *ᵥ y) (x' *ᵥ y') (|c * b| ⊔ |a * d|) :=
  via (x *ᵥ y') (hy.el_mulVec_right sx) (hx.el_mulVec_left sy)

end Gauge.Delta
end

section
variable {x x' : ℋ (m → E)} {y y' : ℋ (Matrix m n E)}

theorem Scale.Bd.el_vecMul (hx : K.Bd p x) (hy : K.Bd q y) :
    K.Bd (p + q) (x ᵥ* y) :=
  of_dom_bd (.el_vecMul .self_norm .self_norm) (hx.norm.mul hy.norm)

namespace Gauge.Delta

theorem el_vecMul_left (hx : G.Delta x x' a) (hy : G.Dom y d) :
    G.Delta (x ᵥ* y) (x' ᵥ* y) (a * d) :=
  (hx.dom.el_vecMul hy).congr (Ev.all (Matrix.sub_vecMul ..))

theorem el_vecMul_right (hy : G.Delta y y' b) (hx : G.Dom x c) :
    G.Delta (x ᵥ* y) (x ᵥ* y') (c * b) :=
  (hx.el_vecMul hy.dom).congr (Ev.all (Matrix.vecMul_sub ..))

theorem el_vecMul (hx : G.Delta x x' a) (hy : G.Delta y y' b)
    (sx : G.Dom x c) (sy : G.Dom y' d) :
    G.Delta (x ᵥ* y) (x' ᵥ* y') (|c * b| ⊔ |a * d|) :=
  via (x ᵥ* y') (hy.el_vecMul_right sx) (hx.el_vecMul_left sy)

end Gauge.Delta
end

section
variable {x x' : ℋ (Matrix m n E)} {y y' : ℋ (Matrix n r E)}

theorem Scale.Bd.el_mul (hx : K.Bd p x) (hy : K.Bd q y) :
    K.Bd (p + q) (x * y) :=
  of_dom_bd (.el_mul .self_norm .self_norm) (hx.norm.mul hy.norm)

namespace Gauge.Delta

theorem el_mul_left (hx : G.Delta x x' a) (hy : G.Dom y d) :
    G.Delta (x * y) (x' * y) (a * d) :=
  (hx.dom.el_mul hy).congr (Ev.all (Matrix.sub_mul ..))

theorem el_mul_right (hy : G.Delta y y' b) (hx : G.Dom x c) :
    G.Delta (x * y) (x * y') (c * b) :=
  (hx.el_mul hy.dom).congr (Ev.all (Matrix.mul_sub ..))

theorem el_mul (hx : G.Delta x x' a) (hy : G.Delta y y' b)
    (sx : G.Dom x c) (sy : G.Dom y' d) :
    G.Delta (x * y) (x' * y') (|c * b| ⊔ |a * d|) :=
  via (x * y') (hy.el_mul_right sx) (hx.el_mul_left sy)

end Gauge.Delta
end

end

namespace MatrixEst

attribute [scoped est 1002]
  Gauge.Dom.el_to Gauge.Delta.el_to Scale.Bd.el_to
  Gauge.Dom.el_of Gauge.Delta.el_of Scale.Bd.el_of
  Gauge.Dom.el_tp Gauge.Delta.el_tp Scale.Bd.el_tp
  Gauge.Dom.el_conjTP Gauge.Delta.el_conjTP Scale.Bd.el_conjTP
  Gauge.Dom.el_mulVec Gauge.Delta.el_mulVec Scale.Bd.el_mulVec
  Gauge.Dom.el_vecMul Gauge.Delta.el_vecMul Scale.Bd.el_vecMul
  Gauge.Dom.el_mul Gauge.Delta.el_mul Scale.Bd.el_mul

attribute [scoped est 1003]
  Gauge.Delta.el_mulVec_left Gauge.Delta.el_mulVec_right
  Gauge.Delta.el_vecMul_left Gauge.Delta.el_vecMul_right
  Gauge.Delta.el_mul_left Gauge.Delta.el_mul_right

end MatrixEst

-- Also prefer evaluation rules treating the function as Matrix
-- when it can be one. Not recommended around Mat!

namespace MatrixEntries
attribute [scoped est 11] Gauge.Dom.el_at Gauge.Delta.el_at Scale.Bd.el_at
attribute [scoped est 1003] Gauge.Dom.el_of' Gauge.Delta.el_of' Scale.Bd.el_of'
end MatrixEntries

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
