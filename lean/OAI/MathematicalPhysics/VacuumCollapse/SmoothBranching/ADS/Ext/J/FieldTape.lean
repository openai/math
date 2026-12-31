module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldLaws

/-!
# Penrose tape estimates

Accuracy of the oscillator approximation for a stationary pilot in
a Penrose chart (ADS jbelt, demit; F E12/E2). In addition to
prices for the errors, we use

* two widths (radial, angular), for approximation by **radial
  polynomials** to arbitrary accuracy with controlled degrees;
* a comparison through both signs of dilation, for second-order
  accuracy on even corrections by reflection;
* corresponding estimates in the site frames.

Thus we can work with the actual linearization and interaction
coefficients at these backgrounds, still using the spectral gap,
reflection and finite-band mechanisms.

See `ProfileTheory` for application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

section ZoomSection
variable [Zoom]

/-! ## Two widths -/

/-- Stationary with widths `r` (normal) and `w` (angular). -/
structure Sleeve {A B : Type} [Arcs A] [Reps A B] (r w : ℝ) (f : K4 → A) : Prop where
  still : Still f
  lifts : Lifts f
  hol (x s : K) : Hol (onSlice f) (disc r x ×ˢ disc w s)

namespace Rest

/-- Uniform background at the two widths (for band operations). -/
structure Coat (G : Rest) (r w : ℝ) : Prop extends Valid G where
  sleeve : Sleeve r w G.g

/-- Rules for `Coat`. -/
structure CoatLaw (G : Rest) (r w : ℝ) : Prop where
  gc : Sleeve r w G.gc
  mu : Sleeve r w G.mu
  mu_inv : Sleeve r w (fun X => (G.mu X)⁻¹)
  inv : Sleeve r w (fun X => (G.gc X)⁻¹)
  base : Sleeve r w G.base
  site {p : Plane} (hp : p.Valid w) {y} (hy : Price (r-w) y) :
    (G.site p y).Coat r w

end Rest

/-! ## Prices

At a dilation of price `b`, through normal extent `R` in costs,
we use tapes with per-step gain `b - R - 6*w`. For example on
the unit-radius belt (R = 0) the errors in coefficients are
priced at least `b - 6*w` and the even errors at least `2*(b - 6*w)`.
-/

set_option genSizeOf false
set_option genInjectivity false

/-- Through the three samples (center, plus, minus), a price
with an extra step gained at either wing and two steps in
the even defect. -/
structure Bridge {A : Type} [Sub A] [Add A] [Prices A] (p step : ℝ) (c x y : A) :
    Prop where
  center : Price p c
  plus : Price p x
  minus : Price p y
  gap : Price (p + step) (x - c)
  gap' : Price (p + step) (y - c)
  even : Price (p + 2 * step) ((x - c) + (y - c))

namespace Rest

/-- Comparisons at a point, with extent cost `R` and the given step size.
See also `Invoice.Coeff.bridge` e.g. for coefficients of L and D2. -/
structure Tape (R step : ℝ) (F G H : Rest) (X : K4) : Prop where
  g : Bridge (-6*R) step (F.g X) (G.g X) (H.g X)
  gc : Bridge (-6*R) step (F.gc X) (G.gc X) (H.gc X)
  lam : Bridge 0 step F.lam G.lam H.lam
  mu : Bridge 0 step (F.mu X) (G.mu X) (H.mu X)
  mu_inv : Bridge 0 step (F.mu X)⁻¹ (G.mu X)⁻¹ (H.mu X)⁻¹
  inv : Bridge (-18*R) step (F.gc X)⁻¹ (G.gc X)⁻¹ (H.gc X)⁻¹
  base : Bridge (-6*R) step (F.base X) (G.base X) (H.base X)

/-- Local price information for a rest. -/
structure CostAt (G : Rest) (w e : ℝ) (X : K4) : Prop where
  hol : Hol G.g (disc w X)
  value : ∀ Y ∈ disc w X, Price (-e) (G.g Y)
  lam : Price (-e) G.lam

/-- Local price rules at a valid background, useful also when comparing
different pilots. -/
structure CostLaw (G : Rest) : Prop where
  det (X) : ExactPrice 0 (G.gc X).det
  mu (X) : ExactPrice 0 (G.mu X)
  price_base {w e X} (hw : 0 ≤ w) (he : 0 ≤ e) (h : G.CostAt w e X) :
    Price (-e - 2*w) (G.base X)
  price_base_sub {H : Rest} (hv : H.Valid)
    {w e X} (hw : 0 ≤ w) (he : 0 ≤ e) (h : G.CostAt w e X) (k : H.CostAt w e X)
    {q} (d : ∀ Y ∈ disc w X, Price q (G.g Y - H.g Y))
    (l : Price q (G.lam - H.lam)) :
    Price (q - 3*e - 2*w) (G.base X - H.base X)

end Rest

/-- Tapes from a valid plane, at geometry cost `w`. -/
structure TapeLaw (p : Plane) (w : ℝ) : Prop where
  -- The plane itself
  coat (r) : p.rest.Coat r w
  site (y) : p.rest.site p y = p.rest
  tape {R} (hR : 0 ≤ R) {X : K4} (hx : Price (-R) (X 2)) (step) :
    Rest.Tape R step p.rest p.rest p.rest X
  sleeve_jac (r y) : Sleeve r w (Cal.Jac (p.site y))
  sleeve_inv_jac (r y) : Sleeve r w (fun X => (Cal.Jac (p.site y) X)⁻¹)
  price_jac {R} (hR : 0 ≤ R) {y} (hy : Price (-R) y)
    {X} (hx : Price (-R) ((X : K4) 2)) : Price (-2*R) (Cal.Jac (p.site y) X)
  price_inv_jac {R} (hR : 0 ≤ R) {y} (hy : Price (-R) y)
    {X} (hx : Price (-R) ((X : K4) 2)) : Price (-2*R) ((Cal.Jac (p.site y) X)⁻¹)
  -- The pilot
  coat_pen {a G} (h : Pilot p w a G) {b d} (hd : ExactPrice b d) :
    (G.pen d).Coat (w-b) w
  global_pen {a G} (h : Pilot p w a G) {b d} (hb : 0 ≤ b) (hd : ExactPrice b d) :
    Price (-2*b) (G.pen d).g
  tape_pen {a G} (h : Pilot p w a G) {b d} (hd : ExactPrice b d) (hb : b ≤ a)
    {R} (hR : 0 ≤ R) (hr : R + 6*w < b)
    {X : K4} (hx : Price (-R) (X 2)) :
    Rest.Tape R (b-R-6*w) p.rest (G.pen d) (G.pen (-d)) X
  tape_site {a G} (h : Pilot p w a G) {b d} (hd : ExactPrice b d) (hb : b ≤ a)
    {R} (hR : 0 ≤ R) (hr : R + 6*w < b)
    {y} (hy : Price (-R) y) {X : K4} (hx : Price (-R) (X 2)) :
    Rest.Tape R (b-R-6*w) p.rest ((G.pen d).site p y) ((G.pen (-d)).site p y) X

/-! ## Three-price algebra

Use reflection bridges to propagate prices through polynomial
expressions, in particular the coefficient recipes of the linear and
bilinear Einstein operators. We also recover ordinary Lipschitz prices
from the bridge rules.
-/

end ZoomSection

namespace Bridge

variable {A : Type} [Prices A]
variable {p q s : ℝ} {a x y : A}

section
variable [Sub A] [Add A]

theorem mono (h : Bridge p s a x y) (hle : q ≤ p) : Bridge q s a x y :=
  ⟨h.center.mono hle, h.plus.mono hle, h.minus.mono hle,
    h.gap.mono (add_le_add_left hle _), h.gap'.mono (add_le_add_left hle _),
    h.even.mono (add_le_add_left hle _)⟩

theorem mono_step (h : Bridge p s a x y) (hle : q ≤ s) : Bridge p q a x y :=
  ⟨h.center, h.plus, h.minus,
    h.gap.mono (add_le_add_right hle _), h.gap'.mono (add_le_add_right hle _),
    h.even.mono (by linarith only [hle])⟩

end

section
variable {ι : Type} {E : ι → Type} [∀ i, Prices (E i)] [∀ i, Sub (E i)] [∀ i, Add (E i)]
variable {a x y : ∀ i, E i}

theorem pi (h : ∀ i, Bridge p s (a i) (x i) (y i)) : Bridge p s a x y :=
  ⟨fun i => (h i).center, fun i => (h i).plus, fun i => (h i).minus,
   fun i => (h i).gap, fun i => (h i).gap', fun i => (h i).even⟩

theorem apply (h : Bridge p s a x y) (i : ι) : Bridge p s (a i) (x i) (y i) :=
  ⟨h.center.apply i, h.plus.apply i, h.minus.apply i, h.gap.apply i, h.gap'.apply i, h.even.apply i⟩
end

section
variable {m n : Type} [Sub A] [Add A] {a x y : Matrix m n A}

theorem matrix (h : ∀ i j, Bridge p s (a i j) (x i j) (y i j)) : Bridge p s a x y :=
  pi (a := fun i j => a i j) (x := fun i j => x i j) (y := fun i j => y i j)
    fun i => pi (h i)

theorem entry (h : Bridge p s a x y) (i : m) (j : n) : Bridge p s (a i j) (x i j) (y i j) :=
  (apply (a := fun i j => a i j) (x := fun i j => x i j) (y := fun i j => y i j) h i).apply j
end

section
variable [AddCommGroup A] [PriceGroup A]
variable {b u v : A}

theorem constant (h : Price p a) : Bridge p s a a a := by
  refine ⟨h,h,h,?_,?_,?_⟩ <;> simp

theorem zero : Bridge p s (0 : A) 0 0 := constant .zero

theorem one [One A] [PriceOne A] : Bridge 0 s (1 : A) 1 1 := constant .one

theorem reflect (ha : Price p a) (hx : Price p x) (d : Price (p+s) (x-a)) :
    Bridge p s a x (a-x+a) := by
  refine ⟨ha,hx,(ha.sub hx).add ha,d,?_,?_⟩
  · rwa [add_sub_cancel_right, ← neg_sub, price_neg_iff]
  · rw [add_sub_cancel_right, sub_add_sub_cancel]
    simp

theorem neg (h : Bridge p s a x y) : Bridge p s (-a) (-x) (-y) := by
  refine ⟨h.center.neg, h.plus.neg, h.minus.neg, ?_, ?_, ?_⟩
  · convert h.gap.neg using 1
    abel
  · convert h.gap'.neg using 1
    abel
  · convert h.even.neg using 1
    abel

theorem add (h : Bridge p s a x y) (k : Bridge p s b u v) :
    Bridge p s (a+b) (x+u) (y+v) := by
  refine ⟨h.center.add k.center, h.plus.add k.plus, h.minus.add k.minus, ?_, ?_, ?_⟩
  · convert h.gap.add k.gap using 1
    abel
  · convert h.gap'.add k.gap' using 1
    abel
  · convert h.even.add k.even using 1
    abel

theorem sub (h : Bridge p s a x y) (k : Bridge p s b u v) :
    Bridge p s (a-b) (x-u) (y-v) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type*} {t : Finset ι} {a x y : ι → A}
    (h : ∀ i ∈ t, Bridge p s (a i) (x i) (y i)) :
    Bridge p s (∑ i ∈ t, a i) (∑ i ∈ t, x i) (∑ i ∈ t, y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (p := p) (s := s) (A := A))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem smul {R : Type} [Ring R] [Prices R] [Module R A] [PriceSMul R A]
    {b u v : R} (h : Bridge p s b u v) (k : Bridge q s a x y) :
    Bridge (p+q) s (b • a) (u • x) (v • y) := by
  refine ⟨h.center.smul k.center, h.plus.smul k.plus, h.minus.smul k.minus, ?_, ?_, ?_⟩
  · rw [show u • x - b • a = (u-b) • x + b • (x-a) by rw [sub_smul, smul_sub]; abel]
    exact ((h.gap.smul k.plus).mono (by linarith only)).add
      ((h.center.smul k.gap).mono (by linarith only))
  · rw [show v • y - b • a = (v-b) • y + b • (y-a) by rw [sub_smul, smul_sub]; abel]
    exact ((h.gap'.smul k.minus).mono (by linarith only)).add
      ((h.center.smul k.gap').mono (by linarith only))
  · rw [show (u • x - b • a) + (v • y - b • a) =
        ((u-b) + (v-b)) • a + b • ((x-a)+(y-a)) + (u-b) • (x-a) + (v-b) • (y-a) by
      simp only [add_smul, smul_add, sub_smul, smul_sub]; abel]
    refine Price.add (Price.add (Price.add ((h.even.smul k.center).mono ?_)
      ((h.center.smul k.even).mono ?_)) ((h.gap.smul k.gap).mono ?_))
      ((h.gap'.smul k.gap').mono ?_) <;> linarith only

end

theorem mul [Ring A] [PriceGroup A] [PriceMul A] {b u v : A}
    (h : Bridge p s a x y) (k : Bridge q s b u v) :
    Bridge (p+q) s (a*b) (x*u) (y*v) :=
  h.smul k

end Bridge

namespace Invoice.Coeff

variable [Zoom] {p q s : ℝ} {d n : ℕ}
variable {a x y : Base KC} {f : Base KC → KC}

theorem bridge (hf : Coeff d n f) (hp : p ≤ 0) (h : Bridge p s a x y) :
    Bridge (n*p) s (f a) (f x) (f y) := by
  induction hf with
  | atom i =>
    rw [Nat.cast_one, one_mul]
    exact h.apply i
  | zero => exact .zero
  | one =>
    rw [Nat.cast_zero, zero_mul]
    exact .one
  | half =>
    rw [Nat.cast_zero, zero_mul]
    apply Bridge.constant
    unfold EE.half
    simpa only [map_inv₀, map_ofNat] using Price.complex (2⁻¹)
  | mono _ hle ih =>
    exact ih.mono (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hle) hp)
  | neg _ ih => exact ih.neg
  | add _ _ i j => exact i.add j
  | mul _ _ i j =>
    rw [Nat.cast_add, add_mul]
    exact i.mul j

theorem price (hf : Coeff d n f) (hp : p ≤ 0) (ha : Price p a) : Price (n*p) (f a) :=
  (hf.bridge (s := 0) hp (.constant ha)).center

theorem price_sub (hf : Coeff d n f) (hp : p ≤ 0)
    (hx : Price p x) (hy : Price p y) (h : Price q (x - y)) :
    Price (n*p + (q-p)) (f x - f y) :=
  (hf.bridge hp (.reflect hy hx (h.mono (by linarith only)))).gap

end Invoice.Coeff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
