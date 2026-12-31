module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal.SignEliminate

/-!
# Sign diagonalization: scaling and the trace calculation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Scale — Diagonalization: symplectic-style scaling

Wish to scale the two wave components reciprocally, by operators
x and y (of orders 1/2 and −1/2) which are mutual parametrices.
But we want an exactly invertible change.

Use a standard two-by-two trick from elementary matrix theory:
one has a word implementing such a scaling for exact reciprocal
pairs; use the same word for our approximate pair. To simplify
bookkeeping, we can afford several orders of slack in the resulting
errors by first polishing the approximate inverse.

-/

section

section
variable {A : Type} [Ring A] (x y : A)

def rem (x y : A) := 1 - x*y

def improve (x y : A) := y + y * rem x y

lemma rem_step : rem x (improve x y) = rem x y * rem x y := by
  rw [rem, improve, mul_add, ← mul_assoc]
  conv => rhs; lhs; rw [rem]
  rw [sub_mul, one_mul, ← sub_sub]; rfl

lemma commute_rem : y * rem x y = rem y x * y := by
  rw [rem, rem, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]

lemma step_rem : rem (improve x y) x = rem y x * rem y x := by
  rw [rem, improve, commute_rem, add_mul, mul_assoc]
  conv => rhs; rhs; rw [rem]
  rw [mul_sub, mul_one, ← sub_sub]; rfl

def refineY (x y : A) : ℕ → A
| 0 => y
| n+1 => improve x (refineY x y n)

def polished (x y : A) := refineY x y 5

def scale : (Mat A)ˣ where
  val := two (x + rem x y * x) (-rem x y) (rem y x) y
  inv := two y (rem y x) (-rem x y) (x + rem x y * x)
  val_inv := by
    ext i j
    cases i <;> cases j <;>
      simp only [mul_two, ff, ft, tf, tt, Matrix.one_apply, rem] <;>
      simp <;> noncomm_ring
  inv_val := by
    ext i j
    cases i <;> cases j <;>
      simp only [mul_two, ff, ft, tf, tt, Matrix.one_apply, rem] <;>
      simp <;> noncomm_ring

end

variable {n : ℕ} {I : Type} [Fintype I] {b : Budget} {k : ℕ}

structure Pair (b : Budget) (k : ℕ) (x y : Hy (S n I)) : Prop where
  large : Firm b k (1/2) x
  small : Firm b k (-(1/2)) y
  xy : Firm b k (-12) (rem x y)
  yx : Firm b k (-12) (rem y x)

variable [QuantAPI]

section
variable {x y : Hy (S n I)}

lemma improve_firm (hx : Firm b k (1/2) x) (hy : Firm b k (-(1/2)) y) :
    Firm b k (-(1/2)) (improve x y) :=
  hy.add (hy.mul (Firm.one.sub (hx.mul hy).order)).order

theorem polish (hx : Firm b k (1/2) x) (hy : Firm b k (-(1/2)) y)
    (hxy : Ps b (-1) (rem x y).val) (hyx : Ps b (-1) (rem y x).val) :
    Pair b k x (polished x y) ∧ Ps b (-(3/2)) ((polished x y).val - y.val) := by
  have aux (j : ℕ) :
      Firm b k (-(1/2)) (refineY x y j) ∧
      Ps b (-(3/2)) ((refineY x y j).val - y.val) ∧
      Ps b (-1) (rem x (refineY x y j)).val ∧
      Loose b k (-(2^j/2)) (rem x (refineY x y j)) ∧
      Loose b k (-(2^j/2)) (rem (refineY x y j) x) := by
    induction j with
    | zero =>
      simp only [refineY,sub_self,pow_zero]
      exact ⟨hy, Ps.zero, hxy, (Firm.one.sub (hx.mul hy).order).drop hxy.order,
        (Firm.one.sub (hy.mul hx).order).drop hyx.order⟩
    | succ j ih =>
      obtain ⟨a,c,d,e,f⟩ := ih
      simp only [refineY,rem_step,step_rem,pow_succ]
      refine ⟨improve_firm hx a, ?_, (d.comp d).order, (e.mul e).order, (f.mul f).order⟩
      simp only [improve,Stream.val_add,add_sub_right_comm]
      exact c.add (a.val.comp d).order
  obtain ⟨a,c,-,e,f⟩ := aux 5
  exact ⟨⟨hx,a,.of_loose e,.of_loose f⟩,c⟩
end

section
variable {T : Hy (Set ℝ)} {x y : Hy (ℝ → S n I)}

lemma Honest.polish (hx : Honest b T k x) (hy : Honest b T k y) :
    Honest b T k (fun t => polished (x t) (y t)) := by
  suffices ∀ j, Honest b T k (fun t => refineY (x t) (y t) j) from this 5
  intro j
  induction j with
  | zero => simp only [refineY]; exact hy
  | succ j ih =>
    simp only [refineY]
    exact ih.add (ih.mul (.sub .one (hx.mul ih)))

lemma Acts.scale (hx : Honest b T k x) (hy : Honest b T k y) :
    Acts b T k (fun t => scale (x t) (y t)) := by
  have a := Honest.one.sub (hx.mul hy)
  have c := Honest.one.sub (hy.mul hx)
  have d := hx.add (a.mul hx)
  exact ⟨.two d a.neg c hy, .two hy c a.neg d⟩

end

/-! ### Coarse entrywise comparisons -/

def Mass (b : Budget) (k : ℕ) (m : ℝ) (X : Hy (G n I)) :=
  ∀ i j, Firm b k m (X i j)

structure Approx (b : Budget) (k : ℕ) (m : ℝ) (X Y : Hy (G n I)) : Prop where
  target : Mass b k m Y
  error : Mass b k (m-10) (X-Y)

section
open scoped RealArith
variable {m r : ℝ} {X Y U V : Hy (G n I)}

lemma Firm.d {x : Hy (S n I)} (h : Firm b (k+1) m x) :
    Firm b k (m+1/2) x.d :=
  .of_loose (h.slope k (by omega))

namespace Mass

omit [QuantAPI] in
lemma cut (h : Mass b (k+1) m X) : Mass b k m X :=
  fun _ _ => (h _ _).cut

lemma d (h : Mass b (k+1) m X) : Mass b k (m+1/2) (D X) :=
  fun _ _ => (h _ _).d

lemma order (h : Mass b k m X) (hr : m ≤ r := by rarith) : Mass b k r X :=
  fun _ _ => (h _ _).order hr

lemma add (h : Mass b k m X) (g : Mass b k m Y) : Mass b k m (X+Y) :=
  fun _ _ => (h _ _).add (g _ _)

lemma mul (h : Mass b k m X) (g : Mass b k r Y) : Mass b k (m+r) (X*Y) := by
  intro i j
  simp only [mul_two]
  exact ((h _ _).mul (g _ _)).add ((h _ _).mul (g _ _))

omit [QuantAPI] in
lemma two {w x y z : Hy (S n I)}
    (a : Firm b k m w) (c : Firm b k m x) (d : Firm b k m y) (e : Firm b k m z) :
    Mass b k m (two w x y z) := by
  rintro (_|_) (_|_)
  exact a
  exact c
  exact d
  exact e

lemma same (h : Mass b k m X) : Approx b k m X X := by
  refine ⟨h, ?_⟩
  simp only [sub_self]
  exact fun _ _ => .zero

end Mass

namespace Approx

omit [QuantAPI] in
lemma cut (h : Approx b (k+1) m X Y) : Approx b k m X Y :=
  ⟨h.target.cut,h.error.cut⟩

lemma d (h : Approx b (k+1) m X Y) : Approx b k (m+1/2) (D X) (D Y) :=
  ⟨h.target.d, h.error.d.order⟩

lemma order (h : Approx b k m X Y) (hr : m ≤ r := by rarith) : Approx b k r X Y :=
  ⟨h.target.order hr, h.error.order (by rarith [hr])⟩

lemma actual (h : Approx b k m X Y) : Mass b k m X := by
  simpa only [add_sub_cancel] using h.target.add h.error.order

lemma add (h : Approx b k m X Y) (g : Approx b k m U V) :
    Approx b k m (X+U) (Y+V) := by
  refine ⟨h.target.add g.target, ?_⟩
  simp only [add_sub_add_comm]
  exact h.error.add g.error

lemma mul (h : Approx b k m X Y) (g : Approx b k r U V) :
    Approx b k (m+r) (X*U) (Y*V) := by
  refine ⟨h.target.mul g.target, ?_⟩
  have e {R : Type} [Ring R] (a c d f : R) :
      a*d-c*f = (a-c)*d+c*(d-f) := by rw [mul_sub,sub_mul]; abel
  simp only [e]
  exact (h.error.mul g.actual).order.add (h.target.mul g.error).order

end Approx

end

def diagonal {A : Type} [Zero A] (x y : A) := two x 0 0 y

variable {x y : Hy (S n I)}

lemma Pair.direct (h : Pair b k x y) :
    Approx b k (1/2) (scale x y).val (diagonal x y) := by
  refine ⟨.two h.large .zero .zero h.small.order, ?_⟩
  rintro (_|_) (_|_) <;>
    simp only [Matrix.sub_apply,scale,diagonal,ff,ft,tf,tt,
      sub_zero,sub_self,add_sub_cancel_left]
  exact (h.xy.mul h.large).order
  exact h.xy.neg.order
  exact h.yx.order
  exact .zero

lemma Pair.inverse (h : Pair b k x y) :
    Approx b k (1/2) ((scale x y)⁻¹).val (diagonal y x) := by
  refine ⟨.two h.small.order .zero .zero h.large, ?_⟩
  rintro (_|_) (_|_) <;>
    simp only [Matrix.sub_apply,scale, Units.inv_mk,diagonal,ff,ft,tf,tt,
      sub_zero,sub_self,add_sub_cancel_left]
  exact .zero
  exact h.yx.order
  exact h.xy.neg.order
  exact (h.xy.mul h.large).order

end

/-!
## Split — Diagonalization: splitting into two signs

Elementary identities for the constant change of basis after scaling.

-/

section

def ip (i : Bool) : ℂ := Complex.I * pol i

lemma ip_sq (i) : ip i * ip i = -1 := by
  cases i <;> simp [ip,pol]

lemma ip_not (i) : ip (!i) = -ip i := by simp [ip, pol_not]

section
variable {A : Type} [Ring A] [Algebra ℂ A]

local notation "h" => (1/2 : ℂ)

def splitEnc : Mat A :=
  .of fun i j => if j then h • ((-ip i) • 1) else h • 1

def splitDec : Mat A :=
  .of fun i j => if i then ip j • 1 else 1

lemma enc (i) : splitEnc i false = h • (1 : A) ∧
    splitEnc i true = h • ((-ip i) • (1 : A)) := ⟨rfl,rfl⟩

lemma dec (i) : splitDec false i = (1 : A) ∧
    splitDec true i = ip i • (1 : A) := ⟨rfl,rfl⟩

lemma enc_mul (V : Mat A) (i j) :
    (splitEnc (A := A) * V) i j = h • (V false j - ip i • V true j) := by
  simp only [mul_two, enc, smul_mul_assoc, one_mul, ← smul_add,
    neg_smul, neg_mul, sub_eq_add_neg]

lemma mul_dec (V : Mat A) (i j) :
    (V * splitDec (A := A)) i j = V i false + ip j • V i true := by
  simp only [mul_two, dec, mul_smul_comm, mul_one]

lemma double (x : A) : h • x + h • x = x := by
  rw [← add_smul, add_halves, one_smul]

def splitBasis : (Mat A)ˣ where
  val := splitEnc
  inv := splitDec
  val_inv := by
    ext i j
    simp only [enc_mul, dec, smul_smul, Matrix.one_apply]
    split
    · subst j
      rw [ip_sq, neg_one_smul, sub_neg_eq_add, smul_add, double]
    · have : j = !i := by cases i <;> cases j <;> first | contradiction | rfl
      rw [this, ip_not, mul_neg, ip_sq, neg_neg, one_smul, sub_self, smul_zero]
  inv_val := by
    have flip : ip true = -ip false := ip_not false
    ext i j
    rw [mul_two]
    cases i <;> cases j <;>
      simp only [enc, dec, Matrix.one_apply, smul_mul_assoc, one_mul,
        smul_comm (ip _) h, neg_smul, smul_neg]
    · rw [double, ite_eq_left trivial]
    · rw [flip, neg_smul, smul_neg, neg_neg, neg_add_cancel, ite_eq_right (by decide)]
    · rw [flip, neg_smul, smul_neg, add_neg_cancel, ite_eq_right (by decide)]
    · simp only [smul_smul (ip _) (ip _), ip_sq, neg_one_smul, smul_neg, neg_neg]
      rw [double, ite_eq_left trivial]

lemma split_change (V : Mat (Stream A)) :
    change splitBasis V =
    splitEnc (A := Stream A) * (V * splitDec (A := Stream A)) := by
  have : D (splitEnc (A := Stream A)) = 0 := by
    ext i j : 1
    cases j <;> simp [D_apply, enc]
  rw [change]
  change (D splitEnc + splitEnc (A := Stream A) * V) * splitDec (A := Stream A) = _
  rw [this, zero_add, mul_assoc]

/-- In particular, the antisymmetric pair of order-zero diagonal
terms ±u doesn't appear on the resulting diagonal. -/
lemma split_osc (d x u v l : Stream A) (i) :
    let osc := change splitBasis (two (d+u) x (v-x) (d-u+l))
    osc i i = d + ip i • x + h • (l - ip i • v) ∧
    osc i (!i) = u - h • (l + ip i • v) := by
  simp only [split_change, enc_mul, mul_dec, ff, ft, tf, tt, ip_not,
    neg_smul, smul_neg, smul_add, smul_sub, smul_smul (ip _) (ip _), ip_sq, one_smul]
  have hd := double d
  have hu := double u
  have hx := double (ip i • x)
  constructor
  · conv => rhs; rw [← hd, ← hx]
    abel
  · conv => rhs; rw [← hu]
    abel

def initial (x y d : A) : (Mat A)ˣ :=
  splitBasis (A := A) * (scale x y * shear true (-d))

def encoder (x y d : A) : Mat A :=
  splitEnc (A := A) * (diagonal x y * two 1 0 (-d) 1)

def decoder (x y d : A) : Mat A :=
  two 1 0 d 1 * diagonal y x * splitDec (A := A)

lemma encoder_apply (x y d : A) (i) :
    encoder x y d i false = h • (x + ip i • (y*d)) ∧
    encoder x y d i true = h • (-(ip i • y)) := by
  rw [encoder, enc_mul, enc_mul]
  simp [mul_two, diagonal]

lemma decoder_apply (x y d : A) (i) :
    decoder x y d false i = y ∧
    decoder x y d true i = d*y + ip i • x := by
  rw [decoder, mul_dec, mul_dec]
  simp [mul_two, diagonal]

end

variable {n : ℕ} {I : Type} [Fintype I] [QuantAPI] {b : Budget} {k : ℕ}

lemma Acts.initial {T : Hy (Set ℝ)} {x y d : Hy (ℝ → S n I)}
    (hx : Honest b T k x) (hy : Honest b T k y) (hd : Honest b T k d) :
    Acts b T k (fun t => initial (x t) (y t) (d t)) := by
  have hs : Acts b T k (fun _ => splitBasis) (n := n) (I := I) := by
    constructor
    · rintro _ (_|_)
      exact .smul .one _
      exact .smul (.smul .one _) _
    · rintro (_|_) _
      exact .one
      exact .smul .one _
  exact hs.mul ((scale hx hy).mul (.shear true hd.neg))

lemma enc_mass : Mass b k 0 splitEnc (n := n) (I := I) := by
  rintro _ (_|_)
  exact .smul .one _
  exact .smul (.smul .one _) _

lemma dec_mass : Mass b k 0 splitDec (n := n) (I := I) := by
  rintro (_|_) _
  exact .one
  exact .smul .one _

lemma Mass.split {m : ℝ} {V : Hy (G n I)} (h : Mass b k m V) :
    Mass b k m (change splitBasis V) := by
  simp only [split_change]
  exact (enc_mass.mul (h.mul dec_mass)).order

variable {x y d : Hy (S n I)}

lemma Pair.encoder (h : Pair b k x y) (hd : Firm b k 1 d) :
    Approx b k 2 (initial x y d).val (encoder x y d) := by
  have hs : Mass b k 1 (two 1 0 (-d) 1) :=
    .two Firm.one.order .zero hd.neg Firm.one.order
  exact (enc_mass.same.mul (h.direct.mul hs.same)).order

lemma Pair.decoder (h : Pair b k x y) (hd : Firm b k 1 d) :
    Approx b k 2 ((initial x y d)⁻¹).val (decoder x y d) := by
  have hs : Mass b k 1 (two 1 0 d 1) :=
    .two Firm.one.order .zero hd Firm.one.order
  simp only [initial, mul_inv_rev, Units.val_mul, se, neg_neg]
  exact ((hs.same.mul h.inverse).mul dec_mass.same).order

lemma Mass.split_sub {m : ℝ} {V W : Hy (G n I)} (h : Mass b k m (V - W)) :
    Mass b k m (change splitBasis V - change splitBasis W) := by
  simpa only [split_change, sub_mul, mul_sub] using h.split

end

/-!
## Trace — Diagonalization: the subprincipal trace cancellation

Before splitting into signs we scale the centered variables by x,y
(mutual parametrices, principal parts √H and 1/√H).
This transforms the centered wave matrix

    [      d       1    ]
    [   f − x⁴    d + l ]

into (modulo lower order)

    [    d + u      x²     ]
    [   v − x²   d − u + l ]

where v = y f y, u = (x' + [x,d]) y. Here d is transport by the shift;
f,l have orders 1,0 after principal cancellations. The opposite u
terms won't contribute to diagonal sign transport, so we never even
need to compute their symbols. Reciprocal identities make most of
the computation purely algebraic.

This file proves that calculation in filtered form and the initial
reduction for high-order elimination modulo symbol computations.

-/

section

section
variable {A : Type} [Ring A]

def center (x d l f : A) : Mat A :=
  two d 1 (f - (x*x)*(x*x)) (d+l)

def delta (x d : Stream A) := x.d + (x*d - d*x)

def scaled (x y d l f : Stream A) : Mat (Stream A) :=
  (D (diagonal x y) + diagonal x y * center x d l f) * diagonal y x

def model (x y d l f : Stream A) : Mat (Stream A) :=
  two (d + delta x d * y) (x*x) (y*f*y - x*x) (d - delta x d * y + l)

def desired [Algebra ℂ A] (x y d l f : A) (i : Bool) :=
  d + ip i • (x*x) + (1/2 : ℂ) • (l - ip i • (y*f*y))

variable (x y d l f : Stream A)

lemma scaled_eq : scaled x y d l f =
    two ((x.d + x*d)*y) (x*x) (y*(f-(x*x)*(x*x))*y) ((y.d + y*(d+l))*x) := by
  ext i j : 1
  cases i <;> cases j <;> simp [scaled, mul_two, D_apply, diagonal, center]

lemma scaled_error : scaled x y d l f - model x y d l f =
    two (-(d * rem x y)) 0
      ((x*x) * rem x y + rem y x * (x*x)*(x*y))
      ((y*l - l*y)*x - (y*delta x d - delta x d*y) -
        ((rem y x).d + rem y x*d + l * rem y x)) := by
  rw [scaled_eq, model]
  ext i j : 1
  cases i <;> cases j <;>
    simp only [Matrix.sub_apply, ff, ft, tf, tt, rem, delta,
      Stream.d_sub, Stream.d_one, Stream.d_mul, add_mul, mul_add,
      sub_mul, mul_sub, mul_one, one_mul, mul_assoc] <;> abel

lemma model_diag [Algebra ℂ A] (i) :
    change splitBasis (model x y d l f) i i = desired x y d l f i :=
  (split_osc ..).1

lemma model_off [Algebra ℂ A] (i) :
    change splitBasis (model x y d l f) i (!i) =
    delta x d * y - (1/2 : ℂ) • (l + ip i • (y*f*y)) :=
  (split_osc ..).2

end

variable {n : ℕ} {I : Type} [Fintype I] {b : Budget} {k : ℕ}

structure Centered (b : Budget) (k : ℕ) (x y d l f : Hy (S n I)) : Prop where
  pair : Pair b (k+1) x y
  drift : Firm b k 1 d
  lWide : Firm b k 1 l
  fWide : Firm b k 2 f
  lVal : Ps b 0 l.val
  fVal : Ps b 1 f.val
  deltaVal : Ps b (1/2) (delta x d).val
  commute (m : ℝ) (w : Hy (S n I)) : Ps b m w.val →
    Ps b (-(1/2) + m - 99/100) (y*w - w*y).val

lemma Firm.atZero {m : ℝ} {x : Hy (S n I)} (h : Ps b m x.val) :
    Firm b 0 m x := ⟨h, fun _ hj => by omega⟩

variable [QuantAPI]

namespace Centered
variable {x y d l f : Hy (S n I)} (h : Centered b k x y d l f)
include h

lemma center_mass : Mass b k 2 (center x d l f) := by
  have hx := h.pair.large.cut (Nat.le_succ k)
  have xx := hx.mul hx
  exact .two h.drift.order Firm.one.order (h.fWide.sub (xx.mul xx).order)
    (h.drift.add h.lWide).order

lemma compare :
    Approx b k 3 (change (scale x y) (center x d l f)) (scaled x y d l f) :=
  (((h.pair.direct.d.order).add (h.pair.direct.cut.mul h.center_mass.same)).mul
    h.pair.inverse.cut).order

lemma scaled_mass : Mass b k 1 (scaled x y d l f) := by
  have hx := h.pair.large.cut (Nat.le_succ k)
  have hy := h.pair.small.cut (Nat.le_succ k)
  have xx := hx.mul hx
  simp only [scaled_eq]
  exact .two
    ((h.pair.large.d.order.add (hx.mul h.drift)).mul hy).order
    xx.order
    ((hy.mul (h.fWide.sub (xx.mul xx).order)).mul hy).order
    ((h.pair.small.d.order.add (hy.mul (h.drift.add h.lWide))).mul hx).order

lemma actual_mass : Mass b k 1 (change (scale x y) (center x d l f)) := by
  simpa only [add_sub_cancel] using h.scaled_mass.add h.compare.error.order

lemma error : Mass b 0 (-98/100) (scaled x y d l f - model x y d l f) := by
  have hx := h.pair.large.cut (Nat.zero_le _)
  have hy := h.pair.small.cut (Nat.zero_le _)
  have hr := h.pair.xy.cut (Nat.zero_le _)
  have hs := h.pair.yx.cut (Nat.zero_le _)
  have xx := hx.mul hx
  have cl := Firm.atZero (h.commute 0 l h.lVal)
  have cd := Firm.atZero (h.commute (1/2) (delta x d) h.deltaVal)
  simp only [scaled_error]
  exact .two (h.drift.cut.mul hr).neg.order .zero
    ((xx.mul hr).order.add ((hs.mul xx).mul (hx.mul hy)).order)
    (((cl.mul hx).order.sub cd.order).sub
      ((h.pair.yx.d.cut.order.add (hs.mul h.drift.cut).order).add
        (h.lWide.cut.mul hs).order))

lemma signed_error :
    Mass b 0 (-98/100) (change splitBasis (change (scale x y) (center x d l f)) -
      change splitBasis (model x y d l f)) := by
  apply Mass.split_sub
  have coarse : Mass b 0 (3 - 10) (change (scale x y) (center x d l f) -
      scaled x y d l f) :=
    fun _ _ => (h.compare.error _ _).cut
  simpa only [sub_add_sub_cancel] using coarse.order.add h.error

lemma model_leak (i) :
    Firm b 0 0 (change splitBasis (model x y d l f) i (!i)) := by
  have hy := h.pair.small.cut (Nat.zero_le _)
  have v : Firm b 0 0 (y*f*y) := ((hy.mul (.atZero h.fVal)).mul hy).order
  have u := (Firm.atZero (x := delta x d) h.deltaVal).mul hy
  simp only [model_off]
  exact u.order.sub (((Firm.atZero (x := l) h.lVal).add (v.smul _)).smul _)

lemma reduced [DecidableEq I] {w : Hy (WC n I)} {r : Hy (Bool → MSym n I I)}
    (hg : ∀ i, SingleGen b (w.p i) (r i) (desired x y d l f i).val true) :
    Reduced b k w r (1/2)
      (change splitBasis (change (scale x y) (center x d l f))) := by
  have wide := h.actual_mass.split
  refine Reduced.seed ⟨?_,fun _ => wide _ _⟩ (fun _ => wide _ _) ?_
  · intro i
    have e := (h.signed_error i i).val
    simp only [Matrix.sub_apply,model_diag,Stream.val_sub] at e
    refine { hg i with quant := ?_ }
    simpa only [add_sub_cancel] using (hg i).quant.addPs e
  · intro i
    have e := h.signed_error i (!i)
    simp only [Matrix.sub_apply] at e
    simpa only [add_sub_cancel] using ((h.model_leak i).add e.order).val

end Centered

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Diagonal
