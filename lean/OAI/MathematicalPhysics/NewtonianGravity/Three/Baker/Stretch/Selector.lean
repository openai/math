module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Trace
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Three.NC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Runs.RawQRuns
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges

/-!
# Polynomial selectors (§CJ)

## Polynomial testing in an occupied pair: exact algebra of lifts

Part of the threshold-test construction in Block CJ. Similar to
the manuscript's polarization of shears. Here we only have to
synthesize *univariate* polynomials in one distinguished coordinate;
we also need them times a linear or quadratic function on the second
(work) pair.

We do arithmetic by shifting a work coordinate by the desired
function of the distinguished one. These shifts can be multiplied:
conjugate the elementary cubic by shifts to form
`(X ± f ± g)^3`, then polarize to obtain `Xfg`. All four
shears are in common isotropic variables and so add exactly.
The work pair need not be blank. The following pages give quantitative
control using a scale hierarchy.

Here we check the identities including the central term. We just
carry formal derivatives (as value/derivative pairs, or triples
for Hamiltonians in two variables); no calculus needed. In
particular the goodness of our lifts will follow because we
synthesize them out of elementary lifts.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

open NC

variable {d : ℕ}
variable {a b : Axis d}

/-- A univariate germ (value, slope). -/
abbrev Germ := ℂ → ℂ × ℂ

def cn (c : ℂ) : Germ := fun _ => (c, 0)
def idG : Germ := fun u => (u, 1)

def sc (c : ℂ) (f : Germ) : Germ := fun u => (c * (f u).1, c * (f u).2)
def pr (f g : Germ) : Germ := fun u =>
  ((f u).1 * (g u).1, (f u).2 * (g u).1 + (f u).1 * (g u).2)

def halfSq : Germ := fun u => (u ^ 2 / 2, u)
def thirdCube : Germ := fun u => (u ^ 3 / 3, u ^ 2)

/-- Two-variable (value, slope in u, slope in x). -/
abbrev Kernel := ℂ → ℂ → ℂ × ℂ × ℂ

def grad (a b : Axis d) (F : Kernel) (u x : ℂ) : Phase d :=
  (F u x).2.1 • a.vec + (F u x).2.2 • b.vec

def flow (a b : Axis d) (F : Kernel) (z : Phase d) : Phase d :=
  z + grad a b F (z a) (z b)

def centerK (F : Kernel) (u x : ℂ) : ℂ :=
  (F u x).1 - (u * (F u x).2.1 + x * (F u x).2.2) / 2

section
variable (h : a.pair ≠ b.pair) (F G : Kernel) (z : Phase d)
include h

theorem flow_first : flow a b F z a = z a := by
  simp [flow, grad, Axis.vec_of_ne h.symm]

theorem flow_second : flow a b F z b = z b := by
  simp [flow, grad, Axis.vec_of_ne h]

theorem flow_add : flow a b G (flow a b F z) = flow a b (F + G) z := by
  rw [flow, flow_first h, flow_second h, flow, flow, add_assoc]
  unfold grad
  simp only [Pi.add_apply, Prod.snd_add, Prod.fst_add, add_smul]
  rw [add_add_add_comm (_ • _) (_ • _)]

omit h in
theorem flow_zero : flow a b 0 z = z := by simp [flow, grad]

def iso (h : a.pair ≠ b.pair) (F : Kernel) : Lift d ℂ where
  f := ⟨flow a b F, flow a b (-F),
    fun z => by rw [flow_add h, add_neg_cancel, flow_zero],
    fun z => by rw [flow_add h, neg_add_cancel, flow_zero]⟩
  k z := centerK F (z a) (z b)

theorem iso_f : (iso h F).f z = flow a b F z := rfl

theorem iso_k : (iso h F).k z = centerK F (z a) (z b) := rfl

theorem iso_first : (iso h F).f z a = z a := flow_first h F z

theorem iso_second : (iso h F).f z b = z b := flow_second h F z

theorem iso_mate :
    (iso h F).f z (mate b) = z (mate b) + (F (z a) (z b)).2.2 * b.sign := by
  simp [iso_f, flow, grad, Axis.vec_of_ne (other h)]

theorem iso_add : iso h (F + G) = iso h G * iso h F := by
  apply Lift.ext (fun z => (flow_add h F G z).symm)
  intro z
  rw [Lift.k_mul, iso_k, iso_k, iso_k, iso_first, iso_second]
  simp only [centerK, Pi.add_apply, Prod.snd_add, Prod.fst_add]
  ring

theorem iso_zero : iso h 0 = 1 := by
  apply Lift.ext flow_zero
  simp [iso_k, centerK]

theorem iso_neg : iso h (-F) = (iso h F)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← iso_add, add_neg_cancel, iso_zero])

theorem iso_comm : Commute (iso h F) (iso h G) := by
  unfold Commute SemiconjBy
  rw [← iso_add, ← iso_add, add_comm]

end

/-- Scalar function in the first coordinate. -/
def single (f : Germ) : Kernel := fun u _ => ((f u).1, (f u).2, 0)

/-- Scalar function in the second coordinate. -/
def right (g : Germ) : Kernel := fun _ x => ((g x).1, 0, (g x).2)

/-- Linear coupling, used to increment a partner by a function. -/
def shift (f : Germ) : Kernel := fun u x => ((f u).1 * x, (f u).2 * x, (f u).1)

/-- Quadratic coupling. -/
def square (f : Germ) : Kernel := fun u x =>
  ((f u).1 * (x ^ (2 : ℕ) / 2), (f u).2 * (x ^ (2 : ℕ) / 2), (f u).1 * x)

/-- Function on the second coordinate shifted by a function of the first. -/
def pushed (f g : Germ) : Kernel := fun u x =>
  let p := g (x + (f u).1)
  (p.1, (f u).2 * p.2, p.2)

theorem single_add (f g : Germ) : single (f + g) = single f + single g := by
  funext u x
  exact Prod.ext rfl (Prod.ext rfl (add_zero 0).symm)

theorem shift_add (f g : Germ) : shift (f + g) = shift f + shift g := by
  funext u x
  exact Prod.ext (add_mul _ _ _) (Prod.ext (add_mul _ _ _) rfl)

theorem shift_neg (f : Germ) : shift (-f) = -shift f := by
  funext u x
  exact Prod.ext (neg_mul _ _) (Prod.ext (neg_mul _ _) rfl)

/-- Push the value of `b` forward by `f`. -/
def bias (h : a.pair ≠ b.pair) (f : Germ) : Lift d ℂ :=
  iso (other h) (shift (sc (mate b).sign f))

section
variable (h : a.pair ≠ b.pair) (f g : Germ)

private theorem sign_cross (b : Axis d) : (mate b).sign * b.sign = (-1 : ℂ) := by
  rw [sign_mate, neg_mul, sign_mul_self]

theorem bias_second (z : Phase d) :
    (bias h f).f z b = z b + (f (z a)).1 := by
  have he := iso_mate (other h) (shift (sc (mate b).sign f)) z
  rw [mate_mate] at he
  rw [bias, he, shift, sc]
  dsimp only
  rw [mul_comm _ (f (z a)).1, mul_assoc, sign_mul_self, mul_one]

theorem iso_pushed :
    iso h (pushed f g) = (bias h f)⁻¹ * (iso h (right g) * bias h f) := by
  rw [eq_inv_mul_iff_mul_eq]
  apply Lift.ext
  · intro z
    rw [Lift.f_mul, Lift.f_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    conv => rhs; rw [iso_f, flow, bias_second, bias, iso_first]
    rw [bias, iso_f, flow, iso_first, iso_mate, iso_f, iso_f, flow, flow]
    funext i
    simp only [grad, shift, right, pushed, sc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a.vec i * (f (z a)).2 * (g (z b + (f (z a)).1)).2 * sign_cross b
  · intro z
    rw [Lift.k_mul, Lift.k_mul]
    conv => rhs; rw [iso_k, bias_second, bias, iso_first]
    rw [bias, iso_k, iso_k, iso_first, iso_mate, iso_k]
    simp only [centerK, shift, right, pushed, sc]
    linear_combination
      ((f (z a)).1 - z a * (f (z a)).2) / 2 * (g (z b + (f (z a)).1)).2 * sign_cross b

end

/-! ### Recognizing elementary gates -/

section
variable (h : a.pair ≠ b.pair) (t : ℂ)

theorem single_right (f : Germ) :
    iso h (single f) = iso h.symm (right f) := by
  apply Lift.ext
  · intro z
    simp only [iso_f, flow, grad, single, right, zero_smul, add_zero, zero_add]
  · intro z
    simp only [iso_k, centerK, single, right, mul_zero, add_zero, zero_add]

theorem iso_ct :
    iso h (single (cn t)) = Shape.ct.lift t := by
  apply Lift.ext
  · intro z
    simp only [iso_f, flow, grad, single, cn, zero_smul, add_zero, Shape.f_lift, Shape.step,
      Shape.X, smul_zero]
  · intro z
    simp only [iso_k, centerK, single, cn, mul_zero, add_zero, zero_div, sub_zero, Shape.k_lift,
      Shape.contact, mul_one]

theorem iso_lin :
    iso h (right (sc t idG)) = (Shape.lin b).lift t := by
  apply Lift.ext
  · intro z
    simp only [iso_f, flow, grad, right, sc, idG, zero_smul, mul_one, zero_add]
    rfl
  · intro z
    simp only [iso_k, centerK, right, sc, idG, Shape.k_lift, Shape.contact, Rat.smul_def]
    push_cast
    ring

theorem iso_quad :
    iso h (right (sc t halfSq)) = (Shape.quad b).lift t := by
  apply Lift.ext
  · intro z
    simp only [iso_f, flow, grad, right, sc, halfSq, zero_smul, zero_add, Shape.f_lift, Shape.step,
      Shape.X, smul_smul]
  · intro z
    simp only [iso_k, centerK, right, sc, halfSq, Shape.k_lift, Shape.contact]
    ring

theorem iso_cubic :
    iso h (right (sc t thirdCube)) = (Shape.cubic b).lift t := by
  apply Lift.ext
  · intro z
    simp only [iso_f, flow, grad, right, sc, thirdCube, zero_smul, zero_add, Shape.f_lift,
      Shape.step, Shape.X, smul_smul]
  · intro z
    simp only [iso_k, centerK, right, sc, thirdCube, Shape.k_lift, Shape.contact, Rat.smul_def]
    push_cast
    ring

theorem iso_mix :
    iso h (shift (sc t idG)) = (Shape.mix a b).lift t := by
  apply Lift.ext
  · intro z
    simp only [iso_f, flow, grad, shift, sc, idG, Shape.f_lift, Shape.step, Shape.X, ite_eq_right h,
      mul_one, smul_add, smul_smul]
    rw [add_comm (_ • _)]
  · intro z
    simp only [iso_k, centerK, shift, sc, idG, Shape.k_lift, Shape.contact]
    ring

theorem shift_cn : shift (cn t) = right (sc t idG) := by
  funext u x
  simp only [shift, cn, right, sc, idG, zero_mul, mul_one]

theorem square_cn : square (cn t) = right (sc t halfSq) := by
  funext u x
  simp only [square, cn, right, sc, halfSq, zero_mul]

def flavored : Flavor → Germ → Kernel
  | .ct => single
  | .lin => shift
  | .quad => square

theorem flavored_cn (fl : Flavor) :
    iso h (flavored fl (cn t)) = (fl.shape b).lift t := by
  cases fl
  · exact iso_ct h t
  · rw [flavored, Flavor.shape, shift_cn, iso_lin]
  · rw [flavored, Flavor.shape, square_cn, iso_quad]

end

/-! ### Polarization identities -/

section
variable (f g : Germ) (c t : ℂ)

/-- Taking the coefficient of both signs in `(X ± f ± g)^3`. -/
theorem polarization :
    shift (sc (8 * c) (pr f g)) =
      let G := sc c thirdCube
      (pushed (f + g) G + pushed (-(f + g)) G) +
      -(pushed (f + -g) G + pushed (-(f + -g)) G) := by
  funext u x
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [shift, pr, pushed, sc, thirdCube, Pi.add_apply, Pi.neg_apply, Prod.fst_add,
      Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;>
    ring

theorem single_polarization :
    single f = pushed f (sc 1 idG) + -(right (sc 1 idG)) := by
  funext u x
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [single, pushed, sc, idG, right, Pi.add_apply, Pi.neg_apply, Prod.fst_add,
      Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;>
    ring

/-- Combination canceling the pure cubic in `f`. -/
theorem square_polarization :
    square (sc (24 * c) f) =
      let G := sc (8 * c) thirdCube
      let F := sc c thirdCube
      (pushed f G + -(pushed (-f) G)) +
      -(pushed (f + f) F + -(pushed (-(f + f)) F)) := by
  funext u x
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [square, pushed, sc, thirdCube, Pi.add_apply, Pi.neg_apply, Prod.fst_add,
      Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;>
    ring

/-! ### Germ arithmetic -/

theorem sc_add : sc t (f + g) = sc t f + sc t g := by
  funext u
  exact Prod.ext (mul_add ..) (mul_add ..)

theorem sc_neg : sc t (-f) = -(sc t f) := by
  funext u
  exact Prod.ext (mul_neg ..) (mul_neg ..)

theorem sc_sc : sc c (sc t f) = sc (c * t) f := by
  funext u
  exact Prod.ext (mul_assoc ..).symm (mul_assoc ..).symm

theorem sc_cn : sc c (cn t) = cn (c * t) := by
  funext u
  exact Prod.ext rfl (mul_zero _)

theorem pr_cn : pr f (cn 1) = f := by
  funext u
  simp only [pr, cn, mul_one, mul_zero, add_zero, Prod.mk.eta]

theorem pr_sc : pr (sc c f) (sc t g) = sc (c * t) (pr f g) := by
  funext u
  simp only [pr, sc]
  exact Prod.ext (mul_mul_mul_comm ..) (by dsimp; ring)

end

/-! ### Workspace slices

Here is the bookkeeping at **one scale** of a compiler for expressions.
Normalize the two work coordinates by the scale. Imagine a sequence
of radii starting with 1 and growing by x ↦ 8x² at each unit-cost
operation. Attaching costs and tracking these radii lets us compose
the operations, such as in a polarization identity. The number of
units here must be bounded by a fixed constant: the last radius D,
though huge, must be constant. (It will give a scale change per
recursion level.)

We keep this factor opaque. No execution at actual dimensions or
schedules is proposed: as in the paper, this is asymptotic.
-/

def cx (q : RawQ) : ℂ := q.toRat

section
variable (x y : RawQ)

theorem norm_cx : ‖cx x‖ = |(x.toRat : ℝ)| := by
  rw [cx, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

@[simp] theorem cx_zero : cx 0 = 0 := by simp [cx]
@[simp] theorem cx_one : cx 1 = 1 := by simp [cx]
@[simp] theorem cx_ofNat (n : ℕ) [n.AtLeastTwo] : cx ofNat(n) = ofNat(n) := by simp [cx]
@[simp] theorem cx_natCast (n : ℕ) : cx n = n := by simp [cx]
@[simp] theorem cx_neg : cx (-x) = -cx x := by simp [cx]
@[simp] theorem cx_add : cx (x + y) = cx x + cx y := by simp [cx]
@[simp] theorem cx_sub : cx (x - y) = cx x - cx y := by simp [cx]
@[simp] theorem cx_mul : cx (x * y) = cx x * cx y := by simp [cx]
@[simp] theorem cx_div : cx (x / y) = cx x / cx y := by simp [cx]

end

/-- This factor stays opaque to avoid huge computations. Keep noncomputable as
well: even if compiling native modules, huge initializers shouldn't run. -/
noncomputable opaque radii : { f : ℕ → ℕ // f 0 = 1 ∧ ∀ i, f (i + 1) = 8 * (f i) ^ 2 } :=
  ⟨Nat.rec 1 (fun _ x => 8 * x ^ 2), rfl, fun _ => rfl⟩

def radius (i : ℕ) : ℝ := radii.val i

def fuel : ℕ := 10000

def ratio : ℕ := radii.val fuel

theorem radius_zero : radius 0 = 1 := by
  rw [radius, radii.property.1, Nat.cast_one]

theorem radius_succ (i : ℕ) : radius (i + 1) = 8 * radius i ^ (2 : ℕ) := by
  rw [radius, radii.property.2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]; rfl

theorem one_le_radius (i : ℕ) : 1 ≤ radius i := by
  induction i with
  | zero => rw [radius_zero]
  | succ i ih => rw [radius_succ]; est [ih]

theorem radius_mono : Monotone radius :=
  monotone_nat_of_le_succ fun i => by rw [radius_succ]; est [one_le_radius i]

theorem eight_le_ratio : (8 : ℝ) ≤ ratio := by
  have := radius_mono (show 0 + 1 ≤ fuel by decide)
  rw [radius_succ, radius_zero, one_pow, mul_one] at this
  exact this

def Box (a : Axis d) (U : Set ℂ) (j : Fin d) (r : ℝ) : Set (Phase d) :=
  {z | z a ∈ U ∧ ∀ b : Axis d, b.pair = j → ‖z b‖ ≤ r}

theorem box_mono {U : Set ℂ} {j : Fin d} {r s : ℝ} (h : r ≤ s) :
    Box a U j r ⊆ Box a U j s :=
  fun _ hz => ⟨hz.1, fun b hb => (hz.2 b hb).trans h⟩

theorem box_iff {U : Set ℂ} {r : ℝ} {z : Phase d} :
    z ∈ Box a U b.pair r ↔ z a ∈ U ∧ ‖z b‖ ≤ r ∧ ‖z (mate b)‖ ≤ r := by
  refine ⟨fun h => ⟨h.1, h.2 _ rfl, h.2 _ (pair_mate b)⟩, fun h => ⟨h.1, ?_⟩⟩
  have hb := h.2.1
  have hm := h.2.2
  cases b <;> rintro (_ | _) rfl
  · exact hb
  · exact hm
  · exact hm
  · exact hb

structure Frame (d : ℕ) where
  n : ℕ
  B : ℝ
  a : Axis d
  U : Set ℂ
  A : RawQ
  large : 1 ≤ ‖cx A‖
  safe : ∀ u ∈ U, ‖u‖ ≤ ‖cx A‖
  cap : ratio * ‖cx A‖ ≤ B

namespace Frame

variable (p : Frame d)

theorem scale_ne : cx p.A ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le p.large)

def width (i : ℕ) : ℝ := radius i * ‖cx p.A‖

theorem mono_width : Monotone p.width :=
  fun _ _ h => mul_le_mul_of_nonneg_right (radius_mono h) (norm_nonneg _)

def band (j : Fin d) (i : ℕ) : Set (Phase d) := Box p.a p.U j (p.width i)

def Going (j : Fin d) (k : ℕ) (w : Word d) (M : Lift d ℂ) : Prop :=
  ∀ i : ℕ, i + k ≤ fuel →
    Trace p.n p.B (p.band j i) w M ∧ Set.MapsTo M.f (p.band j i) (p.band j (i + k))

/-- Local piece of the synthesis, costing `k` in this frame (not
necessarily its actual length). It needs to be usable in either
direction: trace valid starting anywhere on a given band, with
a bound on the band index at the end. -/
structure Use (j : Fin d) (k : ℕ) (w : Word d) (M : Lift d ℂ) : Prop where
  pos : p.Going j k w M
  neg : p.Going j k (undo w) M⁻¹

/-- Synthesis at cost k. -/
def Sells (b : Axis d) (k : ℕ) (w : Word d) (F : Kernel) : Prop :=
  ∀ h : p.a.pair ≠ b.pair, p.Use b.pair k w (iso h F)

variable {p} {j : Fin d} {k l : ℕ} {w v : Word d}
variable {M N : Lift d ℂ} {F G : Kernel} {f g : Germ}

theorem Going.append (h : p.Going j k w M) (h' : p.Going j l v N) :
    p.Going j (k + l) (w ++ v) (N * M) := by
  intro i hi
  rw [← Nat.add_assoc] at hi ⊢
  obtain ⟨ht, hm⟩ := h i (Nat.le_trans (Nat.le_add_right ..) hi)
  obtain ⟨ht', hm'⟩ := h' _ hi
  exact ⟨ht.trans ht' hm, hm'.comp hm⟩

theorem Use.append (h : p.Use j k w M) (h' : p.Use j l v N) :
    p.Use j (k + l) (w ++ v) (N * M) where
  pos := h.pos.append h'.pos
  neg := by rw [undo_append, mul_inv_rev, Nat.add_comm]; exact h'.neg.append h.neg

theorem Use.undo (h : p.Use j k w M) : p.Use j k (undo w) M⁻¹ where
  pos := h.neg
  neg := by rw [undo_undo, inv_inv]; exact h.pos

theorem Sells.add (h : p.Sells b k w F) (h' : p.Sells b l v G) :
    p.Sells b (k + l) (w ++ v) (F + G) :=
  fun e => by rw [iso_add]; exact (h e).append (h' e)

theorem Sells.neg (h : p.Sells b k w F) :
    p.Sells b k (undo w) (-F) :=
  fun e => by rw [iso_neg]; exact (h e).undo

theorem Sells.plus (h : p.Sells b k w (shift f)) (h' : p.Sells b l v (shift g)) :
    p.Sells b (k + l) (w ++ v) (shift (f + g)) := by
  rw [shift_add]
  exact h.add h'

theorem Sells.minus (h : p.Sells b k w (shift f)) :
    p.Sells b k (undo w) (shift (-f)) := by
  rw [shift_neg]
  exact h.neg

theorem Sells.trace (h : p.Sells b k w F) (e : p.a.pair ≠ b.pair) (hk : k ≤ fuel) :
    Trace p.n p.B (Box p.a p.U b.pair ‖cx p.A‖) w (iso e F) := by
  have ht := ((h e).pos 0 (by rwa [Nat.zero_add])).1
  rw [band, width, radius_zero, one_mul] at ht
  exact ht

private theorem maps_band (e : p.a.pair ≠ b.pair) (i : ℕ)
    (hv : ∀ u ∈ p.U, ∀ x, ‖x‖ ≤ p.width i →
      ‖(F u x).2.2‖ ≤ 4 * (radius i) ^ (2 : ℕ) * ‖cx p.A‖) :
    Set.MapsTo (iso e F).f (p.band b.pair i) (p.band b.pair (i + 1)) := by
  intro z hz
  obtain ⟨hu, hx, hy⟩ := box_iff.mp hz
  rw [band, box_iff, iso_first, iso_second, iso_mate]
  refine ⟨hu, hx.trans (p.mono_width (Nat.le_succ _)), (norm_add_le ..).trans ?_⟩
  rw [norm_mul, Axis.norm_sign, mul_one]
  refine (add_le_add hy (hv _ hu _ hx)).trans ?_
  rw [width, width, radius_succ]
  est [one_le_radius i]

/-- A subroutine treated as a unit-cost piece in this frame. -/
theorem of_unit
    (ht : ∀ e : p.a.pair ≠ b.pair, Trace p.n p.B (p.band b.pair fuel) w (iso e F))
    (hv : ∀ i, ∀ u ∈ p.U, ∀ x, ‖x‖ ≤ p.width i →
      ‖(F u x).2.2‖ ≤ 4 * (radius i) ^ (2 : ℕ) * ‖cx p.A‖) :
    p.Sells b 1 w F := by
  intro e
  refine ⟨?_, ?_⟩
  · intro i hi
    exact ⟨(ht e).subset (box_mono (p.mono_width (Nat.le_of_succ_le hi))), maps_band e i (hv i)⟩
  · intro i hi
    have hm : Set.MapsTo (iso e F)⁻¹.f (p.band b.pair i) (p.band b.pair (i + 1)) := by
      rw [← iso_neg]
      exact maps_band e i fun u hu x hx => by simpa using hv i u hu x hx
    refine ⟨(ht e).inv.subset ?_, hm⟩
    intro z hz
    exact ⟨_, box_mono (p.mono_width hi) (hm hz), Equiv.apply_symm_apply _ _⟩

theorem shift_unit
    (ht : ∀ e : p.a.pair ≠ b.pair, Trace p.n p.B (p.band b.pair fuel) w (iso e (shift f)))
    (hv : ∀ u ∈ p.U, ‖(f u).1‖ ≤ 4 * ‖cx p.A‖) :
    p.Sells b 1 w (shift f) :=
  of_unit ht fun i _ hu _ _ => (hv _ hu).trans (by est [one_le_radius i])

private theorem one_step {s : Shape d} {t : RawQ}
    (hb : ‖cx t‖ ≤ 4 * ‖cx p.A‖)
    (hd : ∀ i ∈ s.drivers, i = p.a ∨ i = b) :
    Trace p.n p.B (p.band b.pair fuel) [(s, t)] (s.lift (cx t)) :=
  .step (by rw [← norm_cx]; est [hb, p.cap, eight_le_ratio]) fun z hz i hi => by
    rcases hd i hi with h | h <;> rw [h]
    · exact (p.safe _ hz.1).trans (by est [p.cap, eight_le_ratio])
    · exact (hz.2 b rfl).trans p.cap

variable (p)

theorem sell_lin (b : Axis d) (t : RawQ)
    (hv : ‖cx t‖ ≤ 4 * ‖cx p.A‖) :
    p.Sells b 1 [(.lin b, t)] (shift (cn (cx t))) := by
  refine shift_unit (fun e => ?_) (fun _ _ => hv)
  rw [shift_cn, iso_lin]
  exact one_step hv fun _ hi => Or.inr (Finset.mem_singleton.mp hi)

theorem sell_mix (b : Axis d) (t : RawQ)
    (hb : ‖cx t‖ ≤ 4 * ‖cx p.A‖)
    (hv : ∀ u ∈ p.U, ‖cx t * u‖ ≤ 4 * ‖cx p.A‖) :
    p.Sells b 1 [(.mix p.a b, t)] (shift (sc (cx t) idG)) := by
  refine shift_unit (fun e => ?_) hv
  rw [iso_mix]
  refine one_step hb ?_
  simp only [Shape.drivers, ite_eq_right e, Finset.mem_insert, Finset.mem_singleton]
  exact fun _ hi => hi

theorem sell_cube (b : Axis d) (t : RawQ)
    (hb : ‖cx t‖ * ‖cx p.A‖ ≤ 4) :
    p.Sells b 1 [(.cubic b, t)] (right (sc (cx t) thirdCube)) := by
  refine of_unit (fun e => ?_) ?_
  · rw [iso_cubic]
    exact one_step (by est [p.large, hb]) fun _ hi => Or.inr (Finset.mem_singleton.mp hi)
  · intro i _ _ x hx
    simp only [right, sc, thirdCube, norm_mul, norm_pow]
    rw [width] at hx
    est [one_le_radius i, hb, hx]

end Frame

/-- Choose a sign given a coordinate. -/
def hand (a : Axis d) (w : Word d) : Word d :=
  if a.isLeft then undo w else w

def push (b : Axis d) (w v : Word d) : Word d :=
  let u := hand (mate b) w
  u ++ v ++ undo u

namespace Frame

variable {p : Frame d} {k l : ℕ} {w v : Word d} {f g : Germ}

private theorem orient (h : p.Sells b k w (shift f)) :
    p.Sells b k (hand b w) (shift (sc b.sign f)) := by
  cases b with
  | inl =>
    have he : sc (-1) f = -f := by funext u; exact Prod.ext (neg_one_mul _) (neg_one_mul _)
    rw [Axis.sign, he]
    exact h.minus
  | inr =>
    have he : sc 1 f = f := by funext u; simp [sc]
    rw [Axis.sign, he]
    exact h

theorem Sells.push (h : p.Sells (mate b) k w (shift f)) (h' : p.Sells b l v (right g)) :
    p.Sells b (k + l + k) (push b w v) (pushed f g) := by
  intro e
  have hu : p.Use b.pair k (hand (mate b) w) (bias e f) := by
    have := orient h (other e)
    rw [pair_mate] at this
    exact this
  rw [iso_pushed]
  exact (hu.append (h' e)).append hu.undo

end Frame
end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

/-!
## Words for selector polynomials

Application of the exact shear algebra. We tune the cubic coefficient
in each polarization gadget to produce the desired multiple and fit the
work scale; there is no need for extra normalization steps.
For each recursive call we inflate by a fixed scale factor.
The recursion depth (number of majority iterations) will be logarithmic.

See especially `edgeWord` and `signalWord`, and the trace
lemmas at the end. These are normal-form selectors as needed in
the reversible stretcher and the action at full stretch,
respectively.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

open NC

variable {d : ℕ}

variable {a b : Axis d}
section
variable {p : Frame d} {k l : ℕ} {f g : Germ} {w v : Word d}

/-! ### Product -/

def evenBlock (b : Axis d) (w v : Word d) : Word d :=
  push b w v ++ push b (undo w) v

/-- From shift words with amplitude A, form the product with amplitude t
(opposite orientation to the inputs). -/
def times (b : Axis d) (A t : RawQ) (w v : Word d) : Word d :=
  let y : Word d := [(.cubic b, t / (8 * A * A))]
  evenBlock b (w ++ v) y ++ undo (evenBlock b (w ++ undo v) y)

def callCost (k : ℕ) : ℕ := k + 1 + k
def evenCost (k : ℕ) : ℕ := callCost k + callCost k
def productCost (k l : ℕ) : ℕ := evenCost (k + l) + evenCost (k + l)

theorem Frame.Sells.times
    (h : p.Sells (mate b) k w (shift (sc (cx p.A) f)))
    (h' : p.Sells (mate b) l v (shift (sc (cx p.A) g)))
    (t : RawQ) (ht : ‖cx t‖ ≤ ‖cx p.A‖) :
    p.Sells b (productCost k l) (times b p.A t w v) (shift (sc (cx t) (pr f g))) := by
  let c := t / (8 * p.A * p.A)
  have hc : ‖cx c‖ * ‖cx p.A‖ ≤ 4 := by
    simp only [c, cx_div, cx_mul, cx_ofNat, norm_div, norm_mul, Complex.norm_ofNat]
    est [p.large, ht]
  have hid : cx t = 8 * cx c * (cx p.A * cx p.A) := by
    simp only [c, cx_div, cx_mul, cx_ofNat]
    field_simp [p.scale_ne]
  rw [hid, ← sc_sc, ← pr_sc, polarization]
  have y := p.sell_cube b _ hc
  have hp := h.plus h'
  have hm := h.plus h'.minus
  exact ((hp.push y).add (hp.minus.push y)).add
    ((hm.push y).add (hm.minus.push y)).neg

/-! ### Flavor conversions -/

def scalar (b : Axis d) (w : Word d) : Word d :=
  let y : Word d := [(.lin b, 1)]
  push b w y ++ undo y

def scalarCost (k : ℕ) : ℕ := callCost k + 1

theorem Frame.Sells.scalar (h : p.Sells (mate b) k w (shift f)) :
    p.Sells b (scalarCost k) (scalar b w) (single f) := by
  have hy := p.sell_lin b 1 (by rw [cx_one, norm_one]; est [p.large])
  rw [cx_one, shift_cn] at hy
  rw [single_polarization]
  exact (h.push hy).add hy.neg

def oddBlock (b : Axis d) (w : Word d) (c : RawQ) : Word d :=
  let y : Word d := [(.cubic b, c)]
  push b w y ++ undo (push b (undo w) y)

/-- Quadratic coupling with a desired amplitude. The length of this
word does not depend on `t`. -/
def quadratic (b : Axis d) (A t : RawQ) (w : Word d) : Word d :=
  let c := t / (24 * A)
  oddBlock b w (8 * c) ++ undo (oddBlock b (w ++ w) c)

def quadraticCost (k : ℕ) : ℕ := evenCost k + evenCost (k + k)

theorem length_quadratic (b : Axis d) (A t t' : RawQ) (w : Word d) :
    (quadratic b A t w).length = (quadratic b A t' w).length := by
  simp only [quadratic, oddBlock, push, List.length_append, length_undo, List.length_cons]

theorem Frame.Sells.quadratic
    (h : p.Sells (mate b) k w (shift (sc (cx p.A) f)))
    (t : RawQ) (ht : ‖cx t‖ ≤ 1) :
    p.Sells b (quadraticCost k) (quadratic b p.A t w) (square (sc (cx t) f)) := by
  let c := t / (24 * p.A)
  have hc : ‖cx c‖ * ‖cx p.A‖ ≤ 1 / 24 := by
    simp only [c, cx_div, cx_mul, cx_ofNat, norm_div, norm_mul, Complex.norm_ofNat]
    est [p.large, ht]
  have hid : cx t = 24 * cx c * cx p.A := by
    simp only [c, cx_div, cx_mul, cx_ofNat]
    field_simp [p.scale_ne]
  rw [hid, ← sc_sc, square_polarization]
  have y := p.sell_cube b c (by est [hc])
  have y' := p.sell_cube b (8 * c) (by
    rw [cx_mul, cx_ofNat, norm_mul, Complex.norm_ofNat]
    est [hc])
  rw [cx_mul, cx_ofNat] at y'
  have h₂ := h.plus h
  exact ((h.push y').add (h.minus.push y').neg).add
    ((h₂.push y).add (h₂.minus.push y).neg).neg

end

/-! ### Affine functions and majority iteration -/

abbrev Aff := RawQ × RawQ

def affine (l : Aff) : Germ := sc (cx l.1) idG + cn (cx l.2)

theorem affine_apply (l : Aff) (u : ℂ) :
    affine l u = (cx l.1 * u + cx l.2, cx l.1) := by
  simp [affine, sc, idG, cn]

def majority (f : Germ) : Germ :=
  sc (1 / 2) (pr f (cn 3 + -(pr f f)))

def round (l : Aff) : ℕ → Germ
  | 0 => affine l
  | m + 1 => majority (round l m)

def selector (l : Aff) (m : ℕ) : Germ :=
  sc (1 / 2) (cn 1 + round l m)

structure Safe (U : Set ℂ) (l : Aff) (m : ℕ) : Prop where
  slope : ‖cx l.1‖ ≤ 1
  offset : ‖cx l.2‖ ≤ 1
  iter (i : ℕ) (hi : i ≤ m) : ∀ u ∈ U, ‖(round l i u).1‖ ≤ 2

def affineWord (a b : Axis d) (l : Aff) (t : RawQ) : Word d :=
  [(.mix a b, t * l.1)] ++ [(.lin b, t * l.2)]

variable {p : Frame d} {l : Aff} {m : ℕ}

theorem Frame.sell_affine (safe : Safe p.U l m) (b : Axis d) (t : RawQ)
    (ht : ‖cx t‖ ≤ ‖cx p.A‖) :
    p.Sells b 2 (affineWord p.a b l t) (shift (sc (cx t) (affine l))) := by
  rw [affine, sc_add, sc_sc, sc_cn, ← cx_mul, ← cx_mul]
  have hm := p.sell_mix b (t * l.1)
    (by rw [cx_mul, norm_mul]; est [ht, safe.slope]) fun u hu => by
      have h := safe.iter 0 (Nat.zero_le _) u hu
      rw [round, affine_apply] at h
      have : ‖cx l.1 * u‖ ≤ 3 := by
        rw [← add_sub_cancel_right (cx l.1 * u) (cx l.2)]
        est [show ‖cx l.1 * u + cx l.2‖ ≤ 2 from h, safe.offset]
      rw [cx_mul, mul_assoc, norm_mul]
      est [ht, this]
  exact hm.plus (p.sell_lin b _ (by rw [cx_mul, norm_mul]; est [ht, safe.offset]))

def majorityWord (b : Axis d) (A t : RawQ) (w v : Word d) : Word d :=
  let y := times (mate b) A A w w
  let z : Word d := [(.lin (mate b), A * 3)]
  times b A (t / 2) v (z ++ undo y)

def majorityCost : ℕ := productCost 1 (1 + productCost 1 1)

theorem Frame.Sells.majorityWord {f : Germ} {w v : Word d}
    (h : p.Sells b 1 w (shift (sc (cx p.A) f)))
    (h' : p.Sells (mate b) 1 v (shift (sc (cx p.A) f)))
    (t : RawQ) (ht : ‖cx t‖ ≤ ‖cx p.A‖) :
    p.Sells b majorityCost (majorityWord b p.A t w v)
      (shift (sc (cx t) (majority f))) := by
  have hh : p.Sells (mate (mate b)) 1 w _ := (mate_mate b).symm ▸ h
  have hy := hh.times hh p.A le_rfl
  have hz := p.sell_lin (mate b) (p.A * 3) (by
    rw [cx_mul, cx_ofNat, norm_mul, Complex.norm_ofNat]
    est)
  rw [cx_mul, cx_ofNat, ← sc_cn] at hz
  have hm := hz.plus hy.minus
  rw [← sc_neg, ← sc_add] at hm
  rw [majority, sc_sc, mul_one_div, ← cx_ofNat 2, ← cx_div]
  exact h'.times hm _ (by rw [cx_div, cx_ofNat, norm_div, Complex.norm_ofNat]; est [ht])

def inflate (A : RawQ) : RawQ := ratio * A

theorem norm_inflate (A : RawQ) :
    ‖cx (inflate A)‖ = ratio * ‖cx A‖ := by
  rw [inflate, cx_mul, cx_natCast, norm_mul, Complex.norm_natCast]

/-- Compiler recursion. At each level we need results in both
orientations, but only at one scale. -/
def roundWord (a : Axis d) (l : Aff) : ℕ → Axis d → RawQ → Word d
  | 0, b, A => affineWord a b l A
  | m + 1, b, A =>
    majorityWord b (inflate A) A (roundWord a l m b (inflate A))
      (roundWord a l m (mate b) (inflate A))

/-- Room for this many scale changes (plus one for the base case). -/
def Frame.Room (p : Frame d) (m : ℕ) : Prop :=
  (ratio : ℝ) ^ (m + 2) * ‖cx p.A‖ ≤ p.B

private theorem norm_le_inflate (A : RawQ) : ‖cx A‖ ≤ ‖cx (inflate A)‖ := by
  rw [norm_inflate]
  est [eight_le_ratio]

private def frameUp (h : p.Room m) : Frame d :=
  { p with
    A := inflate p.A
    large := p.large.trans (norm_le_inflate _)
    safe := fun u hu => (p.safe u hu).trans (norm_le_inflate _)
    cap := by
      rw [norm_inflate, ← mul_assoc, ← sq]
      exact le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by est [eight_le_ratio]) (Nat.le_add_left 2 m))
        (norm_nonneg _)) h }

private theorem room_up (h : p.Room (m + 1)) : (frameUp h).Room m := by
  change (ratio : ℝ) ^ (m + 2) * ‖cx (inflate p.A)‖ ≤ p.B
  rw [norm_inflate, ← mul_assoc, ← pow_succ]
  exact h

private theorem reframe (safe : Safe p.U l m) (h : p.Room m) {k : ℕ} {w : Word d}
    (hs : (frameUp h).Sells b k w (shift (sc (cx p.A) (round l m))))
    (hk : k ≤ fuel) :
    p.Sells b 1 w (shift (sc (cx p.A) (round l m))) := by
  apply p.shift_unit
  · intro e
    refine (hs.trace e hk).subset (box_mono ?_)
    exact (norm_inflate p.A).ge
  · intro u hu
    simp only [sc, norm_mul]
    est [safe.iter m le_rfl u hu]

theorem sell_round (safe : Safe p.U l m) (h : p.Room m) (b : Axis d) :
    p.Sells b 1 (roundWord p.a l m b p.A) (shift (sc (cx p.A) (round l m))) := by
  induction m generalizing p b with
  | zero =>
    rw [roundWord]
    exact reframe safe h (Frame.sell_affine (p := frameUp h) safe b p.A (norm_le_inflate _))
      (by decide)
  | succ m ih =>
    have safe' : Safe p.U l m :=
      ⟨safe.slope, safe.offset, fun i hi => safe.iter i (Nat.le_succ_of_le hi)⟩
    have prev := ih (p := frameUp h) safe' (room_up h)
    rw [roundWord]
    exact reframe safe h ((prev b).majorityWord (prev _) p.A (norm_le_inflate _)) (by decide)

/-! ### Output shapes -/

/-- Shift corresponding to `2 A` times the selector. -/
def sumWord (a b : Axis d) (l : Aff) (m : ℕ) (A : RawQ) : Word d :=
  [(.lin b, A)] ++ roundWord a l m b A

/-- Shift the selector with the desired amplitude. -/
def selectorWord (a b : Axis d) (l : Aff) (m : ℕ) (A t : RawQ) : Word d :=
  times b A (t / 2) (sumWord a (mate b) l m A) [(.lin (mate b), A)]

/-- Selector times a square of the affine variable. -/
def edgeWord (a b : Axis d) (l : Aff) (m : ℕ) (A t : RawQ) : Word d :=
  let lin := affineWord a (mate b) l A
  scalar b (times (mate b) A t (times b A A lin lin) (selectorWord a b l m A A))

def edge (l : Aff) (m : ℕ) (t : RawQ) : Germ :=
  sc (cx t) (pr (pr (affine l) (affine l)) (selector l m))

/-- Turning a signal into a constant/linear/quadratic gate. -/
def signalWord (a b : Axis d) (fl : Flavor) (l : Aff) (m : ℕ) (A t : RawQ) : Word d :=
  match fl with
  | .ct => scalar b (selectorWord a (mate b) l m A t)
  | .lin => selectorWord a b l m A t
  | .quad => quadratic b A (t / 2) (sumWord a (mate b) l m A)

def signal (fl : Flavor) (l : Aff) (m : ℕ) (t : RawQ) : Kernel :=
  flavored fl (sc (cx t) (selector l m))

theorem signal_length_quad (a b : Axis d) (l : Aff) (m : ℕ) (A t t' : RawQ) :
    (signalWord a b .quad l m A t).length = (signalWord a b .quad l m A t').length :=
  length_quadratic ..

private theorem sell_one (p : Frame d) (b : Axis d) :
    p.Sells b 1 [(.lin b, p.A)] (shift (sc (cx p.A) (cn 1))) := by
  rw [sc_cn, mul_one]
  exact p.sell_lin b _ (by est)

private theorem sc_selector (t : RawQ) :
    sc (cx t) (selector l m) = sc (cx (t / 2)) (cn 1 + round l m) := by
  rw [selector, sc_sc, cx_div, cx_ofNat, mul_one_div]

section
variable (safe : Safe p.U l m) (h : p.Room m)
include safe h

private theorem sell_sum (b : Axis d) :
    p.Sells b 2 (sumWord p.a b l m p.A) (shift (sc (cx p.A) (cn 1 + round l m))) := by
  rw [sc_add]
  exact (sell_one p b).plus (sell_round safe h b)

-- Allowing amplitude up to twice the scale is useful for a difference.
private theorem sell_selector (b : Axis d) (t : RawQ) (ht : ‖cx t‖ ≤ 2 * ‖cx p.A‖) :
    p.Sells b (productCost 2 1) (selectorWord p.a b l m p.A t)
      (shift (sc (cx t) (selector l m))) := by
  rw [sc_selector, ← pr_cn (cn 1 + _)]
  exact (sell_sum safe h (mate b)).times (sell_one p _) _
    (by rw [cx_div, cx_ofNat, norm_div, Complex.norm_ofNat]; est [ht])

theorem edge_trace (e : p.a.pair ≠ b.pair) (t : RawQ) (ht : ‖cx t‖ ≤ ‖cx p.A‖) :
    Trace p.n p.B (Box p.a p.U b.pair ‖cx p.A‖) (edgeWord p.a b l m p.A t)
      (iso e (single (edge l m t))) := by
  have hw := Frame.sell_affine safe (mate b) p.A le_rfl
  have hx := hw.times hw p.A le_rfl
  have hy := sell_selector safe h b p.A (by est)
  -- Needed as arguments of a multiplication targeting the opposite orientation.
  rw [show p.Sells b = p.Sells (mate (mate b)) by rw [mate_mate]] at hx hy
  exact ((hx.times hy t ht).scalar).trace e (by decide)

theorem signal_trace (e : p.a.pair ≠ b.pair) (fl : Flavor) (t : RawQ)
    (ht : ‖cx t‖ ≤ 2 * fl.limit ‖cx p.A‖) :
    Trace p.n p.B (Box p.a p.U b.pair ‖cx p.A‖) (signalWord p.a b fl l m p.A t)
      (iso e (signal fl l m t)) := by
  cases fl
  · exact (sell_selector safe h (mate b) t ht).scalar.trace e (by decide)
  · exact (sell_selector safe h b t ht).trace e (by decide)
  · have hs := sell_sum safe h (mate b)
    change _ ≤ 2 * 1 at ht
    have hh : ‖cx (t / 2)‖ ≤ 1 := by rw [cx_div, cx_ofNat, norm_div, Complex.norm_ofNat]; est [ht]
    rw [signal, sc_selector]
    exact (hs.quadratic _ hh).trace e (by decide)

end

/-! ### NC synthesis

This requires iteration at logarithmic depth, maintaining both
orientations. To verify workspace bit size we use a linear measure
on words.
-/

end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch

open NC Filter

variable {d : ℕ}

variable {α : Type*} {C : Ctx α}

@[local nc]
private theorem runs_push {b : α → Axis d} {w v} (hb : Runs .nc C b)
    (hw : Runs .nc C w) (hv : Runs .nc C v) :
    Runs .nc C (fun x => push (b x) (w x) (v x)) := by
  unfold push hand
  nc

@[local nc]
private theorem runs_times {b : α → Axis d} {A t w v} (hb : Runs .nc C b)
    (hA : Runs .nc C A) (ht : Runs .nc C t) (hw : Runs .nc C w) (hv : Runs .nc C v) :
    Runs .nc C (fun x => times (b x) (A x) (t x) (w x) (v x)) := by
  unfold times evenBlock
  nc

private def ink (w : Word d) : ℕ := fieldWidth w + fieldWidth (undo w)

private theorem ink_nil : ink (d := d) [] = 0 := rfl

private theorem ink_append (w v : Word d) : ink (w ++ v) = ink w + ink v := by
  simp only [ink, undo_append, fieldWidth_append]
  omega

private theorem ink_undo (w : Word d) : ink (undo w) = ink w := by
  rw [ink, ink, undo_undo, Nat.add_comm]

private theorem ink_hand (b : Axis d) (w : Word d) : ink (hand b w) = ink w := by
  rw [hand]
  split
  · exact ink_undo _
  · rfl

private theorem ink_times (b : Axis d) (A t : RawQ) (w v : Word d) :
    ink (times b A t w v) =
        4 * ink (d := d) [(.cubic b, t / (8 * A * A))] + 8 * (ink w + ink v) := by
  simp only [times, evenBlock, push, ink_append, ink_undo, ink_hand]
  omega

private theorem ink_majority (b : Axis d) (A t : RawQ) (w v : Word d) :
    ink (majorityWord b A t w v) =
      ink (majorityWord b A t [] []) + 128 * ink w + 8 * ink v := by
  simp only [majorityWord, ink_times, ink_append, ink_undo, ink_nil]
  omega

private abbrev Duo (d : ℕ) := Word d × Word d

private def size (x : Duo d) : ℕ := ink x.1 + ink x.2

private theorem code_ink (w : Word d) : (code w).size ≤ 2 * ink w := by
  rw [code_planes, ink]
  refine (size_weave ..).trans (Nat.mul_le_mul_left _ ?_)
  rw [size_delimiters, max_eq_right (size_dataBits w)]
  exact Nat.le_add_right ..

private theorem code_size (x : Duo d) : (code x).size ≤ 4 * size x := by
  refine (size_code_pair x.1 x.2).trans ?_
  unfold size
  have := code_ink x.1
  have := code_ink x.2
  omega

private theorem poly_size {x : α → Duo d} (h : Runs .nc C x) :
    C.Poly (fun a => size (x a)) :=
  (h.fst.polyWidth.add (runs_undo h.fst).polyWidth).add
    (h.snd.polyWidth.add (runs_undo h.snd).polyWidth)

private def step (b : Axis d) (t : RawQ) (x : Duo d) : Duo d :=
  (majorityWord b (inflate t) t x.1 x.2, majorityWord (mate b) (inflate t) t x.2 x.1)

private theorem size_step (b : Axis d) (t : RawQ) (x : Duo d) :
    size (step b t x) = size (step b t ([], [])) + 136 * size x := by
  unfold size step
  dsimp only
  rw [ink_majority b _ _ x.1, ink_majority (mate b) _ _ x.2]
  omega

@[local nc]
private theorem runs_step {b : α → Axis d} {t x}
    (hb : Runs .nc C b) (ht : Runs .nc C t) (hx : Runs .nc C x) :
    Runs .nc C (fun a => step (b a) (t a) (x a)) := by
  unfold step majorityWord inflate
  nc

private def scale (A : RawQ) (m i : ℕ) : RawQ := ((ratio ^ (m - i) : ℕ) : RawQ) * A

private theorem scale_self (A : RawQ) (m : ℕ) : scale A m m = A := by
  ext <;> simp [scale]

private theorem scale_next (A : RawQ) {m i : ℕ} (hi : i < m) :
    inflate (scale A m (i + 1)) = scale A m i := by
  unfold inflate scale
  rw [show m - i = (m - (i + 1)) + 1 by omega, pow_succ']
  ext <;> simp [mul_assoc]

private def row (a b : Axis d) (l : Aff) (m : ℕ) (A : RawQ) (i : ℕ) : Duo d :=
  (roundWord a l i b (scale A m i), roundWord a l i (mate b) (scale A m i))

private theorem row_next (a b : Axis d) (l : Aff) (m : ℕ) (A : RawQ) (i : ℕ) (hi : i < m) :
    row a b l m A (i + 1) = step b (scale A m (i + 1)) (row a b l m A i) := by
  simp only [row, roundWord, mate_mate, step, scale_next _ hi]

@[local nc]
private theorem runs_scale {A : α → RawQ} {m i}
    (hA : Runs .nc C A) (hm : Runs .nc C m) (pm : C.Poly m) (hi : Runs .nc C i) :
    Runs .nc C (fun x => scale (A x) (m x) (i x)) := by
  unfold scale
  have : C.Poly (fun a => m a - i a) := pm.mono (Eventually.of_forall fun _ => Nat.sub_le ..)
  nc

private theorem row_bound (a b : Axis d) (l : Aff) (m : ℕ) (A : RawQ) (M : ℕ)
    (hs : ∀ i < m, size (step b (scale A m (i + 1)) ([], [])) ≤ M)
    {i : ℕ} (hi : i ≤ m) :
    (code (row a b l m A i)).size ≤
      4 * ((2 ^ m) ^ 8 * (M + size (row a b l m A 0))) := by
  apply (code_size _).trans
  apply Nat.mul_le_mul_left
  rw [← pow_mul, Nat.mul_comm m, pow_mul]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
  induction i with
  | zero => rw [pow_zero, one_mul]; exact Nat.le_add_left ..
  | succ i ih =>
    rw [row_next _ _ _ _ _ _ hi, size_step, pow_succ', mul_assoc]
    have hx := ih (Nat.le_of_succ_le hi)
    have hy : M ≤ (2 ^ 8) ^ i * (M + size (row a b l m A 0)) :=
      (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
    have := hs i hi
    omega

variable {a b : α → Axis d} {l : α → Aff} {m : α → ℕ} {A t : α → RawQ}

@[local nc]
private theorem runs_round
    (ha : Runs .nc C a) (hb : Runs .nc C b) (hl : Runs .nc C l) (hm : Runs .nc C m)
    (pm : C.Poly (fun x => 2 ^ m x)) (hA : Runs .nc C A) :
    Runs .nc C (fun x => roundWord (a x) (l x) (m x) (b x) (A x)) := by
  have bm : Polylog C.l C.n m := pm.size_polylog.mono (Eventually.of_forall fun _ => by
    rw [Nat.size_pow]; exact Nat.le_succ _)
  have : C.Poly m := bm.poly
  let s (x) := row (a x) (b x) (l x) (m x) (A x)
  suffices h : Runs .nc C (fun x => s x (m x)) by
    simpa only [s, row, scale_self] using h.fst
  have h₀ : Runs .nc C (fun x => s x 0) := by
    simp only [s, row, roundWord, affineWord]
    nc
  refine Runs.iter s hm bm ?_ h₀ ?_
  · have he := Ext.over hm.small
    have hr : Runs .nc (C.over m hm.small) (fun x =>
        step (b x.1) (scale (A x.1) (m x.1) (x.2 + 1)) ([], [])) := by
      nc [Runs.index (m := .nc) hm.small]
    obtain ⟨k, hk⟩ := poly_size hr
    obtain ⟨j, hj⟩ := (NC.IsPoly.const 4).mul
      ((pm.pow 8).mul ((NC.IsPoly.base k).add (poly_size h₀)))
    use j
    filter_upwards [hj, C.eventually_over.mp hk] with x hjx hkx i hi
    exact (row_bound _ _ _ _ _ _ hkx hi).trans hjx
  · intro γ D p e i hi him h
    have h' : Runs .nc D (fun x => step (b (p x)) (scale (A (p x)) (m (p x)) (i x + 1))
        (s (p x) (i x))) := by nc
    exact h'.congr (him.mono fun _ hx => (row_next _ _ _ _ _ _ hx).symm)

variable (ha : Runs .nc C a) (hb : Runs .nc C b) (hl : Runs .nc C l)
variable (hm : Runs .nc C m) (pm : C.Poly (fun x => 2 ^ m x))
variable (hA : Runs .nc C A) (ht : Runs .nc C t)
include ha hb hl hm pm hA ht

@[nc]
theorem runs_edge :
    Runs .nc C (fun x => edgeWord (a x) (b x) (l x) (m x) (A x) (t x)) := by
  unfold edgeWord affineWord scalar selectorWord sumWord
  nc

@[nc]
theorem runs_signal {fl : α → Flavor} (hf : Runs .nc C fl) :
    Runs .nc C (fun x => signalWord (a x) (b x) (fl x) (l x) (m x) (A x) (t x)) := by
  refine hf.finite_bind (g := fun x f => signalWord _ _ f _ _ _ _) ?_
  intro f
  cases f <;>
    simp only [signalWord, scalar, selectorWord, quadratic, oddBlock, sumWord] <;> nc

end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Stretch
