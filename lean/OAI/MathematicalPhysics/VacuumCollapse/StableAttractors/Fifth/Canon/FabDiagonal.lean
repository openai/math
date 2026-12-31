module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonEngineDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonFaces
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-!
# Off-resonant diagonal inversion and triangular recurrence

We treat three families of waves together: linearized metric,
constraint, and gauge. On any off-resonant proper face (a pair or
triple), the operator there has a scalar principal part and a
contractive relative remainder. This gives solvability, bounds
and uniqueness among priced solutions. For later use we also
estimate, under sharper hypotheses, the remainder compared with
transport on resonant (single) faces.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open scoped ER.Tensor Price Reckon

open ER Finset DualNumber
open Ring (inverse)
open scoped Reckon.DualCache

variable {R : Type} [CommRing R] [Algebra ℚ R] {D : Diff (Fin 4) R}
variable {W : Worth R} {ι : Type}

namespace Fab

/-! ## Scalar inversion and contractive solution -/

/-- Round-trip budget for a unit. -/
structure Stamp (W : Worth R) (p : ℝ) (x : R) : Prop where
  unit : IsUnit x
  cost : W.pay p x
  inv : W.pay (-p) (inverse x)

variable {p q : ℝ}

namespace Stamp

variable {x y : R}

theorem left (h : Stamp W p x) : inverse x * x = 1 :=
  Ring.inverse_mul_cancel _ h.unit

theorem right (h : Stamp W p x) : x * inverse x = 1 :=
  Ring.mul_inverse_cancel _ h.unit

theorem undo (h : Stamp W p x) (v : ι → R) :
    inverse x • (x • v) = v := by rw [smul_smul, h.left, one_smul]

theorem do_undo (h : Stamp W p x) (v : ι → R) :
    x • inverse x • v = v := by rw [smul_smul, h.right, one_smul]

theorem of_product (c : W.pay p x) (cy : W.pay (-p) y) (e : x*y = 1) :
    Stamp W p x := by
  have u := isUnit_iff_exists_inv.mpr ⟨_, e⟩
  exact ⟨u, c, u.mul_left_cancel ((Ring.mul_inverse_cancel _ u).trans e.symm) ▸ cy⟩

theorem mul (h : Stamp W p x) (k : Stamp W q y) : Stamp W (p+q) (x*y) := by
  refine ⟨h.unit.mul k.unit, h.cost.mul k.cost, ?_⟩
  rw [Ring.inverse_mul (.inl h.unit), neg_add_rev]
  exact k.inv.mul h.inv

theorem two : Stamp W 0 (2 : R) :=
  of_product (by reckon) (by reckon) ((two_mul _).trans half_add_half)

theorem imag (c : W.pay 0 x) (e : x*x = -1) : Stamp W 0 x :=
  of_product c (by rw [neg_zero]; exact c.neg) (by rw [mul_neg, e, neg_neg])

end Stamp

theorem stamp_r {b : Sheet R} (g : b.Funded W p) : Stamp W 0 b.r :=
  .of_product g.r (by rw [neg_zero]; exact g.u _) ((mul_comm ..).trans g.mul)

/-- Some vector price is available. -/
def Priced (W : Worth R) (v : ι → R) : Prop := ∃ a, W.vec a v

/-- Every entry of the algebra has finite price. -/
def All (W : Worth R) : Prop := ∀ x, ∃ a, W.pay a x

theorem Priced.sub {x y : ι → R} (h : Priced W x) (g : Priced W y) : Priced W (x-y) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  exact ⟨max a b, (ha.mono (le_max_left ..)).sub (hb.mono (le_max_right ..))⟩

theorem Priced.boost {x : ι → R} (hx : Priced W x) (hq : q < 0)
    (step : ∀ a, p ≤ a → W.vec a x → W.vec (max p (a+q)) x) :
    W.vec p x := by
  simp_rw [← sub_neg_eq_add] at step
  apply Worth.bootstrap (P := fun a => W.vec a x) (neg_pos.mpr hq) _ step
  obtain ⟨a, ha⟩ := hx
  exact ⟨max p a, le_max_left .., ha.mono (le_max_right ..)⟩

theorem All.vector [Finite ι] (h : All W) (v : ι → R) : Priced W v := by
  choose a ha using fun i => h (v i)
  obtain ⟨b, hb⟩ := Finite.exists_le a
  exact ⟨b, fun i => (ha i).mono (hb i)⟩

theorem zero_vec (s : W.Separates) {x : ι → R} (h : ∀ a, W.vec a x) : x = 0 :=
  funext fun i => s _ (fun a => h a i)

/-- Fixed point on the complete algebra. -/
theorem fixed [Finite ι] (w : W.Complete) (h : All W)
    (f : (ι → R) → ι → R) (hq : q < 0)
    (step : ∀ {x y a}, W.vec a (x-y) → W.vec (a+q) (f x - f y)) :
    ∃ x, f x = x := by
  let v (n : ℕ) := f^[n] 0
  have recu (n) : v (n+1) = f (v n) := Function.iterate_succ_apply' ..
  obtain ⟨a, ha⟩ := h.vector (v 1 - v 0)
  have c (n : ℕ) : W.vec (a-n*(-q)) (v (n+1) - v n) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero] using ha
    | succ n ih =>
      simpa only [← recu, Nat.cast_succ, add_mul, one_mul, ← sub_sub, sub_neg_eq_add] using step ih
  have qp := neg_pos.mpr hq
  choose x hx using fun i => w.converge (fun n => v n i) a _ qp (fun n => c n i)
  have lim (n : ℕ) : W.vec (a-n*(-q)) (v n - x) := fun i => hx i n
  refine ⟨x, sub_eq_zero.mp (zero_vec w.separates (fun b => ?_))⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((a-b)/(-q))
  rw [div_lt_iff₀ qp] at hn
  have one := (step (lim n)).mono (b := b) (by price)
  rw [← recu] at one
  have two := lim (n+1)
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at two
  simpa only [sub_sub_sub_cancel_left] using (two.mono (by price) : W.vec b _).sub one

theorem separates_dual (h : W.Separates) (p : ℝ) : (W.dual p).Separates :=
  fun _ hx => TrivSqZeroExt.ext (h _ fun a => (hx a).1)
    (h _ fun a => ((hx (a-p)).2).mono (by price))

theorem complete_dual (h : W.Complete) (p : ℝ) : (W.dual p).Complete where
  separates := separates_dual h.separates p
  converge f a d hd hf := by
    obtain ⟨x, hx⟩ := h.converge (fun i => (f i).fst) a d hd (fun i => (hf i).1)
    obtain ⟨y, hy⟩ := h.converge (fun i => (f i).snd) (a+p) d hd
      (fun i => ((hf i).2).mono (by price))
    exact ⟨⟨x, y⟩, fun i => ⟨hx i, (hy i).mono (by price)⟩⟩

/-- Subtractive operator approximated by a scalar of price g,
to relative price σ < 0. -/
structure Elliptic (W : Worth R) (g : ℝ) (F : (ι → R) → ι → R) : Prop where
  sub (x y) : F (x-y) = F x - F y
  approx : ∃ σ < 0, ∃ m, Stamp W g m ∧
    ∀ {a x}, W.vec a x → W.vec (a+g+σ) (F x - m • x)

namespace Elliptic

variable {F : (ι → R) → ι → R} {g : ℝ} (e : Elliptic W g F)
include e

/-- Inverse price estimate. -/
theorem bound {x} (h : Priced W x) (hf : W.vec p (F x)) :
    W.vec (p-g) x := by
  obtain ⟨σ, hs, m, hm, step⟩ := e.approx
  apply h.boost hs
  intro a _ hx
  rw [← hm.undo x, ← sub_sub_cancel (F x) (m • x)]
  reckon only [hm.inv, hf, step hx]

theorem inject (s : W.Separates) {x} (h : Priced W x) (hf : F x = 0) : x = 0 :=
  zero_vec s fun a => (e.bound h (p := a+g) (by rw [hf]; exact .zero)).mono (by price)

/-- Exact solution by a contracting iteration. -/
theorem solve [Finite ι] (w : W.Complete) (h : All W) (v) : ∃ x, F x = v := by
  obtain ⟨σ, hs, m, hm, step⟩ := e.approx
  let f x := inverse m • (v - (F x - m • x))
  have k {x y a} (hxy : W.vec a (x-y)) : W.vec (a+σ) (f x - f y) := by
    unfold f
    rw [← smul_sub, sub_sub_sub_cancel_left, ← neg_sub (_ - m • x),
      sub_sub_sub_comm, ← smul_sub, ← e.sub]
    reckon only [hm.inv, step hxy]
  obtain ⟨x, hx⟩ := fixed w h f hs k
  unfold f at hx
  have r := congrArg (m • ·) hx
  rw [hm.do_undo, sub_eq_iff_eq_add, add_sub_cancel] at r
  exact ⟨x, r.symm⟩

end Elliptic

/-! ## Three wave operators -/

/-- Metric, constraint, and gauge. -/
inductive BranchOp : Type → Type
  | e : BranchOp IdS
  | c : BranchOp (Fin 4)
  | x : BranchOp (Fin 4)

section
variable (b : Sheet R) (D)

/-- Second-order wave operator in a slot. -/
def op (k : BranchOp ι) (w : Four R) : (ι → R) → ι → R :=
  match k with
  | .e => b.slotF D w
  | .c => b.slotCAux D w
  | .x => b.slotXAux D w

/-- At frequency zero this is the unshifted operator. -/
def wave (k : BranchOp ι) : (ι → R) → ι → R :=
  match k with
  | .e => fun v => b.linF D (Sheet.wave v)
  | .c => b.cAux D
  | .x => b.xAux D

/-- First-order term of the operator (before normalization). -/
def firstOp (k : BranchOp ι) : Four (ι → R) → ι → R :=
  match k with
  | .e => Raw.eFirst b.g b.u (d4 D b.g) b.a
  | .c => Raw.cFirst b.g b.u b.a (b.C D)
  | .x => Raw.xFirst b.u b.a (b.C D)

end

section

variable (D) {b : Sheet R}

theorem first_linear (b : Sheet R) (k : BranchOp ι) : IsLinearMap R (firstOp D b k) := by
  cases k with
  | e => exact Raw.eFirst_linear ..
  | c => exact Raw.cFirst_linear ..
  | x => exact Raw.xFirst_linear ..

theorem wave_linear (g : b.Good) (k : BranchOp ι) : D.Linear (wave D b k) := by
  cases k with
  | c => exact g.cAux_linear _
  | x => exact g.xAux_linear _
  | e =>
    constructor
    · intro x y; simp only [wave, (Sheet.wave_linear D).add, (g.linF_linear D).add]
    · intro c h x; simp only [wave, (Sheet.wave_linear D).smul h, (g.linF_linear D).smul h]

/-- Operator contraction with a vector field. -/
def steer (V : Four R) (x : ι → R) : ι → R :=
  fun k => ∑ i, V i * D i (x k)

omit [Algebra ℚ R] in
theorem steer_linear (V : Four R) : D.Linear (steer D V (ι := ι)) where
  add x y := by funext k; simp [steer, D.add, mul_add, sum_add_distrib]
  smul {c} h x := by
    funext k; simp [steer, D.mul, h, mul_sum, mul_left_comm]

/-- Contraction against a gradient. -/
def bend (u : Ten R) (w : Four R) : R :=
  ∑ i, ∑ j, unpack u i j * D i (w j)

private theorem shift_wave (u : Ten R) (w : Four R) (v : ι → R) :
    Raw.wave u (D.shh w v) =
      Raw.wave u (dd4 D v) +
      ((2:R) • steer D (Raw.mv u w) v + (Raw.quad u w + bend D u w) • v) := by
  ein_tensor [Raw.wave, Diff.shh, Diff.sh, Diff.shift, dd4, D.add, D.mul, steer,
    Raw.mv, Raw.quad, Raw.bil, bend]

private theorem shift_aux (g : b.Good) (k : BranchOp ι) (w : Four R) (v : ι → R) :
    op D b k w v - wave D b k v = b.r •
      ((Raw.wave b.u (D.shh w v) + firstOp D b k (D.sh w v)) -
       (Raw.wave b.u (dd4 D v) + firstOp D b k (d4 D v))) := by
  have cancel_low (x y x' y' z : Four R) :
      b.r • (x + (y + z)) - b.r • (x' + (y' + z)) = b.r • ((x+y) - (x'+y')) := by
    rw [← smul_sub, ← add_assoc, ← add_assoc x', add_sub_add_right_eq_sub]
  cases k with
  | c | x => exact cancel_low ..
  | e =>
    have t := Inp.linF_decomp (j := b.inp D) g.inv b.r
    simp only [op, wave, Sheet.slotF, Sheet.linF]
    rw [Sheet.wave_inp, t (Inp.metricInput D v), t (Sheet.slotInp D w v), smul_sub]
    exact add_sub_add_right_eq_sub ..

theorem op_eq (g : b.Good) (k : BranchOp ι) (w : Four R) (v : ι → R) :
    op D b k w v = wave D b k v + b.r •
      ((2:R) • steer D (Raw.mv b.u w) v +
       (Raw.quad b.u w + bend D b.u w) • v +
       firstOp D b k (fun i => w i • v)) := by
  rw [← sub_eq_iff_eq_add', shift_aux D g, shift_wave,
    show D.sh w v = d4 D v + fun i => w i • v from rfl,
    (first_linear D b k).map_add, add_add_add_comm, add_sub_cancel_left]

theorem op_linear (g : b.Good) (k : BranchOp ι) (w : Four R) :
    D.Linear (op D b k w) where
  add x y := by
    have e : (fun i => w i • (x+y)) = (fun i => w i • x) + fun i => w i • y :=
      funext fun i => smul_add _ _ _
    rw [op_eq D g, op_eq D g, op_eq D g, (wave_linear D g k).add, (steer_linear D _).add,
      e, (first_linear D b k).map_add, smul_add (2:R), smul_add _ x y,
      add_add_add_comm ((2:R) • _), add_add_add_comm ((2:R) • _ + _), smul_add b.r,
      add_add_add_comm]
  smul {c} h x := by
    have e : (fun i => w i • c • x) = c • fun i => w i • x :=
      funext fun i => smul_comm _ _ _
    rw [op_eq D g, op_eq D g, (wave_linear D g k).smul h, (steer_linear D _).smul h,
      e, (first_linear D b k).map_smul, smul_comm (2:R), smul_comm _ c x,
      ← smul_add, ← smul_add, smul_comm b.r, ← smul_add]

theorem wave_cost {σ : ℝ} (s : W.Slope σ D) (h : b.Funded W σ) (k : BranchOp ι)
    {v : ι → R} (c : W.vec p v) : W.vec (p+2*σ) (wave D b k v) := by
  cases k <;> simp only [wave] <;> reckon

theorem first_cost {σ z : ℝ} (h : b.Funded W σ) (k : BranchOp ι)
    (dg : ∀ i, W.vec z (d4 D b.g i)) (aux : W.vec z b.a)
    {dv : Four (ι → R)} (c : ∀ i, W.vec p (dv i)) :
    W.vec (p+z) (firstOp D b k dv) := by
  have hC : W.vec z (b.C D) := by
    change W.vec z (Raw.C b.g b.u (d4 D b.g) b.a)
    reckon
  cases k <;> simp only [firstOp] <;> reckon

attribute [local reckon_unfold] steer bend

/-- A good approximate value of the quadratic symbol gives ellipticity. -/
theorem elliptic_of_quad {σ g : ℝ} (hs : σ < 0) (hg : 0 ≤ g)
    (s : W.Slope σ D) (h : b.Funded W σ) (k : BranchOp ι)
    {w : Four R} (c : W.vec g w) {m : R} (cm : Stamp W g m)
    (quad : W.pay (g+σ) (Raw.quad b.u w - m)) :
    Elliptic W g (op D b k w) := by
  have r : Stamp W g (b.r*m) := zero_add g ▸ (stamp_r h).mul cm
  refine ⟨(op_linear D h.toGood k w).sub, σ, hs, _, r, ?_⟩
  intro p x cx
  have ts : W.vec (g+p+σ) (firstOp D b k (fun i => w i • x)) := by
    apply first_cost D h k _ h.aux (by intro; reckon)
    intro i; reckon
  rw [op_eq D h.toGood, ← smul_smul, add_sub_assoc, ← smul_sub,
    add_sub_right_comm, add_sub_assoc, ← sub_smul, add_sub_right_comm]
  reckon [wave_cost D s h k cx]

omit [Algebra ℚ R] in
private theorem steer_sub (V Y : Four R) (l : R) (v : ι → R) :
    steer D V v - l • steer D Y v = steer D (V - l • Y) v := by
  funext i
  simp [steer, mul_sum, sub_mul, mul_assoc, sum_sub_distrib]

/-- Comparison to transport for a resonant frequency.
g: price of l. z: first-order coefficient and geometry derivative price. -/
theorem op_transport {σ z g : ℝ} (gap : 2*σ ≤ g+z)
    (s : W.Slope σ D) (h : b.Funded W σ) (k : BranchOp ι)
    (dg : ∀ i, W.vec z (d4 D b.g i)) (aux : W.vec z b.a)
    {w V : Four R} {l : R} (c : W.vec g w) (dc : ∀ i, W.vec (g+z) (d4 D w i))
    (quad : W.pay (g+z) (Raw.quad b.u w))
    (axis : W.vec (g+z-σ) (Raw.mv b.u w - l • V))
    {x : ι → R} (cx : W.vec p x) :
    W.vec (p+g+z) (op D b k w x - (b.r * (2*l)) • steer D V x) := by
  have ts : W.vec (g+p+z) (firstOp D b k (fun i => w i • x)) :=
    first_cost D h k dg aux (by intro; reckon)
  have dw (i j) : W.pay (g+z) (D i (w j)) := dc i j
  rw [op_eq D h.toGood, ← smul_smul, ← smul_smul, add_sub_assoc, ← smul_sub,
    add_sub_right_comm, add_sub_right_comm, ← smul_sub, steer_sub]
  reckon [wave_cost D s h k cx]

end

/-! ## Slot frequencies -/

variable {e d : ℝ} {r : Rig D} {b : Sheet R}

/-- Carrier frequency factor. -/
def sharp (r : Rig D) (j : Slot) : R := inverse r.h * r.imag j

theorem sharp_const (r : Rig D) (j : Slot) (i) : D i (sharp r j) = 0 := by
  rw [sharp, D.mul, r.const_inverse, r.const_imag, zero_mul, mul_zero, zero_add]

theorem freq (r : Rig D) (j : Slot) :
    r.high.freq j = r.low.freq j + sharp r j • r.P j.1 := rfl

theorem bass (r : Rig D) (j : Slot) :
    r.low.freq j = (if j.2 then r.i else 0) • r.a j.1 := by
  simp only [Rig.low]; split
  · rfl
  · rw [zero_smul]

theorem freq_pair (r : Rig D) (a : Bool) :
    r.high.freqAt (both a) = r.i • r.a a := by
  funext i
  simp [Diff.Twist.freqAt, both, freq, bass, sharp, Rig.imag]

theorem freq_triple (r : Rig D) (j : Slot) :
    r.high.freqAt (triple j) = r.high.freq j + r.i • r.a (!j.1) := by
  rw [← freq_pair]
  funext i
  exact sum_insert (by simp)

theorem freq_mixed (r : Rig D) (a b : Bool) :
    r.high.freqAt (mixed a b) = r.high.freq (false, a) + r.high.freq (true, b) := by
  funext i
  simp [Diff.Twist.freqAt, mixed]

section

variable (u v : Ten R) (A B X Y : Four R) (l m : R)

theorem quad_add :
    Raw.quad u (A+B) =
      Raw.quad u A + Raw.quad u B + 2 * Raw.bil u A B := by
  ein_tensor [Raw.quad, Raw.bil]

theorem quad_sub :
    Raw.quad u A =
      Raw.quad v A + Raw.quad (u-v) A := by
  ein_tensor [Raw.quad, Raw.bil]

theorem quad_smul : Raw.quad u (l • A) = l*l * Raw.quad u A := by
  ein_tensor [Raw.quad, Raw.bil]

theorem bil_smul : Raw.bil u (l • A) (m • B) = l*m * Raw.bil u A B := by
  ein_tensor [Raw.bil]

private theorem bil_err :
    Raw.bil u A B - Raw.bil u X Y =
      Raw.bil u (A-X) B + Raw.bil u X (B-Y) := by
  ein_tensor [Raw.bil]

end

end Fab

namespace Rig.Stage

open Fab
variable {e d : ℝ} {r : Rig D} {b : Sheet R}
variable (h : r.Stage W e d b)
include h

private theorem bass_factor (j : Slot) : W.pay 0 (if j.2 then r.i else 0) := by
  reckon [h.sized.i]

theorem low (j : Slot) : W.vec 0 (r.low.freq j) := by
  rw [bass]; reckon [h.bass_factor j, h.sized.a]

theorem imag_cost (j) : W.pay 0 (r.imag j) := by
  unfold Rig.imag; reckon [h.sized.I]

theorem i_stamp : Stamp W 0 r.i := .imag h.sized.i r.i_sq

theorem sharp_stamp (j) : Stamp W (1-e) (sharp r j) := by
  have a := Stamp.imag (h.imag_cost j) (by unfold Rig.imag; split <;> simp [r.I_sq])
  have c := Stamp.of_product h.sized.inv_h (h.sized.h.mono (by price))
    (Ring.inverse_mul_cancel _ r.unit_h)
  simpa only [add_zero] using! c.mul a

theorem frequency (j) : W.vec (1-e) (r.high.freq j) := by
  rw [freq]; reckon [h.low j, (h.sharp_stamp j).cost, h.sized.P, h.hi]

theorem slope_hi : W.Slope (1-e) D :=
  h.slope.mono (by price [h.hi, h.lt])

theorem twist (p) : (W.nil p).Slope (1-e) r.high.diff :=
  h.slope_hi.twist h.frequency p

theorem funded_hi : b.Funded W (1-e) :=
  h.funded.mono (by price [h.hi, h.lt])

/-- Self symbol. λ² times a null defect, + λ times orthogonality,
plus a bounded low frequency term. -/
private theorem self_low (j) :
    W.pay ((1-e)-e) (Raw.quad r.base.u (r.high.freq j)) := by
  rw [freq, bass, quad_add, quad_smul, quad_smul, bil_smul]
  reckon [h.bass_factor j, h.sized.a, h.sized.base, (h.sharp_stamp j).cost, h.hi,
    h.sized.null, h.sized.ortho]

theorem self_here (j) :
    W.pay ((1-e)-e) (Raw.quad b.u (r.high.freq j)) := by
  rw [quad_sub _ r.base.u]
  reckon [h.close, h.frequency j, h.self_low j]

private theorem via_base (k : BranchOp ι) {w : Four R} {p g : ℝ}
    (c : W.vec p w) (pg : p ≤ g) (non : 0 ≤ g) (gap : p+p-1 ≤ g+(d-e))
    {m : R} (stamp : Stamp W g m)
    (quad : W.pay (g+(d-e)) (Raw.quad r.base.u w - m)) :
    Elliptic W g (op D b k w) := by
  apply elliptic_of_quad D (sub_neg.mpr h.lt) non h.slope h.funded k (c.mono pg) stamp
  rw [quad_sub _ r.base.u, add_sub_right_comm]
  reckon [h.close]

theorem pair (k : BranchOp ι) (a : Bool) :
    Elliptic W 0 (op D b k (r.high.freqAt (both a))) := by
  rw [freq_pair]
  have t : Stamp W 0 (Raw.quad r.base.u (r.a a)) :=
    ⟨r.self _, by reckon [h.sized.a, h.sized.base], by rw [neg_zero]; exact h.sized.self _⟩
  have t' := (h.i_stamp.mul h.i_stamp).mul t
  rw [add_zero, add_zero] at t'
  refine h.via_base k ?_ le_rfl le_rfl (by price [h.hi, h.nonneg]) t' ?_
  · reckon [h.sized.i, h.sized.a]
  · rw [quad_smul, sub_self]; exact .zero

/-- Interaction of a single carrier with frequency B in the other beam.
There is a beat of price 1-e plus the price of B, as their
leading directions pair nontrivially. -/
private theorem beat (k : BranchOp ι) (j : Slot) {B Y : Four R} {g : ℝ} {c : R}
    (nn : 0 ≤ g) (hi : g ≤ 1-e) (billed : W.vec g B)
    (small : W.pay ((1-e)-e) (Raw.quad r.base.u B))
    (stamp : Stamp W g c)
    (pairs : Stamp W 0 (Raw.bil r.base.u (r.P j.1) Y))
    (rest : W.vec (g+(d-e)) (B - c • Y)) :
    Elliptic W ((1-e)+g) (op D b k (r.high.freq j + B)) := by
  have cross : Stamp W ((1-e)+g)
      (Raw.bil r.base.u (sharp r j • r.P j.1) (c • Y)) := by
    rw [bil_smul]
    simpa only [add_zero] using ((h.sharp_stamp j).mul stamp).mul pairs
  have m := Stamp.two.mul cross
  rw [zero_add] at m
  apply h.via_base k ((h.frequency j).add (billed.mono hi))
    (by price) (by price) (by price [h.nonneg]) m
  have low : W.vec 0 (r.high.freq j - sharp r j • r.P j.1) := by
    rw [freq, add_sub_cancel_right]; exact h.low j
  rw [quad_add, add_sub_assoc, ← mul_sub, bil_err]
  reckon [h.self_low j, h.sized.base, h.sized.P, (h.sharp_stamp j).cost, h.nonneg, h.hi]

theorem mixed_pair (k : BranchOp ι) (a c : Bool) :
    Elliptic W (2*(1-e)) (op D b k (r.high.freqAt (mixed a c))) := by
  rw [freq_mixed, two_mul]
  refine h.beat k _ (Y := r.P true) (by price [h.hi]) le_rfl
    (h.frequency _) (h.self_low _) (h.sharp_stamp (true, c)) ?_ ?_
  · exact ⟨r.cross _, by reckon [h.sized.P, h.sized.base],
      by rw [neg_zero]; exact h.sized.cross _⟩
  · rw [freq, add_sub_cancel_right]
    exact (h.low _).mono (by price [h.hi, h.nonneg])

theorem across_stamp (i : Bool) : Stamp W 0 (Raw.bil r.base.u (r.a (!i)) (r.P i)) where
  unit := by simpa using r.across (!i)
  cost := by reckon [h.sized.a, h.sized.P, h.sized.base]
  inv := by simpa using h.sized.across (!i)

theorem triple_beat (k : BranchOp ι) (j : Slot) :
    Elliptic W (1-e) (op D b k (r.high.freqAt (triple j))) := by
  rw [freq_triple, ← add_zero (1-e)]
  have y : W.vec 0 (r.i • r.a (!j.1)) := by reckon [h.sized.i, h.sized.a]
  refine h.beat k j (Y := r.a (!j.1)) le_rfl (by price [h.hi]) y
    (by reckon [h.sized.base, h.hi]) h.i_stamp ?_ ?_
  · rw [Raw.bil_comm]; exact h.across_stamp _
  · rw [sub_self]; exact .zero

theorem off (k : BranchOp ι) (s : Chord) (card : 2 ≤ s.card) (proper : s ≠ univ) :
    ∃ g, 0 ≤ g ∧ Elliptic W g (op D b k (r.high.freqAt s)) := by
  cases s using Chord.cases with
  | empty | single => simp at card
  | pair a => exact ⟨_, le_rfl, h.pair k a⟩
  | pair' a c => exact ⟨_, by price [h.hi], h.mixed_pair k a c⟩
  | last j => exact ⟨_, by price [h.hi], h.triple_beat k j⟩
  | full => exact (proper rfl).elim

end Rig.Stage

namespace Fab

variable {e d z : ℝ} {r : Rig D} {b : Sheet R}

/-- Inputs to the sharp single-slot transport estimate. The
near-direction condition selects the transport field V, which need
not vary even on dual coefficients. -/
structure Glide (r : Rig D) (W : Worth R) (e d z : ℝ) (b : Sheet R)
    (j : Slot) (V : Four R) : Prop extends r.Stage W e d b where
  z_nonneg : 0 ≤ z
  dP (i) : W.vec (z-e) (d4 D (r.P j.1) i)
  dg (i) : W.vec (z-e) (d4 D b.g i)
  da : W.vec (z-e) b.a
  direction : W.vec (z-d) (Raw.mv b.u (r.P j.1) - V)

/-- Leading transport factor. -/
def speed (r : Rig D) (b : Sheet R) (j : Slot) : R :=
  b.r * (2 * sharp r j)

variable {j : Slot} {V : Four R}

namespace Glide

variable (h : Glide r W e d z b j V)
include h

theorem stamp : Stamp W (1-e) (speed r b j) := by
  simpa only [zero_add, speed] using (stamp_r h.funded).mul (Stamp.two.mul (h.sharp_stamp j))

private theorem dc (i) : W.vec (1-e+(z-e)) (d4 D (r.high.freq j) i) := by
  intro k
  rw [freq]
  change W.pay _ (D i (_ + _ * _))
  rw [D.add, D.mul, sharp_const, zero_mul, zero_add]
  have dp : W.pay (z-e) (D i (r.P j.1 k)) := h.dP i k
  reckon [h.slope, h.low j, (h.sharp_stamp j).cost, h.z_nonneg, h.hi, h.lt]

omit h in
private theorem mv_add (u : Ten R) (A B : Four R) (l : R) :
    Raw.mv u (A + l • B) = Raw.mv u A + l • Raw.mv u B := by
  ein_tensor [Raw.mv]

private theorem axis : W.vec (1-e+(z-e)-(d-e))
    (Raw.mv b.u (r.high.freq j) - sharp r j • V) := by
  rw [freq, mv_add, add_sub_assoc (Raw.mv _ _), ← smul_sub]
  reckon [h.funded, h.low j, (h.sharp_stamp j).cost, h.direction, h.z_nonneg, h.lt, h.hi]

theorem error (k : BranchOp ι) {x : ι → R} {a} (c : W.vec a x) :
    W.vec (a+z-e) (inverse (speed r b j) • op D b k (r.high.freq j) x - steer D V x) := by
  have quad := (h.self_here j).mono (b := 1-e+(z-e)) (by price [h.z_nonneg])
  have t := op_transport D (by price [h.z_nonneg, h.lt, h.hi])
    h.slope h.funded k h.dg h.da (h.frequency j) h.dc quad h.axis c
  rw [← h.stamp.undo (steer D V x), ← smul_sub]
  exact (t.smul h.stamp.inv).mono (by price)

end Glide
end Fab

/-! ## Triangular fill and estimates

With diagonal inversion available we can fill all higher proper
slots, and have bounds and uniqueness. The same procedure is used
for nonlinear (metric) and linear operators.
-/

namespace Fab

open Nil

/-- Off-resonant proper higher slot. -/
structure Off (s : Chord) : Prop where
  card : 2 ≤ s.card
  proper : s ≠ univ

variable {s : Chord}

theorem Off.nonempty (h : Off s) : s.Nonempty :=
  card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) h.card)

theorem off_empty : ¬ Off ∅ := fun h => by simpa using h.card
theorem off_slot (j) : ¬ Off {j} := fun h => by simpa using h.card
theorem off_univ : ¬ Off univ := fun h => h.proper rfl

theorem off_of (c : 2 ≤ s.card) (t : s.card < 4) : Off s :=
  ⟨c, by rintro rfl; simp at t⟩

theorem off_triple (j) : Off (triple j) := off_of (by simp) (by simp)

theorem empty_ne_top : (∅ : Chord) ≠ univ :=
  ne_of_apply_ne card (by simp)

theorem slot_ne_top (j : Slot) : ({j} : Chord) ≠ univ :=
  ne_of_apply_ne card (by simp)

theorem small_cases (proper : s ≠ univ) : s = ∅ ∨ (∃ j, s = {j}) ∨ Off s := by
  rcases le_or_gt 2 s.card with h|h
  · exact .inr (.inr ⟨h, proper⟩)
  · rw [← card_eq_zero, ← card_eq_one]; omega

variable {x y : ι → Band R} {p : Slot → ℝ} {a : ℝ}

/-- Extension of slot prices by summation. -/
def fare (p : Slot → ℝ) (s : Chord) : ℝ := ∑ j ∈ s, p j

@[simp] theorem fare_empty : fare p ∅ = 0 := sum_empty
@[simp] theorem fare_slot (j) : fare p {j} = p j := sum_singleton ..

theorem pieces :
    (W.nil p).vec a x ↔ ∀ s, W.vec (a+fare p s) (coeffV x s) :=
  ⟨fun h s i => h i s, fun h i s => h s i⟩

/-- Proper-slot vector price. -/
def Covered (W : Worth R) (p : Slot → ℝ) (a : ℝ) (x : ι → Band R) : Prop :=
  ∀ s, s ≠ univ → W.vec (a+fare p s) (coeffV x s)

theorem Covered.chop : Covered W p a x ↔ (W.nil p).vec a (vecMap Nil.chop x) := by
  constructor
  · intro h i s
    rw [vecMap, Nil.coeff_chop]; split
    · exact .zero
    · exact h s ‹_› i
  · intro h s hs i
    have k := h i s
    rw [vecMap, Nil.coeff_chop, ite_eq_right hs] at k
    exact k

variable {e d : ℝ}

/-- Abstract recurrence with wave diagonal. The anchor fixes the value
on the empty set; no compatibility across different anchors needed. -/
structure Steps (r : Rig D) (b : Sheet R) (k : BranchOp ι) (v : ι → R)
    (F : (ι → Band R) → ι → Band R) : Prop where
  diag {x y : ι → Band R} : coeffV x ∅ = v → coeffV y ∅ = v → ∀ s, Off s →
    (∀ t, t ⊂ s → coeffV x t = coeffV y t) →
    coeffV (F x) s - coeffV (F y) s =
      op D b k (r.high.freqAt s) (coeffV x s - coeffV y s)

variable {r : Rig D} {b : Sheet R} {k : BranchOp ι} {v : ι → R}
variable {F : (ι → Band R) → ι → Band R}

namespace Steps

variable (h : Steps r b k v F) (t : r.Stage W e d b)

/-- Read lower terms as a vector over the band. -/
private def below (s : Chord) (prev : ∀ u, u ⊂ s → ι → R) : ι → Band R :=
  fun i => ⟨fun u => (if hu : u ⊂ s then prev u hu else 0) i⟩

omit [Algebra ℚ R] in
private theorem coeff_below (prev : ∀ u, u ⊂ s → ι → R) (u) :
    coeffV (below s prev) u = if hu : u ⊂ s then prev u hu else 0 := rfl

include h

private theorem row (hx : coeffV x ∅ = v) (hs : Off s) :
    let y := below s (fun u _ => coeffV x u)
    coeffV y ∅ = v ∧ coeffV (F x) s - coeffV (F y) s =
      op D b k (r.high.freqAt s) (coeffV x s) := by
  dsimp only
  have eq u (hu : u ⊂ s) : coeffV x u = coeffV (below s (fun t _ => coeffV x t)) u := by
    rw [coeff_below, dite_eq_left hu]
  have hy := (eq _ (empty_ssubset.mpr hs.nonempty)).symm.trans hx
  refine ⟨hy, ?_⟩
  rw [h.diag hx hy s hs eq, coeff_below, dite_eq_right (lt_irrefl s), sub_zero]

include t

/-- Fill the off-resonant slots with prescribed RHS by recursion on subsets. -/
theorem extend [Finite ι] (c : W.Complete) (all : All W)
    (single : Slot → ι → R) (f : Chord → ι → R) :
    ∃ y, coeffV y ∅ = v ∧ (∀ j, coeffV y {j} = single j) ∧ coeffV y univ = 0 ∧
      ∀ s, Off s → coeffV (F y) s = f s := by
  classical
  have surj (s) (hs : Off s) : Function.Surjective (op D b k (r.high.freqAt s)) := by
    obtain ⟨_, _, l⟩ := t.off k s hs.card hs.proper
    exact l.solve c all
  choose jump spec using surj
  let next (s) prev :=
    if hs : Off s then jump s hs (f s - coeffV (F (below s prev)) s)
    else if s = ∅ then v
    else if s.card = 1 then ∑ j ∈ s, single j else 0
  have wf : WellFounded (fun s t : Chord => s ⊂ t) := wellFounded_lt
  let y : ι → Band R := fun i => ⟨fun s => wf.fix (C := fun _ => ι → R) next s i⟩
  have step (s) : coeffV y s = next s (fun u _ => coeffV y u) :=
    wf.fix_eq (C := fun _ => ι → R) next s
  have hy : coeffV y ∅ = v := by rw [step]; simp [next, off_empty]
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · intro j; rw [step]; simp [next, off_slot]
  · rw [step]; simp [next, off_univ, empty_ne_top.symm]
  intro s hs
  have eq := (h.row hy hs).2
  rw [step s] at eq
  dsimp only [next] at eq
  rw [dite_eq_left hs, spec] at eq
  exact sub_left_inj.mp eq

theorem unique (z : W.Separates) (hx : coeffV x ∅ = v)
    (px : ∀ s, Priced W (coeffV x s)) (py : ∀ s, Priced W (coeffV y s))
    (anchor : ∀ s, ¬ Off s → coeffV x s = coeffV y s)
    (match_f : ∀ s, Off s → coeffV (F x) s = coeffV (F y) s) :
    x = y := by
  have hy := (anchor _ off_empty).symm.trans hx
  suffices ∀ s, coeffV x s = coeffV y s from
    funext fun i => Nil.ext fun s => congrFun (this s) i
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : Off s
    · obtain ⟨g, _, l⟩ := t.off k s hs.card hs.proper
      apply sub_eq_zero.mp (l.inject z ((px s).sub (py s)) ?_)
      rw [← h.diag hx hy s hs ih, match_f s hs, sub_self]
    · exact anchor s hs

omit t in
/-- Bound one coefficient by testing on the lower truncation. -/
theorem entry (hx : coeffV x ∅ = v) (hs : Off s)
    (px : Priced W (coeffV x s)) {g a' : ℝ}
    (gain : Elliptic W g (op D b k (r.high.freqAt s)))
    (cost : ∀ y, coeffV y ∅ = v →
      (W.nil p).vec a y → (W.nil p).vec a' (F y))
    (low : ∀ u, u ⊂ s → W.vec (a+fare p u) (coeffV x u))
    (target : W.vec (a'+fare p s) (coeffV (F x) s)) :
    W.vec (a'+fare p s-g) (coeffV x s) := by
  obtain ⟨base, diag⟩ := h.row hx hs
  refine gain.bound px ?_
  rw [← diag]
  refine target.sub (pieces.mp (cost _ base (pieces.mpr ?_)) s)
  intro u
  rw [coeff_below]
  split
  · exact low u ‹_›
  · exact .zero

end Steps

/-! ### Linear operators -/

section

variable {δ : Diff (Fin 4) (Band R)} {B : Sheet (Band R)}

theorem face_wave (tri : δ.Tri D r.high.freqAt) (g : B.Good) (e : coeffV B ∅ = b)
    (k : BranchOp ι) (f : FaceV s x v) :
    FaceV s (wave δ B k x) (op D b k (r.high.freqAt s) v) := by
  cases k with
  | e => exact tri.linF g e f.wave
  | c => exact tri.cAux g e f
  | x => exact tri.xAux g e f

theorem steps_wave (tri : δ.Tri D r.high.freqAt) (g : B.Good) (e : coeffV B ∅ = b)
    (k : BranchOp ι) (v : ι → R) :
    Steps r b k v (wave δ B k) where
  diag _ _ _ _ h := by
    have t := (face_wave tri g e k (FaceV.agree h)).coeff
    rw [(wave_linear δ g k).sub] at t
    exact t

/-- Propagate low entry costs and off-resonant wave costs. -/
theorem covered_wave [Finite ι] (st : r.Stage W e d b)
    (k : BranchOp ι) (all : All W)
    (base : coeffV B ∅ = b) (g : B.Funded (W.nil p) (1-e))
    (x : ι → Band R)
    (empty : W.vec a (coeffV x ∅))
    (sing : ∀ j, W.vec (a+p j) (coeffV x {j}))
    (high : ∀ s, Off s →
      W.vec (a+fare p s) (coeffV (wave r.high.diff B k x) s)) :
    Covered W p (a+6) x := by
  intro s hs

  suffices h : W.vec (a+2*s.card+fare p s) (coeffV x s) by
    have n : s.card < 4 := card_slot_univ ▸ card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s, hs⟩)
    have : (s.card : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ n
    exact h.mono (by price)
  have step := steps_wave r.high.tri g.toGood base k (coeffV x ∅)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases small_cases hs with rfl | ⟨j, rfl⟩ | ho
    · simpa using empty
    · rw [card_singleton, fare_slot]
      exact (sing j).mono (by price)
    obtain ⟨γ, γ0, gain⟩ := st.off k s ho.card hs
    have n : (2:ℝ) ≤ s.card := by exact_mod_cast ho.card
    refine (step.entry (p := p) (a := a+2*s.card-2) (a' := a+2*s.card)
      rfl ho (all.vector (coeffV x s)) gain ?_ ?_
      ((high s ho).mono (by price))).mono (by price)
    · intro y _ hy
      exact (wave_cost _ (st.twist _) g k hy).mono (by price [st.lt, st.nonneg])
    intro u hu
    have : (u.card : ℝ) + 1 ≤ s.card := by
      exact_mod_cast (show u.card + 1 ≤ s.card from card_lt_card hu)
    exact (ih u hu (by rintro rfl; exact hu.2 (subset_univ _))).mono (by price)

end

/-! ### Nonlinear lineup residual -/

omit [Algebra ℚ R] in
/-- Allow a general metric but take all other fields purely in
zeroth degree. -/
def mix (b : Sheet R) (v : Ten (Band R)) : Sheet (Band R) :=
  Sheet.mk v (vecMap Nil.C b.a) (Nil.C b.lam) (vecMap Nil.C b.f)

omit [Algebra ℚ R] in
theorem mix_sub (b : Sheet R) (v w : Ten (Band R)) :
    mix b v - mix b w = Sheet.wave (v-w) := by
  funext i
  cases i
  · rfl
  all_goals exact sub_self _

variable {v w : Ten (Band R)}

omit [Algebra ℚ R] in
theorem mix_base (hv : coeffV v ∅ = b.g) : coeffV (mix b v) ∅ = b := by
  funext i
  match i with
  | .g i => exact congrFun hv i
  | .a i => exact base_C (ι := Slot) (b.a i)
  | .lam => exact base_C (ι := Slot) b.lam
  | .f i => exact base_C (ι := Slot) (b.f i)

theorem mix_good (g : b.Good) (hv : coeffV v ∅ = b.g) : (mix b v).Good := by
  rwa [Sheet.good_nil, mix_base hv]

theorem mix_funded (g : b.Funded W a) (hv : coeffV v ∅ = b.g)
    (cost : (W.nil p).vec 0 v) :
    (mix b v).Funded (W.nil p) a := by
  refine Sheet.funded_nil ⟨cost, ?_, ?_, ?_⟩ (by rwa [mix_base hv])
  · rw [zero_add]; exact fun i => (g.aux i).embed p
  · rw [zero_add]; exact g.lam.embed p
  · rw [zero_add]; exact fun i => (g.f i).embed p

omit [Algebra ℚ R] in
theorem coeffV_sub (x y : ι → Band R) (s) : coeffV x s - coeffV y s = coeffV (x-y) s := rfl

theorem steps_mix (g : b.Good) {δ : Diff (Fin 4) (Band R)}
    (tri : δ.Tri D r.high.freqAt) :
    Steps r b .e b.g (fun v => (mix b v).F δ) where
  diag hx hy _ hs h := by
    have v := tri.F hs.nonempty (mix_good g hx) (mix_good g hy)
      (mix_base hy) (by rw [mix_sub]; exact (FaceV.agree h).wave)
    rw [coeffV_sub]
    simp only [op]
    with_reducible_and_instances exact v.coeff

end Fab

namespace Lineup

open Fab

variable {x : Sheet (Band R)} {b : Sheet R}

omit [Algebra ℚ R] in
theorem mix_form (h : Lineup b x) : mix b x.g = x := by
  funext i
  match i with
  | .g _ => rfl
  | .a i => exact congrFun h.aux.symm i
  | .lam => exact h.lam.symm
  | .f i => exact congrFun h.f.symm i

omit [Algebra ℚ R] in
theorem anchor (h : Lineup b x) : coeffV x.g ∅ = b.g :=
  congrArg Sheet.g h.base

end Lineup

namespace Rig.Stage

open Fab

variable {e d : ℝ} {r : Rig D} {b : Sheet R} (t : r.Stage W e d b)
variable {x y : Sheet (Band R)}
include t

theorem extend_impl (c : W.Complete) (all : All W) (u : Slot → Ten R) :
    ∃ x, r.Higher b x ∧ ∀ j, coeffV x.g {j} = u j := by
  obtain ⟨v, hv, sv, tv, d⟩ :=
    (steps_mix t.funded.toGood r.high.tri).extend t c all u 0
  exact ⟨mix b v, ⟨⟨mix_base hv, rfl, rfl, rfl, tv⟩, fun s hn hp => d s ⟨hn, hp⟩⟩, sv⟩

theorem unique_impl (sep : W.Separates) (hx : r.Higher b x) (hy : r.Higher b y)
    (px : Reasonable W x) (py : Reasonable W y)
    (hxy : ∀ j, coeffV x.g {j} = coeffV y.g {j}) : x = y := by
  rw [← hx.mix_form, ← hy.mix_form]
  apply congrArg
  apply (steps_mix t.funded.toGood r.high.tri).unique t sep hx.anchor px py
  · intro s hs
    rcases eq_or_ne s univ with rfl|ne
    · rw [hx.top, hy.top]
    rcases small_cases ne with rfl|⟨j, rfl⟩|ho
    · rw [hx.anchor, hy.anchor]
    · exact hxy _
    · exact (hs ho).elim
  · intro s hs
    rw [hx.mix_form, hy.mix_form, hx.eq s hs.card hs.proper, hy.eq s hs.card hs.proper]

end Rig.Stage

namespace Fab

variable {e d : ℝ} {r : Rig D} {b : Sheet R}

/-- Inputs to rough ("dirty") price estimates at a given fare. -/
structure Dirty (r : Rig D) (W : Worth R) (e d : ℝ) (b : Sheet R)
    (x : Sheet (Band R)) (p : Slot → ℝ) : Prop
    extends r.Stage W e d b, Lineup b x where
  prices : Reasonable W x
  single (j) : W.vec (p j + (e-1)) (coeffV x.g {j})
  residual (s) : Off s →
    W.vec (fare p s) (coeffV (x.F r.high.diff) s)

namespace Dirty

variable {x : Sheet (Band R)} {p : Slot → ℝ} (h : Dirty r W e d b x p)
include h

private theorem tick (q : Slot → ℝ) {s : Chord} {γ : ℝ}
    (off : Off s)
    (gain : Elliptic W γ (op D b .e (r.high.freqAt s)))
    (low : ∀ u, u ⊂ s → W.vec (fare q u) (coeffV x.g u))
    (ok : fare p s ≤ 2*(1-e)+fare q s) :
    W.vec (2*(1-e)+fare q s-γ) (coeffV x.g s) := by
  apply (steps_mix h.funded.toGood r.high.tri).entry (a := 0)
    h.anchor off (h.prices s) gain
  · intro v hv c; reckon only [mix_funded h.funded_hi hv c, h.twist q]
  · intro u hu; rw [zero_add]; exact low u hu
  · rw [h.mix_form]
    exact (h.residual s off).mono ok

private theorem pair_pay {s : Chord} (c : s.card = 2) {γ : ℝ}
    (gain : Elliptic W γ (op D b .e (r.high.freqAt s))) :
    W.vec (fare p s-γ) (coeffV x.g s) := by
  let q j := p j + (e-1)
  have val : 2*(1-e)+fare q s = fare p s := by
    rw [fare, sum_add_distrib, fare, sum_const, c, nsmul_eq_mul]; push_cast; ring
  rw [← val]
  apply h.tick q (off_of c.ge (by omega)) gain _ val.ge
  intro u hu
  have n := card_lt_card hu
  rcases eq_or_ne u ∅ with rfl|ne
  · rw [fare_empty, h.anchor]; exact h.funded.metric
  rw [Ne, ← card_eq_zero] at ne
  obtain ⟨j, rfl⟩ := card_eq_one.mp (show u.card = 1 by omega)
  rw [fare_slot]; exact h.single j

theorem mixed_pay (i j : Bool) :
    W.vec (fare p (mixed i j)-2*(1-e)) (coeffV x.g (mixed i j)) :=
  h.pair_pay (card_mixed ..) (h.mixed_pair _ i j)

theorem both_pay (i : Bool) :
    W.vec (fare p (both i)) (coeffV x.g (both i)) := by
  simpa only [sub_zero] using h.pair_pay (card_both i) (h.pair _ i)

/-- In estimating a triple, we already know the mixed pairs are
cheap. Reduce just the isolated slot's fare when pricing the
lower-slot source. -/
theorem triple_pay (j : Slot) : W.vec (fare p (triple j)) (coeffV x.g (triple j)) := by
  let q i := p i + if i = j then e-1 else 0
  have val (s) : fare q s = fare p s + if j ∈ s then e-1 else 0 := by
    simp [q, fare, sum_add_distrib]

  have low (s) (hs : s ⊂ triple j) : W.vec (fare q s) (coeffV x.g s) := by
    have n := card_lt_card hs
    cases s using Chord.cases with
    | empty => rw [fare_empty, h.anchor]; exact h.funded.metric
    | single i =>
      rw [fare_slot]; apply (h.single i).mono
      unfold q; split <;> price [h.hi]
    | pair i =>
      have gone : ∀ (j : Slot) i, both i ⊂ triple j → j ∉ both i := by decide +kernel
      rw [val, ite_eq_right (gone j i hs), add_zero]
      exact h.both_pay i
    | pair' a b =>
      rw [val]
      apply (h.mixed_pay a b).mono
      split <;> price [h.hi]
    | last | full => simp at n
  have val' : fare q (triple j) = fare p (triple j) + (e-1) := by simp [val]
  refine (h.tick q (off_triple j) (h.triple_beat _ j) low ?_).mono ?_
  all_goals rw [val']; price [h.hi]

theorem paid : (W.nil p).vec 0 x.g := by
  apply pieces.mpr
  intro s; rw [zero_add]
  cases s using Chord.cases with
  | empty => rw [fare_empty, h.anchor]; exact h.funded.metric
  | single j => rw [fare_slot]; exact (h.single j).mono (by price [h.hi])
  | pair i => exact h.both_pay i
  | pair' a b => exact (h.mixed_pay a b).mono (by price [h.hi])
  | last j => exact h.triple_pay j
  | full => rw [h.top]; exact .zero

theorem funds : x.Funded (W.nil p) (d-e) :=
  h.toLineup.funded h.funded h.paid

theorem force : W.vec (2*(1-e)+fare p univ) (r.force x) := by
  have q : (W.nil p).vec (2*(1-e)) (x.F r.high.diff) := by
    reckon [h.funds, h.twist p, h.hi, h.lt]
  exact (pieces.mp q univ).neg

end Dirty
end Fab

namespace Rig.Stage

open Fab

variable {e d : ℝ} {r : Rig D} {b : Sheet R} {x : Sheet (Band R)}

theorem dirty (t : r.Stage W e d b)
    (hx : r.Higher b x) (bx : Reasonable W x) (p : Slot → ℝ)
    (single : ∀ j, W.vec (p j + (e-1)) (coeffV x.g {j})) :
    Dirty r W e d b x p :=
  ⟨t, hx.toLineup, bx, single, fun s hs => by rw [hx.eq s hs.card hs.proper]; exact .zero⟩

end Rig.Stage

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
