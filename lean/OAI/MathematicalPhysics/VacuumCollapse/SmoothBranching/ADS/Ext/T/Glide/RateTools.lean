module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Rate calculus

Rules for `Adapted`, `Rate`, `ShiftRate`.

The width `w` is a price exponent: higher is *narrower*. `Adapted w U f`
combines lifts on `U` with analyticity on the disc of width `w` about each
point of `U`. The disc needn't be inside `U`. `Rate` gives also price `-w`
on these discs; `ShiftRate` instead gives increments of high price (at 0).
The latter is useful for the coordinate changes where values needn't be
bounded, e.g., with unbounded time.

Widths typically nonnegative. In `.mul`, `.comp`, etc., we give simple
formulas rather than optimal; often follow with `.mono` (see `Regular`)
for the desired width. To control composition of a map of width `s` with a
coordinate change of width `r`, pay `r+s`. The coordinate change need only
take the specified domain of centers into the specified domain of centers:
the disc condition is automatic.

Schwarz estimates `.price_diff`, `.price_difZ`, etc., using `[ArcTheory]`.
Higher order Taylor estimates on discs can also be found in `Arc.More`.
For taking rates of derivatives we use also `[TransferTheory] [FilterTheory]`
to lift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Set
open scoped Matrix

variable [Zoom]
variable {A B C R S T : Type} {w r s p : ℝ}
variable [Reps A R] [Reps B S] [Reps C T] [Arcs A] [Arcs B] [Arcs C] [Prices A]
variable {U U' : Set A} {V : Set B} {f f' : A → B} {g : B → C} {x y : A}

/-! ## Domains and values -/

section
variable [Sub A]

theorem Adapted.restrict (h : Adapted w U f) (hU : U' ⊆ U) : Adapted w U' f :=
  ⟨h.lifts.mono hU, fun x hx => h.hol x (hU hx)⟩

theorem Rate.restrict [Prices B]
    (h : Rate w U f) (hU : U' ⊆ U) : Rate w U' f :=
  ⟨h.toAdapted.restrict hU, fun x hx => h.val x (hU hx)⟩

theorem ShiftRate.restrict [Prices B] [Sub B]
    (h : ShiftRate w U f) (hU : U' ⊆ U) : ShiftRate w U' f :=
  ⟨h.toAdapted.restrict hU, fun x hx => h.diff x (hU hx)⟩

theorem Adapted.atZ (h : Adapted w U f) (hx : x ∈ U) : HolAt f x :=
  ⟨_, h.hol _ hx⟩

end

section
variable [AddCommGroup A] [PriceGroup A]

theorem Adapted.congr (h : Adapted w U f) (e : ∀ x ∈ U, EqOn f f' (disc w x)) :
    Adapted w U f' :=
  ⟨h.lifts.congr (fun x hx => e x hx mem_disc_self),
   fun x hx => (h.hol x hx).congr (e x hx)⟩

variable [Prices B]

theorem Rate.price (h : Rate w U f) (hx : x ∈ U) : Price (-w) (f x) :=
  h.val _ hx x mem_disc_self

theorem Rate.congr (h : Rate w U f) (e : ∀ x ∈ U, EqOn f f' (disc w x)) :
    Rate w U f' :=
  ⟨h.toAdapted.congr e, fun x hx y hy => e x hx hy ▸ h.val x hx y hy⟩

theorem ShiftRate.congr [Sub B] (h : ShiftRate w U f)
    (e : ∀ x ∈ U, EqOn f f' (disc w x)) : ShiftRate w U f' := by
  refine ⟨h.toAdapted.congr e, fun x hx y hy => ?_⟩
  rw [← e x hx hy, ← e x hx mem_disc_self]
  exact h.diff x hx y hy

end

theorem ShiftRate.rate [Sub A] [Prices B] [AddCommGroup B] [PriceGroup B]
    (h : ShiftRate w U f) (hw : 0 ≤ w) (hp : ∀ x ∈ U, Price (-w) (f x)) : Rate w U f := by
  refine ⟨h.toAdapted, fun x hx y hy => ?_⟩
  have := ((h.diff x hx y hy).price.mono (neg_nonpos.mpr hw)).add (hp x hx)
  rwa [sub_add_cancel] at this

/-! ## Constants and identity -/

section
variable [Sub A]

theorem Adapted.const (c : B) : Adapted w U (fun _ => c) :=
  ⟨.const _, fun _ _ => .const _⟩

theorem Rate.const [Prices B] {c : B} (h : Price (-w) c) : Rate w U (fun _ => c) :=
  ⟨.const _, fun _ _ _ _ => h⟩

theorem ShiftRate.const [AddCommGroup B] [Prices B] [PriceGroup B] (c : B) :
    ShiftRate w U (fun _ => c) :=
  ⟨.const _, fun _ _ _ _ => by rw [sub_self]; exact .zero⟩

theorem Adapted.id : Adapted w U (fun x => x) := ⟨.id, fun _ _ => .id⟩

theorem ShiftRate.id (hw : 0 ≤ w) : ShiftRate w U (fun x => x) :=
  ⟨.id, fun _ _ _ hy => disc_anti hw hy⟩

end

theorem Rate.id [AddCommGroup A] [PriceGroup A]
    (hw : 0 ≤ w) (hp : ∀ x ∈ U, Price (-w) x) : Rate w U (fun x => x) :=
  (ShiftRate.id hw).rate hw hp

/-! ## Products and arrays -/

section
variable [Sub A] {F : A → B × C} {f₂ : A → C}

theorem Adapted.fst (h : Adapted w U F) : Adapted w U (fun x => (F x).1) :=
  ⟨h.lifts.fst, fun x hx => (h.hol x hx).fst⟩

theorem Adapted.snd (h : Adapted w U F) : Adapted w U (fun x => (F x).2) :=
  ⟨h.lifts.snd, fun x hx => (h.hol x hx).snd⟩

theorem Adapted.pair (h : Adapted w U f) (k : Adapted w U f₂) :
    Adapted w U (fun x => (f x, f₂ x)) :=
  ⟨h.lifts.pair k.lifts, fun x hx => (h.hol x hx).pair (k.hol x hx)⟩

variable [Prices B] [Prices C]

theorem Rate.fst (h : Rate w U F) : Rate w U (fun x => (F x).1) :=
  ⟨h.toAdapted.fst, fun x hx y hy => (h.val x hx y hy).fst⟩

theorem Rate.snd (h : Rate w U F) : Rate w U (fun x => (F x).2) :=
  ⟨h.toAdapted.snd, fun x hx y hy => (h.val x hx y hy).snd⟩

theorem Rate.pair (h : Rate w U f) (k : Rate w U f₂) :
    Rate w U (fun x => (f x, f₂ x)) :=
  ⟨h.toAdapted.pair k.toAdapted, fun x hx y hy => (h.val x hx y hy).pair (k.val x hx y hy)⟩

variable [Sub B] [Sub C]

theorem ShiftRate.fst (h : ShiftRate w U F) : ShiftRate w U (fun x => (F x).1) :=
  ⟨h.toAdapted.fst, fun x hx y hy => (h.diff x hx y hy).fst⟩

theorem ShiftRate.snd (h : ShiftRate w U F) : ShiftRate w U (fun x => (F x).2) :=
  ⟨h.toAdapted.snd, fun x hx y hy => (h.diff x hx y hy).snd⟩

theorem ShiftRate.pair (h : ShiftRate w U f) (k : ShiftRate w U f₂) :
    ShiftRate w U (fun x => (f x, f₂ x)) :=
  ⟨h.toAdapted.pair k.toAdapted, fun x hx y hy => (h.diff x hx y hy).pair (k.diff x hx y hy)⟩

end

section
variable [Sub A] {ι : Type} {D E : ι → Type} [∀ i, Arcs (D i)] [∀ i, Reps (D i) (E i)]
  {F : A → ∀ i, D i}

theorem Adapted.apply (h : Adapted w U F) (i : ι) : Adapted w U (fun x => F x i) :=
  ⟨h.lifts.apply i, fun x hx => (h.hol x hx).apply i⟩

theorem Adapted.pi (h : ∀ i, Adapted w U (fun x => F x i)) : Adapted w U F :=
  ⟨.pi (fun i => (h i).lifts), fun x hx => hol_pi_iff.mpr (fun i => (h i).hol x hx)⟩

variable [∀ i, Prices (D i)]

theorem Rate.apply (h : Rate w U F) (i : ι) : Rate w U (fun x => F x i) :=
  ⟨h.toAdapted.apply i, fun x hx y hy => (h.val x hx y hy).apply i⟩

theorem Rate.pi (h : ∀ i, Rate w U (fun x => F x i)) : Rate w U F :=
  ⟨.pi (fun i => (h i).toAdapted), fun x hx y hy i => (h i).val x hx y hy⟩

variable [∀ i, Sub (D i)]

theorem ShiftRate.apply (h : ShiftRate w U F) (i : ι) : ShiftRate w U (fun x => F x i) :=
  ⟨h.toAdapted.apply i, fun x hx y hy => (h.diff x hx y hy).apply i⟩

theorem ShiftRate.pi [Finite ι] (h : ∀ i, ShiftRate w U (fun x => F x i)) :
    ShiftRate w U F :=
  ⟨.pi (fun i => (h i).toAdapted), fun x hx y hy =>
    high_pi_iff.mpr (fun i => (h i).diff x hx y hy)⟩

end

section
variable [Sub A] {m n : Type} {F : A → Matrix m n B}

theorem Adapted.entry (h : Adapted w U F) (i : m) (j : n) :
    Adapted w U (fun x => F x i j) :=
  ((show Adapted w U (fun x i j => F x i j) from h).apply i).apply j

theorem Adapted.matrix (h : ∀ i j, Adapted w U (fun x => F x i j)) :
    Adapted w U F :=
  show Adapted w U (fun x i j => F x i j) from .pi fun i => .pi (h i)

theorem Adapted.transpose (h : Adapted w U F) : Adapted w U (fun x => (F x)ᵀ) :=
  .matrix fun i j => h.entry j i

variable [Prices B]

theorem Rate.entry (h : Rate w U F) (i : m) (j : n) :
    Rate w U (fun x => F x i j) :=
  ((show Rate w U (fun x i j => F x i j) from h).apply i).apply j

theorem Rate.matrix (h : ∀ i j, Rate w U (fun x => F x i j)) :
    Rate w U F :=
  show Rate w U (fun x i j => F x i j) from .pi fun i => .pi (h i)

theorem Rate.transpose (h : Rate w U F) : Rate w U (fun x => (F x)ᵀ) :=
  .matrix fun i j => h.entry j i

variable [Sub B]

theorem ShiftRate.entry (h : ShiftRate w U F) (i : m) (j : n) :
    ShiftRate w U (fun x => F x i j) :=
  ((show ShiftRate w U (fun x i j => F x i j) from h).apply i).apply j

variable [Finite m] [Finite n]

theorem ShiftRate.matrix (h : ∀ i j, ShiftRate w U (fun x => F x i j)) :
    ShiftRate w U F :=
  show ShiftRate w U (fun x i j => F x i j) from .pi fun i => .pi (h i)

theorem ShiftRate.transpose (h : ShiftRate w U F) :
    ShiftRate w U (fun x => (F x)ᵀ) :=
  .matrix fun i j => h.entry j i

end

/-! ## Algebra -/

section
variable [Sub A] [Prices B] [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup S] [RepsGroup B S]

theorem Adapted.add (h : Adapted w U f) (k : Adapted w U f') :
    Adapted w U (fun x => f x + f' x) :=
  ⟨h.lifts.add k.lifts, fun x hx => (h.hol x hx).add (k.hol x hx)⟩

theorem Rate.add (h : Rate w U f) (k : Rate w U f') :
    Rate w U (fun x => f x + f' x) :=
  ⟨h.toAdapted.add k.toAdapted, fun x hx y hy => (h.val x hx y hy).add (k.val x hx y hy)⟩

theorem ShiftRate.add (h : ShiftRate w U f) (k : ShiftRate w U f') :
    ShiftRate w U (fun x => f x + f' x) := by
  refine ⟨h.toAdapted.add k.toAdapted, fun x hx y hy => ?_⟩
  rw [add_sub_add_comm]
  exact (h.diff x hx y hy).add (k.diff x hx y hy)

theorem Adapted.sub (h : Adapted w U f) (k : Adapted w U f') :
    Adapted w U (fun x => f x - f' x) :=
  ⟨h.lifts.sub k.lifts, fun x hx => (h.hol x hx).sub (k.hol x hx)⟩

theorem Rate.sub (h : Rate w U f) (k : Rate w U f') :
    Rate w U (fun x => f x - f' x) :=
  ⟨h.toAdapted.sub k.toAdapted, fun x hx y hy => (h.val x hx y hy).sub (k.val x hx y hy)⟩

theorem ShiftRate.sub (h : ShiftRate w U f) (k : ShiftRate w U f') :
    ShiftRate w U (fun x => f x - f' x) := by
  refine ⟨h.toAdapted.sub k.toAdapted, fun x hx y hy => ?_⟩
  rw [sub_sub_sub_comm]
  exact (h.diff x hx y hy).sub (k.diff x hx y hy)

theorem Adapted.neg (h : Adapted w U f) : Adapted w U (fun x => -f x) :=
  ⟨h.lifts.neg, fun x hx => (h.hol x hx).neg⟩

theorem Rate.neg (h : Rate w U f) : Rate w U (fun x => -f x) :=
  ⟨h.toAdapted.neg, fun x hx y hy => (h.val x hx y hy).neg⟩

theorem ShiftRate.neg (h : ShiftRate w U f) : ShiftRate w U (fun x => -f x) := by
  refine ⟨h.toAdapted.neg, fun x hx y hy => ?_⟩
  rw [neg_sub_neg]
  exact (h.diff x hx y hy).sub_symm

variable {ι : Type*} {t : Finset ι} {F : A → ι → B}

theorem Adapted.sum (h : ∀ i ∈ t, Adapted w U (fun x => F x i)) :
    Adapted w U (fun x => ∑ i ∈ t, F x i) :=
  ⟨LiftsOn.sum (fun i hi => (h i hi).lifts), fun x hx =>
    .sum (fun i hi => (h i hi).hol x hx)⟩

theorem Rate.sum (h : ∀ i ∈ t, Rate w U (fun x => F x i)) :
    Rate w U (fun x => ∑ i ∈ t, F x i) :=
  ⟨.sum (fun i hi => (h i hi).toAdapted), fun x hx y hy =>
    .sum (fun i hi => (h i hi).val x hx y hy)⟩

theorem ShiftRate.sum (h : ∀ i ∈ t, ShiftRate w U (fun x => F x i)) :
    ShiftRate w U (fun x => ∑ i ∈ t, F x i) := by
  refine ⟨.sum (fun i hi => (h i hi).toAdapted), fun x hx y hy => ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact .sum (fun i hi => (h i hi).diff x hx y hy)

end

section
variable [Sub A] [Prices B] [AddCommGroup B] [Module K B] [Cart B]
  [SMul ℝ S] [RepsSMul K ℝ B S]
  {a : A → K}

theorem Adapted.smul (h : Adapted w U a) (k : Adapted w U f) :
    Adapted w U (fun x => a x • f x) :=
  ⟨h.lifts.smul k.lifts, fun x hx => (h.hol x hx).smul (k.hol x hx)⟩

theorem Rate.smul (h : Rate r U a) (k : Rate s U f) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (r+s) U (fun x => a x • f x) := by
  have hr' : r ≤ r+s := le_add_of_nonneg_right hs
  have hs' : s ≤ r+s := le_add_of_nonneg_left hr
  refine ⟨(h.toAdapted.mono hr').smul (k.toAdapted.mono hs'), fun x hx y hy => ?_⟩
  rw [neg_add]
  exact (h.val x hx y (disc_anti hr' hy)).smul (k.val x hx y (disc_anti hs' hy))

end

section
variable [Sub A] [Prices B] [Ring B] [Module K B] [Cart B]
  [IsScalarTower K B B] [SMulCommClass K B B]
  [Mul S] [RepsMul B S]

theorem Adapted.mul (h : Adapted w U f) (k : Adapted w U f') :
    Adapted w U (fun x => f x * f' x) :=
  ⟨h.lifts.mul k.lifts, fun x hx => (h.hol x hx).mul (k.hol x hx)⟩

variable [PriceMul B]

theorem Rate.mul (h : Rate r U f) (k : Rate s U f') (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (r+s) U (fun x => f x * f' x) := by
  have hr' : r ≤ r+s := le_add_of_nonneg_right hs
  have hs' : s ≤ r+s := le_add_of_nonneg_left hr
  refine ⟨(h.toAdapted.mono hr').mul (k.toAdapted.mono hs'), fun x hx y hy => ?_⟩
  rw [neg_add]
  exact (h.val x hx y (disc_anti hr' hy)).mul (k.val x hx y (disc_anti hs' hy))

theorem Rate.pow [PriceOne B] (h : Rate r U f) (n : ℕ) (hr : 0 ≤ r) :
    Rate (n*r) U (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact .const (by rw [neg_zero]; exact .one)
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h (mul_nonneg n.cast_nonneg hr) hr

end

section
variable [Sub A] {m n ι : Type}

theorem Rate.dotProduct [Fintype n] {v v' : A → n → K}
    (h : Rate r U v) (k : Rate s U v') (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (r+s) U (fun x => v x ⬝ᵥ v' x) :=
  .sum fun i _ => (h.apply i).mul (k.apply i) hr hs

theorem Rate.matMul [Fintype n] {M : A → Matrix m n K} {N : A → Matrix n ι K}
    (h : Rate r U M) (k : Rate s U N) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (r+s) U (fun x => M x * N x) :=
  .matrix fun i j => .sum fun l _ => (h.entry i l).mul (k.entry l j) hr hs

theorem Rate.mulVec [Fintype n] {M : A → Matrix m n K} {v : A → n → K}
    (h : Rate r U M) (k : Rate s U v) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (r+s) U (fun x => M x *ᵥ v x) :=
  .pi fun i => .sum fun j _ => (h.entry i j).mul (k.apply j) hr hs

theorem Rate.prod {t : Finset ι} {a : A → ι → K}
    (h : ∀ i ∈ t, Rate w U (fun x => a x i)) (hw : 0 ≤ w) :
    Rate (t.card * w) U (fun x => ∏ i ∈ t, a x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.prod_empty]
    exact .const (by rw [neg_zero]; exact .one)
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    rw [add_comm]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
      hw (mul_nonneg t.card.cast_nonneg hw)

variable [Fintype n] [DecidableEq n] {M : A → Matrix n n K}

theorem Rate.det (h : Rate w U M) (hw : 0 ≤ w) :
    Rate (Fintype.card n * w) U (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  refine .sum fun σ _ => ?_
  rw [← zero_add ((Fintype.card n : ℝ) * w)]
  exact Rate.mul (.const (by rw [neg_zero]; exact .intCast _))
    (Rate.prod (fun i _ => h.entry (σ i) i) hw) le_rfl
    (mul_nonneg (Fintype.card n).cast_nonneg hw)

theorem Rate.adjugate (h : Rate w U M) (hw : 0 ≤ w) :
    Rate (Fintype.card n * w) U (fun x => (M x).adjugate) := by
  refine .matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine Rate.det (.matrix fun k l => ?_) hw
  simp only [Matrix.updateRow_apply]
  by_cases e : k = j
  · simp only [ite_eq_left e]
    refine .const (Price.mono ?_ (neg_nonpos.mpr hw))
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  simp only [ite_eq_right e]
  exact h.entry k l

end

/-! ## Price estimates

The effective price cost on increments or derivatives is

* `2*w` for `Rate w` (size and width),
* `w` for `ShiftRate w` (size cost zero after subtracting a constant).
-/

section
variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable [ArcTheory]
variable {z v : A}

theorem Rate.price_diff_disc (h : Rate w U f) (hx : x ∈ U)
    (hy : y ∈ disc w x) (hz : z ∈ disc w x) (hd : Price p (y - z)) :
    Price (p-2*w) (f y - f z) := by
  rw [show p-2*w = -w+p-w by ring]
  exact (h.hol x hx).price_sub_disc (h.val x hx) hy hz hd

theorem Rate.price_difZ_disc (h : Rate w U f) (hx : x ∈ U)
    (hy : y ∈ disc w x) (hv : Price p v) :
    Price (p-2*w) (difZ f y v) := by
  rw [show p-2*w = -w+p-w by ring]
  exact (h.hol x hx).price_difZ_disc (h.val x hx) hy hv

theorem ShiftRate.price_diff_disc (h : ShiftRate w U f) (hx : x ∈ U)
    (hy : y ∈ disc w x) (hz : z ∈ disc w x) (hd : Price p (y - z)) :
    Price (p-w) (f y - f z) := by
  have := ((h.hol x hx).sub (.const (f x))).price_sub_disc
    (fun u hu => (h.diff x hx u hu).price) hy hz hd
  rwa [zero_add, sub_sub_sub_cancel_right] at this

theorem ShiftRate.price_difZ_disc (h : ShiftRate w U f) (hx : x ∈ U)
    (hy : y ∈ disc w x) (hv : Price p v) :
    Price (p-w) (difZ f y v) := by
  have := ((h.hol x hx).sub (.const (f x))).price_difZ_disc
    (fun u hu => (h.diff x hx u hu).price) hy hv
  rwa [zero_add, ((h.hol x hx).at_disc hy).difZ_sub (.const _), difZ_const, sub_zero] at this

theorem Rate.price_diff (h : Rate w U f) (hx : x ∈ U) (hd : Price p (y - x)) (hp : w < p) :
    Price (p-2*w) (f y - f x) :=
  h.price_diff_disc hx (hd.high hp) mem_disc_self hd

theorem Rate.high_diff (h : Rate w U f) (hx : x ∈ U) (hd : High p (y - x)) (hp : w ≤ p) :
    High (p-2*w) (f y - f x) :=
  let ⟨_,he,hq⟩ := hd
  (h.price_diff hx hq (hp.trans_lt he)).high (by gcongr)

theorem Rate.price_difZ (h : Rate w U f) (hx : x ∈ U) (hv : Price p v) :
    Price (p-2*w) (difZ f x v) :=
  h.price_difZ_disc hx mem_disc_self hv

theorem ShiftRate.price_diff (h : ShiftRate w U f) (hx : x ∈ U)
    (hd : Price p (y - x)) (hp : w < p) :
    Price (p-w) (f y - f x) :=
  h.price_diff_disc hx (hd.high hp) mem_disc_self hd

theorem ShiftRate.high_diff (h : ShiftRate w U f) (hx : x ∈ U)
    (hd : High p (y - x)) (hp : w ≤ p) :
    High (p-w) (f y - f x) :=
  let ⟨_,he,hq⟩ := hd
  (h.price_diff hx hq (hp.trans_lt he)).high (by gcongr)

theorem ShiftRate.price_difZ (h : ShiftRate w U f) (hx : x ∈ U) (hv : Price p v) :
    Price (p-w) (difZ f x v) :=
  h.price_difZ_disc hx mem_disc_self hv

theorem Rate.shift (h : Rate w U f) (hw : 0 ≤ w) : ShiftRate (2*w) U f := by
  have hw' : w ≤ 2*w := by rw [two_mul]; exact le_add_of_nonneg_right hw
  exact ⟨h.toAdapted.mono hw', fun _ hx _ hy =>
    (h.high_diff hx hy hw').mono (sub_nonneg.mpr le_rfl)⟩

theorem ShiftRate.mapsTo_disc (h : ShiftRate r U f) (hx : x ∈ U) (hs : 0 ≤ s) :
    MapsTo f (disc (r+s) x) (disc s (f x)) := by
  intro y hy
  have := h.high_diff hx (mem_disc.mp hy) (le_add_of_nonneg_right hs)
  rwa [add_sub_cancel_left] at this

end

/-! ## Composition -/

section
variable [Sub A] [Prices B] [Sub B]

theorem Adapted.comp_of_disc (h : Adapted s V g) (k : Adapted w U f)
    (hm : MapsTo f U V)
    (hd : ∀ x ∈ U, MapsTo f (disc w x) (disc s (f x))) :
    Adapted w U (fun x => g (f x)) :=
  ⟨h.lifts.comp k.lifts hm, fun x hx => (h.hol _ (hm hx)).comp (k.hol x hx) (hd x hx)⟩

variable [Prices C]

theorem Rate.comp_of_disc (h : Rate s V g) (k : Adapted w U f)
    (hm : MapsTo f U V)
    (hd : ∀ x ∈ U, MapsTo f (disc w x) (disc s (f x))) (hs : s ≤ w) :
    Rate w U (fun x => g (f x)) :=
  ⟨h.toAdapted.comp_of_disc k hm hd, fun x hx _ hy =>
    (h.val _ (hm hx) _ (hd x hx hy)).mono (neg_le_neg hs)⟩

theorem ShiftRate.comp_of_disc [Sub C] (h : ShiftRate s V g) (k : Adapted w U f)
    (hm : MapsTo f U V)
    (hd : ∀ x ∈ U, MapsTo f (disc w x) (disc s (f x))) :
    ShiftRate w U (fun x => g (f x)) :=
  ⟨h.toAdapted.comp_of_disc k hm hd, fun x hx _ hy =>
    h.diff _ (hm hx) _ (hd x hx hy)⟩

end

section
variable [ArcTheory]
variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup B] [Module K B] [Prices B] [Cart B]

theorem Adapted.comp_shift (h : Adapted s V g) (k : ShiftRate r U f)
    (hm : MapsTo f U V) (hs : 0 ≤ s) :
    Adapted (r+s) U (fun x => g (f x)) :=
  h.comp_of_disc (k.toAdapted.mono (le_add_of_nonneg_right hs)) hm
    (fun _ hx => k.mapsTo_disc hx hs)

variable [Prices C]

theorem ShiftRate.comp [Sub C] (h : ShiftRate s V g) (k : ShiftRate r U f)
    (hm : MapsTo f U V) (hs : 0 ≤ s) :
    ShiftRate (r+s) U (fun x => g (f x)) :=
  h.comp_of_disc (k.toAdapted.mono (le_add_of_nonneg_right hs)) hm
    (fun _ hx => k.mapsTo_disc hx hs)

theorem Rate.comp_shift (h : Rate s V g) (k : ShiftRate r U f)
    (hm : MapsTo f U V) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (r+s) U (fun x => g (f x)) :=
  h.comp_of_disc (k.toAdapted.mono (le_add_of_nonneg_right hs)) hm
    (fun _ hx => k.mapsTo_disc hx hs) (le_add_of_nonneg_left hr)

theorem Rate.comp (h : Rate s V g) (k : Rate r U f)
    (hm : MapsTo f U V) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (2*r+s) U (fun x => g (f x)) :=
  h.comp_shift (k.shift hr) hm (by positivity) hs

end

section
variable [Sub A] [AddCommGroup B] [Prices B] [PriceGroup B] [Prices C]
variable {W : Set (B × A)} {F : B × A → C}

theorem Rate.slice (h : Rate w W F) (b : B) (hm : ∀ x ∈ U, (b, x) ∈ W) :
    Rate w U (fun x => F (b, x)) := by
  refine h.comp_of_disc ((Adapted.const b).pair .id) hm (fun x _ => ?_) le_rfl
  rw [disc_prod]
  exact fun _ hy => ⟨mem_disc_self, hy⟩

theorem ShiftRate.slice [Sub C] (h : ShiftRate w W F) (b : B) (hm : ∀ x ∈ U, (b, x) ∈ W) :
    ShiftRate w U (fun x => F (b, x)) := by
  refine h.comp_of_disc ((Adapted.const b).pair .id) hm (fun x _ => ?_)
  rw [disc_prod]
  exact fun _ hy => ⟨mem_disc_self, hy⟩

end

/-! ## Affine operations -/

section
variable [ArcTheory]
variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable [SMul ℝ S] [RepsSMul K ℝ B S]

theorem ShiftRate.const_smul (h : ShiftRate r U f) {c : K} (hc : Price (-s) c)
    (hs : 0 ≤ s) :
    ShiftRate (r+s) U (fun x => c • f x) := by
  refine ⟨(Adapted.const _).smul (h.toAdapted.mono (le_add_of_nonneg_right hs)),
    fun x hx y hy => ?_⟩
  rw [← smul_sub]
  exact (hc.smul_high (mem_disc.mp (h.mapsTo_disc hx hs hy))).mono (neg_add_cancel s).ge

theorem ShiftRate.smul_const {a : A → K}
    (h : ShiftRate r U a) {b : B} (hb : Price (-s) b) (hs : 0 ≤ s) :
    ShiftRate (r+s) U (fun x => a x • b) := by
  refine ⟨(h.toAdapted.mono (le_add_of_nonneg_right hs)).smul (.const _), fun x hx y hy => ?_⟩
  rw [← sub_smul]
  exact ((mem_disc.mp (h.mapsTo_disc hx hs hy)).smul_price hb).mono (add_neg_cancel s).ge

theorem ShiftRate.const_mulVec {m n : Type} [Finite m] [Fintype n] {v : A → n → K}
    (h : ShiftRate r U v) {M : Matrix m n K} (hM : Price (-s) M) (hs : 0 ≤ s) :
    ShiftRate (r+s) U (fun x => M *ᵥ v x) :=
  .pi fun i => .sum fun j _ => (h.apply j).const_smul (hM i j) hs

end

/-! ## Reciprocals -/

section
variable [ArcTheory] [AddCommGroup A] [Module K A] [Cart A]

section
variable [Field B] [Module K B] [Prices B] [Cart B]
  [IsScalarTower K B B] [SMulCommClass K B B]
  [PriceOne B] [PriceMul B] [PriceInv B] [Inv S] [RepsInv B S]

theorem ShiftRate.inv (h : ShiftRate r U f)
    (lo : ∀ x ∈ U, Low s (f x)) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (r+s) U (fun x => (f x)⁻¹) := by
  refine ⟨⟨h.lifts.inv (fun x hx => (lo x hx).ne_zero), fun x hx => ?_⟩, fun x hx y hy => ?_⟩
  · obtain ⟨p, hp⟩ := exists_exact (lo x hx).ne_zero
    have hps : p ≤ s := hp.low_iff.mp (lo x hx)
    refine ((h.mono (le_add_of_nonneg_right hs)).hol x hx).inv (p := p) (fun y hy => ?_)
    rw [← add_sub_cancel (f x) (f y)]
    exact hp.add ((mem_disc.mp (h.mapsTo_disc hx hs hy)).mono hps)
  · refine Low.inv (Low.mono ?_ (le_add_of_nonneg_left hr))
    rw [← add_sub_cancel (f x) (f y)]
    exact (lo x hx).add (mem_disc.mp (h.mapsTo_disc hx hs hy))

theorem Rate.inv (h : Rate r U f)
    (lo : ∀ x ∈ U, Low s (f x)) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (2*r+s) U (fun x => (f x)⁻¹) :=
  (h.shift hr).inv lo (by positivity) hs

end

theorem Rate.matrix_inv {n : Type} [Fintype n] [DecidableEq n] {M : A → Matrix n n K}
    (h : Rate r U M) (lo : ∀ x ∈ U, Low s (M x).det) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (3 * (Fintype.card n * r) + s) U (fun x => (M x)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  have hp : 0 ≤ Fintype.card n * r := by positivity
  exact (((h.det hr).inv lo hp hs).smul (h.adjugate hr) (by positivity) hp).mono
    (le_of_eq (by ring))

end

/-! ## Differentiation

For lifting derivatives we use a wide domain, though the lifts needn't extend
to the whole discs where we have analyticity. (Without room to move, lifts
on the domain needn't constrain the derivatives.) If necessary restrict
to a wide subset first.
-/

section
variable [ArcTheory] [TransferTheory] [FilterTheory]
variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {v : A → A}

theorem Adapted.difZ_joint (h : Adapted w U f) (wide : WideZ U) :
    Adapted w (U ×ˢ univ) (fun z => difZ f z.1 z.2) where
  lifts := by
    obtain ⟨p, hp⟩ := wide
    exact h.lifts.difZ_local (r := max p w) fun x hx =>
      ⟨(disc_anti (le_max_left ..)).trans (hp x hx), (h.mono (le_max_right ..)).hol x hx⟩
  hol z hz := by
    rw [disc_prod]
    exact ((h.hol _ hz.1).hol_difZ (.disc ..)).mono fun _ hy => ⟨hy.1, trivial⟩

theorem Adapted.difZ_along (h : Adapted w U f) (hv : Adapted w U v) (wide : WideZ U) :
    Adapted w U (fun x => difZ f x (v x)) where
  lifts := (h.difZ_joint wide).lifts.comp (f := fun x => (x, v x))
    (.pair .id hv.lifts) fun _ hx => ⟨hx, trivial⟩
  hol x hx := ((h.hol x hx).hol_difZ (.disc ..)).comp (f := fun y => (y, v y))
    (.pair .id (hv.hol _ hx)) fun _ hy => ⟨hy, trivial⟩

theorem ShiftRate.difZ_along (h : ShiftRate r U f) (hv : Rate s U v)
    (wide : WideZ U) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (r+s) U (fun x => difZ f x (v x)) := by
  have rr : r ≤ r+s := le_add_of_nonneg_right hs
  have ss : s ≤ r+s := le_add_of_nonneg_left hr
  refine ⟨(h.toAdapted.mono rr).difZ_along (hv.toAdapted.mono ss) wide, fun x hx y hy => ?_⟩
  rw [neg_add_rev, ← sub_eq_add_neg]
  exact h.price_difZ_disc hx (disc_anti rr hy) (hv.val x hx y (disc_anti ss hy))

theorem Rate.difZ_along (h : Rate r U f) (hv : Rate s U v)
    (wide : WideZ U) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (2*r+s) U (fun x => difZ f x (v x)) :=
  (h.shift hr).difZ_along hv wide (by positivity) hs

theorem ShiftRate.difZ_const (h : ShiftRate w U f) {a : A}
    (ha : Price 0 a) (wide : WideZ U) :
    Rate w U (fun x => difZ f x a) :=
  ⟨h.toAdapted.difZ_along (.const _) wide, fun _ hx _ hy => by
    rw [← zero_sub]
    exact h.price_difZ_disc hx hy ha⟩

theorem Rate.difZ_const (h : Rate w U f) {a : A}
    (ha : Price 0 a) (wide : WideZ U) (hw : 0 ≤ w) :
    Rate (2*w) U (fun x => difZ f x a) :=
  (h.shift hw).difZ_const ha wide

end

/-! ## Jacobians and pullbacks -/

section
variable {X Y : Set (KV 4)} {φ : KV 4 → KV 4} {g : KV 4 → KMat 4 4} {q : KV 4}

private theorem price_unit (j : Fin 4) : Price 0 (Pi.single j 1 : KV 4) := by
  intro i
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

variable [ArcTheory]

theorem ShiftRate.price_jac (h : ShiftRate w X φ) (hq : q ∈ X) : Price (-w) (jac φ q) := by
  rw [← zero_sub]
  exact fun i j => (h.apply i).price_difZ hq (price_unit j)

theorem Rate.price_jac (h : Rate w X φ) (hq : q ∈ X) : Price (-(2*w)) (jac φ q) := by
  rw [← zero_sub]
  exact fun i j => (h.apply i).price_difZ hq (price_unit j)

variable [TransferTheory] [FilterTheory]

theorem Adapted.jac (h : Adapted w X φ) (wide : WideZ X) : Adapted w X (jac φ) :=
  .matrix fun i _ => (h.apply i).difZ_along (.const _) wide

theorem ShiftRate.jac (h : ShiftRate w X φ) (wide : WideZ X) : Rate w X (jac φ) :=
  .matrix fun i j => (h.apply i).difZ_const (price_unit j) wide

theorem Rate.jac (h : Rate w X φ) (wide : WideZ X) (hw : 0 ≤ w) : Rate (2*w) X (jac φ) :=
  (h.shift hw).jac wide

theorem Rate.pull (h : Rate s Y g) (k : ShiftRate r X φ)
    (hm : MapsTo φ X Y) (wide : WideZ X) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (3*r+s) X (pull g φ) := by
  have J := k.jac wide
  have B := J.transpose.matMul (h.comp_shift k hm hr hs) hr (add_nonneg hr hs)
  rw [show 3*r+s = (r+(r+s))+r by ring]
  exact B.matMul J (by positivity) hr

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
