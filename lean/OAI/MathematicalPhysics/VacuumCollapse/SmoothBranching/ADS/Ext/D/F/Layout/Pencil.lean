module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTaylor

/-!
# Bivariate phase interpolation

An interpolation calculation used for building transactions of D
rays with prescribed phase-sum at their meeting.

Given a pencil of n distinct projections (x,y) ↦ x + uᵢ y with
slopes separated even to leading order, we can fit an analytic
function through degree n−1 by one univariate polynomial in each
projection (Vandermonde interpolation). We need good control of
costs and liftability. We give an elementary recursive algorithm:
to drop one projection, take the derivative killing that projection,
recursively solve, and take primitives. This also gives an estimate
for the error on small discs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Pencil

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set

variable [Zoom] {n : ℕ}

abbrev Poly (n : ℕ) := Fin n → K
abbrev Batch (n : ℕ) := Fin n → Poly n

def val (c : Poly n) (x : K) : K := ∑ i, c i * x ^ i.val

/-- Gauss price at width r. -/
def Fee (r p : ℝ) (c : Poly n) : Prop := ∀ i, Price (p - ↑i.val * r) (c i)

section
variable {r p q : ℝ} {c : Poly n}

theorem Fee.zero_iff : Fee 0 p c ↔ Price p c := by simp only [Fee, mul_zero, sub_zero]; rfl

theorem Fee.smul {s : K} (h : Fee r p c) (hs : Price 0 s) : Fee r p (s • c) :=
  fun i => by simpa only [zero_add, Pi.smul_apply, smul_eq_mul] using hs.mul (h i)

theorem Fee.value (h : Fee r p c) {x} (hx : Price r x) : Price p (val c x) := by
  apply Price.sum
  intro i _
  simpa only [sub_add_cancel] using (h i).mul (hx.pow i.val)

theorem val_zero (x : K) : val (0 : Poly n) x = 0 := by simp [val]
theorem val_add (c d : Poly n) (x) : val (c+d) x = val c x + val d x := by
  simp [val, add_mul, Finset.sum_add_distrib]
theorem val_smul (s : K) (c : Poly n) (x) : val (s • c) x = s * val c x := by
  simp [val, mul_assoc, Finset.mul_sum]

theorem hol_val {A : Type} [Arcs A] {C : A → Poly n} {x} {S}
    (hc : Hol C S) (hx : Hol x S) : Hol (fun a => val (C a) (x a)) S :=
  Hol.sum (fun i _ => (hc.apply i).mul (hx.pow _))

theorem val_hol (c : Poly n) {S} : Hol (val c) S := hol_val (.const _) .id

theorem lift_val {A R : Type} [Reps A R] {C : A → Poly n} {x} {S}
    (hc : LiftsOn C S) (hx : LiftsOn x S) : LiftsOn (fun a => val (C a) (x a)) S :=
  LiftsOn.sum (fun i _ => (hc.apply i).mul (hx.pow _))

/-- One directional primitive: the direction changes the argument by `s`. -/
def prim (c : Poly n) (s : K) : Poly (n+1) :=
  Fin.cons 0 fun i => c i / ((i.val + 1) * s)

theorem Fee.primitive (h : Fee r (p-r) c) {s : K} (hs : Low 0 s) :
    Fee r p (prim c s) := by
  intro i
  cases i using Fin.cases with
  | zero => exact .zero
  | succ i =>
    have low : Low 0 ((i.val:K)+1) := by
      apply Low.of_abs_le ExactPrice.one.low
      rw [abs_one]
      exact le_trans (le_add_of_nonneg_left (by positivity)) (le_abs_self _)
    rw [prim, Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      show p - ((i.val:ℝ)+1)*r = p-r - i.val*r - (0+0) by ring]
    exact (h i).div (low.mul hs)

theorem prim_dif {A : Type} [Add A] [SMul K A] {x : A → K} {a v} {s : K}
    (hs : s ≠ 0) (hx : HasDifZ x a v s) (c : Poly n) :
    HasDifZ (fun b => val (prim c s) (x b)) a v (val c (x a)) := by
  simp only [val, Fin.sum_univ_succ, prim, Fin.cons_zero, zero_mul, zero_add,
    Fin.cons_succ, Fin.val_succ]
  refine HasDifZ.sum fun i _ => ((hx.pow _).const_smul _).congr_value ?_
  rw [smul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  have h : (i.val:K) + 1 ≠ 0 := by positivity
  field_simp

theorem lift_prim {A R : Type} [Reps A R] {C : A → Poly n} {s} {S}
    (hc : LiftsOn C S) (hs : LiftsOn s S) (ne : ∀ a ∈ S, s a ≠ 0) :
    LiftsOn (fun a => prim (C a) (s a)) S := by
  refine .pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact .const 0
  | succ i =>
    simp only [prim, Fin.cons_succ]
    exact (hc.apply i).div (.mul (.const _) hs)
      (fun a ha => mul_ne_zero (by positivity) (ne a ha))

/-! ## Recursive interpolation -/

abbrev Plane := K × K

def proj (u : K) (z : Plane) : K := z.1 + u * z.2
def dir (u : K) : Plane := (-u, 1)

def fit {m} (u : Fin m → K) (c : Fin m → Poly n) (z : Plane) : K :=
  ∑ i, val (c i) (proj (u i) z)

def slope (u : K) (f : Plane → K) (z : Plane) : K :=
  difZ f z (dir u)

structure Good (u : Fin n → K) : Prop where
  price : Price 0 u
  sep {i j} : i ≠ j → Low 0 (u i - u j)

/-- Trace Taylor polynomial. -/
def trace (n) (f : Plane → K) : Poly n :=
  fun i => coeffZ (fun t => f (t, 0)) i.val

def tail (u : Fin (n+1) → K) (c : Batch n) : Fin n → Poly (n+1) :=
  fun i => prim (c i) (u i.succ - u 0)

def residual (u : Fin (n+1) → K) (f : Plane → K) (c : Batch n) (z : Plane) : K :=
  f z - fit (u ∘ Fin.succ) (tail u c) z

def next (u : Fin (n+1) → K) (f : Plane → K) (c : Batch n) : Batch (n+1) :=
  Fin.cons (trace (n+1) (residual u f c)) (tail u c)

def solve : ∀ {n}, (Fin n → K) → (Plane → K) → Batch n
  | 0, _, _ => 0
  | _+1, u, f => next u f (solve (u ∘ Fin.succ) (slope (u 0) f))

theorem proj_price {u : K} (hu : Price 0 u) {z} (hz : Price r z) :
    Price r (proj u z) := by
  refine hz.1.add ?_
  simpa only [zero_add] using hu.mul hz.2

omit [Zoom] in
theorem disc0 {A : Type} [AddCommGroup A] [Prices A] {z : A} :
    z ∈ disc r 0 ↔ High r z := by rw [mem_disc, sub_zero]

theorem proj_disc {u : K} (hu : Price 0 u) {z} (hz : z ∈ disc r 0) :
    proj u z ∈ disc r 0 :=
  let ⟨_, hq, h⟩ := disc0.mp hz
  disc0.mpr ⟨_, hq, proj_price hu h⟩

theorem cut_disc {x : K} (hx : x ∈ disc r 0) : (x, (0:K)) ∈ disc r 0 :=
  disc0.mpr (high_prod_iff.mpr ⟨disc0.mp hx, .zero⟩)

theorem proj_hol (u : K) {S} : Hol (proj u) S :=
  .add Hol.id.fst (.mul (.const _) Hol.id.snd)

theorem fit_hol {m} (u : Fin m → K) (c : Fin m → Poly n) {S} :
    Hol (fit u c) S :=
  Hol.sum fun _ _ => hol_val (.const _) (proj_hol _)

variable {u : Fin (n+1) → K} {f : Plane → K}

theorem residual_hol {S} (hf : Hol f S) (c : Batch n) :
    Hol (residual u f c) S := hf.sub (fit_hol ..)

theorem Good.shift (g : Good u) : Good (u ∘ Fin.succ) :=
  ⟨fun _ => g.price _, fun h => g.sep (Fin.succ_injective _ |>.ne h)⟩

variable [ArcTheory]

theorem residual_slope (g : Good u) {z} (hf : HolAt f z) (c : Batch n) :
    slope (u 0) (residual u f c) z = slope (u 0) f z - fit (u ∘ Fin.succ) c z := by
  refine HasDifZ.difZ ((hf.hasDifZ _).sub ?_)
  refine HasDifZ.sum fun i _ => ?_
  refine prim_dif (g.sep i.succ_ne_zero).ne_zero ?_ _
  have d := (HasDifZ.id (x := z) (v := dir (u 0)))
  refine (d.fst.add (d.snd.const_smul (u i.succ))).congr_value ?_
  simp [dir, sub_eq_neg_add]

structure Bound (r p : ℝ) (f : Plane → K) : Prop where
  hol : Hol f (disc r 0)
  price : ∀ z ∈ disc r 0, Price p (f z)

theorem Bound.lower (h : Bound r p f) {s : K} (hs : Price 0 s) :
    Bound r (p-r) (slope s f) where
  hol := h.hol.hol_difZ_const (.disc ..) _
  price z hz := by
    have hd : Price 0 (dir s) := ⟨hs.neg, .one⟩
    have e := h.hol.price_difZ_disc h.price hz hd
    rw [add_zero] at e
    exact e

omit [ArcTheory] in
theorem Bound.sectionHol (h : Bound r p f) :
    Hol (fun t => f (t, 0)) (disc r 0) :=
  h.hol.comp (Hol.id.pair (.const _)) (fun _ => cut_disc)

theorem Bound.trace (h : Bound r p f) (n) : Fee r p (trace n f) :=
  fun _ => h.sectionHol.price_coeffZ_disc (fun _ h' => h.price _ (cut_disc h')) _

structure Fits (r p : ℝ) (u : Fin n → K) (f : Plane → K) (c : Batch n) : Prop where
  fee : ∀ i, Fee r p (c i)
  close {s : ℝ} : r < s → ∀ z ∈ disc s 0,
    Price (p + n * (s-r)) (f z - fit u c z)

theorem bound_trace (h : Bound r p f) (n : ℕ) {s : ℝ} (rs : r < s) {x} (hx : Price s x) :
    Price (p + n * (s-r)) (f (x, 0) - val (trace n f) x) := by
  have t := h.sectionHol.price_sub_sum_range
    (fun _ h' => h.price _ (cut_disc h')) rs hx n
  simp only [smul_eq_mul, mul_comm (x ^ _)] at t
  rw [← Fin.sum_univ_eq_sum_range] at t
  exact t

/-- Fitting along a section controls the error throughout
if the slope has already been paid. -/
theorem bound_rise (h : Bound r p f) (n : ℕ) {s : ℝ} (rs : r < s)
    {a : K} (ha : Price 0 a)
    (hs : ∀ z ∈ disc s 0, Price (p + n * (s-r) - s) (slope a f z))
    {z} (hz : z ∈ disc s 0) :
    Price (p + n * (s-r)) (f z - val (trace n f) (proj a z)) := by
  have ht := proj_disc ha hz
  refine Price.sub_trans ?_ (bound_trace h n rs (disc0.mp ht).price)
  have hol := h.hol.mono (disc_anti rs.le)
  refine hol.price_sub_disc_of_dir (fun y hy => ?_) hz (cut_disc ht)
  rw [show z - (proj a z, 0) = z.2 • dir a from by ext <;> simp [proj, dir]; ring,
    (hol.at_disc hy).difZ_dir_smul]
  have t := (disc0.mp hz).price.2.smul (hs y hy)
  rw [add_sub_cancel] at t
  exact t

theorem Fits.step (g : Good u) (hf : Bound r p f)
    {c} (h : Fits r (p-r) (u ∘ Fin.succ) (slope (u 0) f) c) :
    Fits r p u f (next u f c) := by
  have fees (i) : Fee r p (tail u c i) :=
    (h.fee i).primitive (g.sep i.succ_ne_zero)
  have bound : Bound r p (residual u f c) := by
    refine ⟨residual_hol hf.hol c, fun z hz => (hf.price z hz).sub ?_⟩
    exact Price.sum fun i _ => (fees i).value (proj_price (g.price _) (disc0.mp hz).price)
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact bound.trace _
    | succ i => simpa only [next, Fin.cons_succ] using fees i
  · intro s rs z hz
    simp only [fit, Fin.sum_univ_succ, next, Fin.cons_zero, Fin.cons_succ]
    rw [add_comm (val ..), ← sub_sub]
    refine bound_rise bound _ rs (g.price 0) (fun y hy => ?_) hz
    rw [residual_slope g (hf.hol.at_disc (disc_anti rs.le hy)),
      Nat.cast_add, Nat.cast_one,
      show p + (↑n+1)*(s-r)-s = p-r + n*(s-r) by ring]
    exact h.close rs y hy

/-- Interpolate. On every disc on which the input is analytic
and bounded, obtain the same bound for polynomial Gauss prices.
Gain n times the width increment for the error. -/
theorem solve_fits {u : Fin n → K} (g : Good u) (h : Bound r p f) :
    Fits r p u f (solve u f) := by
  induction n generalizing p f with
  | zero =>
    refine ⟨(fun i => Fin.elim0 i), ?_⟩
    intro s rs z hz
    simpa [fit] using h.price z (disc_anti rs.le hz)
  | succ n ih =>
    rw [solve]
    exact (ih g.shift (h.lower (g.price 0))).step g h

/-! ## Lifting analytic families -/

variable {A R : Type} [Reps A R] {S : Set A}

/-- Jointly lifted analytic families on a disc. -/
structure Series (S : Set A) (r : ℝ) (F : A → Plane → K) : Prop where
  hol : ∀ i ∈ S, Hol (F i) (disc r 0)
  lift : LiftsOn (fun z => F z.1 z.2) (S ×ˢ disc r 0)

variable {F : A → Plane → K}

open ZoomCalc.LiftsOn renaming id → lid

omit [ArcTheory] in
theorem Series.rem {U : A → Fin (n+1) → K} {C : A → Batch n} (h : Series S r F)
    (hu : LiftsOn U S) (ht : LiftsOn (fun a => tail (U a) (C a)) S) :
    Series S r (fun a => residual (U a) (F a) (C a)) where
  hol a ha := residual_hol (h.hol a ha) _
  lift := h.lift.sub (LiftsOn.sum fun i _ =>
    lift_val ((ht.apply i).comp lid.fst (fun _ h => h.1))
      (lid.snd.fst.add (((hu.apply i.succ).comp lid.fst (fun _ h => h.1)).mul lid.snd.snd)))

section
variable [TransferTheory] [FilterTheory]

theorem Series.lower (h : Series S r F) {u} (hu : LiftsOn u S) :
    Series S r (fun a => slope (u a) (F a)) where
  hol a ha := (h.hol a ha).hol_difZ_const (.disc ..) _
  lift := by
    unfold slope
    refine LiftsOn.difZ_family (r := r) (f := fun y : A × Plane => F y.1)
      (v := fun y => dir (u y.1))
      ?_ ?_ lid.snd ((hu.neg.pair (.const 1)).comp lid.fst (fun _ h => h.1))
    · refine h.lift.comp (lid.fst.fst.pair lid.snd) (fun _ g => ?_)
      exact ⟨g.1.1, disc_subset g.1.2 g.2⟩
    · exact fun a ha => (h.hol _ ha.1).mono (disc_subset ha.2)

omit [ArcTheory] in
theorem Series.lift_trace (h : Series S r F) (n) :
    LiftsOn (fun a => trace n (F a)) S := by
  refine .pi fun i => ?_
  simp only [trace, coeffZ]
  refine .smul (.const _) ?_
  refine LiftsOn.iterZ_family (r := r) (f := fun a t => F a (t, 0)) ?_ ?_ (.const 0) (.const _)
  · exact h.lift.comp (lid.fst.pair (lid.snd.pair (.const _)))
      (fun _ ha => ⟨ha.1, cut_disc ha.2⟩)
  · exact fun a ha => (h.hol a ha).comp (Hol.id.pair (.const _)) (fun _ => cut_disc)

omit [ArcTheory] in
theorem Series.lift_next {U : A → Fin (n+1) → K} {C} (h : Series S r F)
    (hu : LiftsOn U S) (good : ∀ a ∈ S, Good (U a)) (hc : LiftsOn C S) :
    LiftsOn (fun a => next (U a) (F a) (C a)) S := by
  have ht : LiftsOn (fun a => tail (U a) (C a)) S :=
    .pi fun i => lift_prim (hc.apply i) ((hu.apply _).sub (hu.apply _))
      (fun a ha => ((good a ha).sep i.succ_ne_zero).ne_zero)
  refine .pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact (h.rem hu ht).lift_trace _
  | succ i =>
    simp only [next, Fin.cons_succ]
    exact ht.apply i

theorem Series.lift_solve {U : A → Fin n → K} (h : Series S r F)
    (hu : LiftsOn U S) (good : ∀ a ∈ S, Good (U a)) :
    LiftsOn (fun a => solve (U a) (F a)) S := by
  induction n generalizing F with
  | zero => simpa only [solve] using LiftsOn.const (U := S) (0 : Batch 0)
  | succ n ih =>
    simp only [solve]
    exact h.lift_next hu good
      (ih (h.lower (hu.apply 0)) (.pi fun i => hu.apply _) (fun a ha => (good a ha).shift))

end

end

/-! ## Nonlinear interpolation

Each projection is a model of a ray intercept; even for
curved rays (which themselves may be affected by the
coefficients), we can solve to high precision. We need
the linear response of phase: a variation in Cauchy
data is transported along the ray.

We iterate against the linear model, paying for the difference
on a narrower disc on which that model is accurate.
-/

def run (u : Fin n → K) (G : Batch n → Plane → K) : ℕ → Batch n
  | 0 => 0
  | j+1 => let c := run u G j; c - solve u (G c)

/-- Interpolation hypotheses. On width `p`, actual intercept and
linear model should agree through price `2p`. The phase-sum
error function `G` should begin at price `b` on the unit disc. -/
structure Sheet (u : Fin n → K) (G : Batch n → Plane → K) (p e b : ℝ) : Prop where
  good : Good u
  pos : 0 < p
  margin : e < b
  hol {c} : c ∈ disc e 0 → Hol (G c) (disc 0 0)
  knobs {z} : z ∈ disc 0 0 → Hol (G · z) (disc e 0)
  start {z} : z ∈ disc 0 0 → Price b (G 0 z)
  intercept {c z} : c ∈ disc e 0 → z ∈ disc 0 0 →
    ∃ w : Fin n → K, Price 0 w ∧
      (z ∈ disc p 0 → ∀ i, Price (2*p) (w i - proj (u i) z)) ∧
      ∀ d, difZ (G · z) c d = ∑ i, val (d i) (w i)

namespace Sheet

variable {u : Fin n → K} {G : Batch n → Plane → K} {z : Plane}

theorem hol_fit (u : Fin n → K) (z : Plane) {S} :
    Hol (fun c : Batch n => fit u c z) S :=
  Hol.sum fun i _ => hol_val (Hol.id.apply i) (.const _)

theorem dif_fit (u : Fin n → K) (z : Plane) (c d : Batch n) :
    HasDifZ (fun c : Batch n => fit u c z) c d (fit u d z) := by
  refine .sum fun i _ => .sum fun j _ => ?_
  exact ((((HasDifZ.id (x := c) (v := d)).apply i).apply j).mul (.const _)).congr_value (by simp)

theorem sub_fit (u : Fin n → K) (z : Plane) (c d : Batch n) :
    fit u c z - fit u (c - d) z = fit u d z := by
  simp [fit, val, sub_mul, Finset.sum_sub_distrib]

variable [ArcTheory]
variable {p e b a : ℝ} (h : Sheet u G p e b)
include h

theorem bound {c} (hc : Price b c) : Bound 0 b (G c) := by
  have mem := disc0.mpr (hc.high h.margin)
  refine ⟨h.hol mem, fun z hz => ?_⟩
  have diff : Price b (G c z - G 0 z) := by
    refine (h.knobs hz).price_sub_disc_of_dir (fun v hv => ?_) mem mem_disc_self
    obtain ⟨w, hw, _, eq⟩ := h.intercept hv hz
    rw [eq, sub_zero]
    exact Price.sum fun i _ => (Fee.zero_iff.mpr (hc i)).value (hw i)
  simpa only [sub_add_cancel] using diff.add (h.start hz)

theorem response {c d} (hc : c ∈ disc e 0) (hc' : c-d ∈ disc e 0)
    (hd : ∀ i, Fee p a (d i)) (hz : z ∈ disc p 0) :
    Price (a + p) (G c z - G (c-d) z - fit u d z) := by
  rw [← sub_fit u z c d, sub_sub_sub_comm]
  have hz0 := disc_anti h.pos.le hz
  refine ((h.knobs hz0).sub (hol_fit u z)).price_sub_disc_of_dir (fun v hv => ?_) hc hc'
  obtain ⟨w, _, near, eq⟩ := h.intercept hv hz0
  rw [sub_sub_cancel,
      ((((h.knobs hz0).at_disc hv).hasDifZ d).sub (dif_fit u z v d)).difZ,
      eq, fit, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  have he := near hz i
  have mn := proj_disc (h.good.price i) hz
  have mem : w i ∈ disc p 0 := disc_subset mn (he.high (by linarith only [h.pos]))
  rw [show a + p = a + 2*p - p by ring]
  exact (val_hol _).price_sub_disc (fun _ hx => (hd i).value (disc0.mp hx).price) mem mn he

theorem coefficients (j) : Price b (run u G j) := by
  induction j with
  | zero => rw [run]; exact .zero
  | succ j ih =>
    rw [run]
    exact ih.sub (fun i => Fee.zero_iff.mp ((solve_fits h.good (h.bound ih)).fee i))

theorem gains {j} (hj : j ≤ n) :
    ∀ z ∈ disc p 0, Price (b + j*p) (G (run u G j) z) := by
  induction j with
  | zero =>
    intro z hz
    simpa [run] using h.start (disc_anti h.pos.le hz)
  | succ j ih =>
    have low := h.bound (h.coefficients j)
    have high : Bound p (b + j*p) (G (run u G j)) :=
      ⟨low.hol.mono (disc_anti h.pos.le), ih (Nat.le_of_succ_le hj)⟩
    intro z hz
    have lead := (solve_fits h.good low).close h.pos z hz
    rw [sub_zero] at lead
    have mem (j) := disc0.mpr ((h.coefficients j).high h.margin)
    have mem' := mem (j+1)
    rw [run] at mem' ⊢
    have err := h.response (mem j) mem' (solve_fits h.good high).fee hz
    have r : b + ((j+1 : ℕ):ℝ)*p ≤ b + n*p :=
      add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.pos.le) b
    rw [add_assoc, ← add_one_mul, ← Nat.cast_add_one] at err
    simpa using (lead.mono r).sub err

end Sheet

open ZoomCalc.LiftsOn renaming id → lid

theorem lift_run [ArcTheory] [TransferTheory] [FilterTheory]
    {A R : Type} [Reps A R] {S : Set A}
    {U : A → Fin n → K} {G : A → Batch n → Plane → K} {p e b}
    (hs : ∀ a ∈ S, Sheet (U a) (G a) p e b)
    (hu : LiftsOn U S)
    (hg : LiftsOn (fun z => G z.1 z.2.1 z.2.2) (S ×ˢ disc e 0 ×ˢ disc 0 0))
    (j) :
    LiftsOn (fun a => run (U a) (G a) j) S := by
  induction j with
  | zero => simp only [run]; exact .const _
  | succ j ih =>
    have mem (a) (h : a ∈ S) : run (U a) (G a) j ∈ disc e 0 :=
      disc0.mpr (((hs a h).coefficients j).high (hs a h).margin)
    have ser : Series S 0 (fun a => G a (run (U a) (G a) j)) :=
      ⟨fun a h => (hs a h).hol (mem a h),
        hg.comp (lid.fst.pair ((ih.comp lid.fst (fun _ h => h.1)).pair lid.snd))
          (fun _ h => ⟨h.1, mem _ h.1, h.2⟩)⟩
    simp only [run]
    exact ih.sub (ser.lift_solve hu (fun a h => (hs a h).good))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Pencil
