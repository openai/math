module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Calibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Flame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Display matrix for optical compensation (F D7)

We prepare the right inverse using the leading pole model with
*actual* pilot velocities as pixel positions. Rows diagonal in
order; columns diagonal in pixel. The connectivity between them
is a perturbed tensor Vandermonde (positions need not remain
tensor after perturbation), contracted onto the required orders.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc
open scoped Matrix

open Place

variable [Zoom]

namespace Display

variable [Request] [Design] [Forecast] {b : Book}

variable (a : Atlas b) (c : a.Cell) (d : Date b.page) (p : Pixel b.page)

@[expose] public section

def ray :=
  let n := Node.root (Job.star d p)
  Bazaar.pilotHalf n (a.lines c n)

def norm2 := (ray a c d p 1)^2 + (ray a c d p 2)^2

def column (v : K) :=
  v^4 * norm2 a c d p * spark a c d p 0 * spark a c d p 1 / 4

def drift (r s : K) :=
  (ray a c d p 1) * r + (ray a c d p 2) * s

def field (v : K) (C r s : K) :=
  column a c d p v / (v * C - drift a c d p r s)^2

variable {a} (S : Stencil a.hush)

def factor (v : K) (z : Slot b.page) : K :=
  let k := z.i + z.j
  (k+1 : K) * k.choose z.i / v ^ (k+2)

variable (a)

/-- Expected jet from one pixel with one unit, before multiplying
by tag weights. -/
def shade (v C : K) (z : Slot b.page) :=
  column a c d p v * factor v z *
    (ray a c d p 1 ^ z.i * ray a c d p 2 ^ z.j) / C ^ (z.i + z.j + 2)

/-- Collected response. -/
def response (v : K) (z : Slot b.page) :=
  column a c d p v * factor v z *
    (ray a c d p 1 ^ z.i * ray a c d p 2 ^ z.j) * S.pulse a.charge (z.i + z.j)

structure Ready : Prop where
  filament (p : Pixel b.page) : Filament a c d p
  gridZ (p : Pixel b.page) : Price (b.i 5) (ray a c d p 1 / Bazaar.thin b - (p.1.val + 1))
  gridX (p : Pixel b.page) : Price (b.i 5) (ray a c d p 2 - (p.2.val + 1))

variable (b)

structure Rates : Prop where
  narrow : 0 ≤ b.narrow
  head : 0 < b.i 5
  bill : 0 ≤ b.i 9
  spot : G.Spice.optic b.page ≤ points b.page
  box : (G.Spice.optic b.page) * b.narrow ≤ b.i 9

end

section Align

variable {n : ℕ}

open EE Matrix

abbrev I (n : ℕ) := Fin n × Fin n

def sweep (f g : I n → K) : Matrix (I n) (I n) K :=
  of (fun i j => f j ^ i.1.val * g j ^ i.2.val)

def loc (i : Fin n) : ℝ := i.val + 1

def target (n : ℕ) : Matrix (I n) (I n) ℝ :=
  let t := vandermonde loc
  kronecker t.transpose t.transpose

omit [Request] [Design] [Forecast]

omit [Zoom] in
lemma target_ne : (target n).det ≠ 0 := by
  have h : (vandermonde (loc (n := n))).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr fun i j e =>
    Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel e))
  unfold target
  dsimp only [kronecker]
  rw [det_kronecker, det_transpose]
  exact mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h)

variable {w : ℝ}

lemma near {x : K} {i : Fin n} (hw : 0 < w) (h : Price w (x - (i.val + 1))) :
    ExactPrice 0 x ∧ MatchPrice w 0 x (K.real (loc i)) := by
  have hh : ExactPrice 0 (K.real (loc i)) := .real (by unfold loc; positivity)
  have d : Price w (x - K.real (loc i)) := by simpa [loc]
  have hx : ExactPrice 0 x := by simpa using hh.add (d.high hw)
  exact ⟨hx,hx.price,hh.price,by simpa⟩

lemma power {x y : K} (h : MatchPrice w 0 x y) (k : ℕ) :
    MatchPrice w 0 (x^k) (y^k) := by
  induction k with
  | zero => simpa only [pow_zero] using MatchPrice.refl (w := w) (Price.one (A := K))
  | succ k ih => simpa only [zero_add, pow_succ] using ih.mul h

def Aligned (t : Matrix (I n) (I n) K) : Prop := Low 0 t.det ∧ Price 0 t⁻¹

lemma aligns {f g : I n → K} (hw : 0 < w)
    (hf : ∀ j, Price w (f j - (j.1.val + 1)))
    (hg : ∀ j, Price w (g j - (j.2.val + 1))) :
    Aligned (sweep f g) := by
  have h : MatchPrice w 0 (sweep f g) (K.real.mapMatrix (target n)) := by
    refine .mat fun i j => ?_
    change MatchPrice w 0 _ (K.real (loc j.1 ^ i.1.val * loc j.2 ^ i.2.val))
    rw [map_mul, map_pow, map_pow]
    exact ((power (near hw (hf j)).2 _).mul (power (near hw (hg j)).2 _)).mono (by simp)
  have l : Low 0 (K.real.mapMatrix (target n)).det := by
    rw [← RingHom.map_det]
    exact (ExactPrice.real target_ne).low
  have l' : Low 0 (sweep f g).det := by simpa using l.add (h.det.diff.high (by simpa))
  exact ⟨l', (h.invM l' l).left⟩

lemma read {A R : Type} [Reps A R] {f : A → Matrix (I n) (I n) K} {U}
    (h : LiftsOn f U) (ok : ∀ x ∈ U, Aligned (f x)) (i j) :
    LiftsOn (fun x => (f x)⁻¹ i j) U :=
  ⟨fun x => (h.model x)⁻¹ i j, fun _ hx _ xv =>
    (h.models hx xv).inv_mat (ok _ hx).1.ne_zero i j⟩

end Align

variable {a c d} (r : Rates b) {v : K}

public theorem exact_factor (hv : ExactPrice 0 v) (z : Slot b.page) :
    ExactPrice 0 (factor v z) := by
  let k := z.i + z.j
  have hn : k.choose z.i ≠ 0 := (Nat.choose_pos (by unfold k; omega)).ne'
  have h : ExactPrice 0 ((k+1 : K) * k.choose z.i) := by
    simpa using ExactPrice.real (show (k+1 : ℝ) * k.choose z.i ≠ 0 by positivity)
  simpa only [factor, mul_zero, sub_zero] using h.div (hv.pow (k+2))

omit [Request] [Design] [Forecast] in
lemma fourth : ExactPrice 0 (4 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (show (4:ℝ) ≠ 0 by norm_num)

include r

public theorem Ready.exactZ (h : Ready a c d) :
    ExactPrice b.narrow (ray a c d p 1) := by
  have u := (near r.head (h.gridZ p)).1
  have hp : ExactPrice b.narrow (Bazaar.thin b) := .mon _
  simpa only [div_mul_cancel₀ _ hp.low.ne_zero, zero_add] using u.mul hp

public theorem Ready.exactX (h : Ready a c d) :
    ExactPrice 0 (ray a c d p 2) := (near r.head (h.gridX p)).1

public theorem Ready.norm2 (h : Ready a c d) :
    ExactPrice 0 (Display.norm2 a c d p) := by
  have x := h.exactX p r
  have z := (h.exactZ p r).price.mono r.narrow
  have xs : ExactPrice 0 (ray a c d p 2 ^ 2) := by simpa using x.pow 2
  constructor
  · exact Price.add (by simpa using z.pow 2) xs.price
  · exact xs.low.of_abs_le (by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_abs_self _))

public theorem Ready.column (h : Ready a c d) (hv : ExactPrice 0 v) :
    Price (-(b.i 9 + b.i 9)) (Display.column a c d p v) ∧
    Low (b.i 9 + b.i 9) (Display.column a c d p v) := by
  have u := (hv.pow 4).mul (h.norm2 p r)
  have l := (h.filament p).voltage
  constructor
  · exact (((u.price.mul (l 0).1).mul (l 1).1).div fourth.low).mono (by simp)
  · exact (((u.low.mul (l 0).2).mul (l 1).2).div fourth.price fourth.low.ne_zero).mono (by simp)

omit r

variable (S : Stencil a.hush)

public theorem collect (z : Slot b.page) (v : K) :
    ∫ᶻ t, shade a c d p v (Stencil.charge a.charge t) z * S.tensor t ∂(S.tray Tag)
    = response a c d p S v z := by
  rw [response, Stencil.pulse, ← smul_eq_mul, ← integralZ_smul]
  refine integralZ_congr fun t _ => ?_
  rw [shade, Stencil.probed, smul_eq_mul, mul_div_assoc', div_mul_eq_mul_div]

def row (v : K) (z : Slot b.page) :=
  factor v z * S.pulse a.charge (z.i + z.j) * Bazaar.thin b ^ z.i

def embed (r : Rates b) : Slot b.page ↪ Pixel b.page where
  toFun z := (Fin.castLE (Nat.add_le_add_right r.spot 1) z.1.1,
    Fin.castLE (Nat.add_le_add_right r.spot 1) z.1.2)
  inj' _ _ e := Subtype.ext (Prod.ext (Fin.ext (congrArg (fun x => x.1.val) e))
    (Fin.ext (congrArg (fun x => x.2.val) e)))

def sheet (a : Atlas b) (c : a.Cell) (d : Date b.page) :=
  sweep (fun p => ray a c d p 1 / Bazaar.thin b) (fun p => ray a c d p 2)

include S in
public theorem heavy (t) : a.hush ≤ a.charge t :=
  le_self_pow₀ ((by norm_num : (1:K) ≤ 2).trans (S.two.trans S.small)) (by omega)

include r

lemma row_low [IntegrationTheory] (hv : ExactPrice 0 v) (z : Slot b.page) :
    Low (b.i 9) (row S v z) := by
  refine (((exact_factor hv z).low.mul (S.pulse_low (heavy S) _)).mul
    ((ExactPrice.mon _).pow z.i).low).mono ?_
  simp only [zero_add]
  refine (mul_le_mul_of_nonneg_right ?_ r.narrow).trans r.box
  exact Nat.cast_le.mpr ((Nat.le_add_right z.i _).trans z.property)

lemma Ready.aligned (h : Ready a c d) : Aligned (sheet a c d) :=
  aligns r.head h.gridZ h.gridX

lemma response_eq (v : K) (z : Slot b.page) :
    response a c d p S v z =
    column a c d p v * row S v z * sheet a c d (embed r z) p := by
  unfold response row
  change _ = _ * _ * ((ray a c d p 1 / Bazaar.thin b) ^ z.i * _ ^ z.j)
  rw [div_pow]
  have hn : Bazaar.thin b ^ z.i ≠ 0 :=
    pow_ne_zero _ (ExactPrice.mon b.narrow).low.ne_zero
  field_simp

omit r

public def mask (r : Rates b) (a : Atlas b) (c : a.Cell) (d : Date b.page)
    (S : Stencil a.hush) (v : K) (p : Pixel b.page) (z : Slot b.page) :=
  (sheet a c d)⁻¹ p (embed r z) / row S v z / column a c d p v

variable [IntegrationTheory]

include r

public theorem Ready.mask_price (h : Ready a c d) (hv : ExactPrice 0 v) (z) :
    Price (-(3*b.i 9)) (mask r a c d S v p z) :=
  (((h.aligned r).2 p _ |>.div (row_low r S hv z)).div (h.column p r hv).2).mono
    (by linarith only)

public theorem Ready.display (h : Ready a c d) (hv : ExactPrice 0 v) (i j) :
    ∑ p, response a c d p S v i * mask r a c d S v p j =
      if i = j then 1 else 0 := by
  let M := sheet a c d
  calc
    _ = row S v i * (M * M⁻¹) (embed r i) (embed r j) / row S v j := by
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hc := (h.column p r hv).2.ne_zero
      rw [response_eq _ r, mask]
      dsimp only [M]
      -- cancel the column
      rw [mul_assoc (Display.column ..), mul_assoc (Display.column ..), ← mul_div_assoc,
        mul_div_cancel₀ _ hc]
      ring
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ ((h.aligned r).1.ne_zero.isUnit),
        Matrix.one_apply]
      simp only [(embed r).injective.eq_iff]
      split
      · subst j
        rw [mul_one, div_self (row_low r S hv i).ne_zero]
      rw [mul_zero, zero_div]

omit r [IntegrationTheory] in
public theorem ray_lifts (h : a.Readable) : Lifts (fun c => ray a c d p) := by
  let n := Node.root (Job.star d p)
  refine .sum fun i _ => ?_
  by_cases g : dims.part i ∈ dims.half
  · simp only [ite_eq_left g]
    refine (h.pilot.apply (n.ray i)).smul (.pi fun k => ?_)
    have x := h.vX.apply (n.ray i)
    have z := h.vZ.apply (n.ray i)
    fin_cases k
    · exact .const _
    · exact z.neg
    · exact x.neg
    · exact ((z.pow 2).add (x.pow 2)).div (.const _) (fun _ _ => by norm_num)
  · simp only [ite_eq_right g]
    exact .const _

variable [FrameTheory] [Elastic.Symbol.Quill] [TestLaw] [Tree.Theory]
variable {r' : G.Head.Roll b.page K} {s : Sprite b r'} {o : Assay} {tests : List Touch.Test}
  (hr : a.Record s o tests) (ho : o.star = slide)

include hr ho

omit [IntegrationTheory] in
public theorem ready (hw : ∀ p, a.works c (.star d p)) : Ready a c d where
  filament p := calibrated hr ho r.narrow (hw p)
  gridZ p := ((hr.prepared (.root _) (hw p)).optic rfl).gridZ
  gridX p := ((hr.prepared (.root _) (hw p)).optic rfl).gridX

public theorem mask_lifts (z) {f : a.Cell → K} {U}
    (hl : LiftsOn f U) (hv : ∀ c ∈ U, ExactPrice 0 (f c))
    (hw : ∀ c ∈ U, ∀ p, a.works c (.star d p)) :
    LiftsOn (fun c => mask r a c d S (f c) p z) U := by
  have h c hc := ready r hr ho (hw c hc)
  have ray' j i := ((ray_lifts (d := d) j hr.read).apply i).mono (Set.subset_univ U)
  have matrix : LiftsOn (fun c => sheet a c d) U := .matrix fun _ j =>
    .mul (.pow ((ray' j 1).div (.const _) (fun _ _ => (ExactPrice.mon _).low.ne_zero)) _)
      ((ray' j 2).pow _)
  unfold mask
  refine .div (.div (read matrix (fun c hc => (h c hc).aligned r) _ _) ?_
    (fun c hc => (row_low r S (hv c hc) z).ne_zero)) ?_
      (fun c hc => ((h c hc).column p r (hv c hc)).2.ne_zero)
  · exact .mul (.mul (.div (.const _) (hl.pow _)
      (fun c hc => pow_ne_zero _ (hv c hc).low.ne_zero)) (.const _)) (.const _)
  · have spark' i := (spark_lifts d p hr ho i).mono (fun c hc => hw c hc p)
    exact .div (.mul (.mul ((hl.pow 4).mul (((ray' p 1).pow 2).add ((ray' p 2).pow 2)))
      (spark' 0)) (spark' 1)) (.const _) (fun _ _ => fourth.low.ne_zero)

end Display

/-! ## Sampling the pole model -/

namespace Taylor
open Ark

variable (g : Grid)
variable {i j : ℕ}

lemma double_sum {α : Type} (s : Finset α) (f : α → K → K → KC) :
    g.double (fun r u => ∑ a ∈ s, f a r u) i j = ∑ a ∈ s, g.double (f a) i j := by
  simp only [Grid.double, Grid.sample, Finset.smul_sum]
  conv_lhs =>
    arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

variable {g} {μ : ℝ} (h : g.Law μ)
include h

lemma sample_pow {k} (hk : k < g.d) (a : KC) :
    g.sample (fun r => r^k • a) i = (if i = k then (1:K) else 0) • a := by
  simp only [Grid.sample, smul_smul, ← Finset.sum_smul, h.moment i hk]

lemma double_mon {k l} (hk : k < g.d) (hl : l < g.d) (a : KC) :
    g.double (fun r s => s^l • r^k • a) i j = if i = k ∧ j = l then a else 0 := by
  simp only [Grid.double, sample_pow h hl]
  by_cases hj : j = l
  · simp [hj, sample_pow h hk, ite_smul]
  · simp [hj, Grid.sample]

def series (n : ℕ) (x : K) :=
  ∑ k ∈ Finset.range n, (k+1) * x^k
def term (Z X : K) (k i : ℕ) :=
  (k+1 : K) * k.choose i * (Z^i * X^(k-i))

omit h in
lemma series_mul (n : ℕ) (x : K) :
    (1-x)^2 * series n x + x^n * ((n+1)-n*x) = 1 := by
  unfold series
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, Nat.cast_succ]
    linear_combination ih

omit h in
lemma expand (n : ℕ) (Z X r s : K) (a : KC) :
    series n (Z*r+X*s) • a =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k+1), s^(k-l) • r^l • term Z X k l • a := by
  simp only [series, add_pow, Finset.mul_sum, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  unfold term
  rw [mul_pow,mul_pow]
  ring

lemma collect (hi : i+j < g.d) (Z X : K) (a : KC) :
    g.double (fun r s => series g.d (Z*r+X*s) • a) i j =
      term Z X (i+j) i • a := by
  simp only [expand, double_sum]
  rw [Finset.sum_eq_single_of_mem (i+j) (Finset.mem_range.mpr hi)]
  · rw [Finset.sum_eq_single_of_mem i (by simp)]
    · rw [double_mon h (by omega) (by omega)]
      simp
    · intro l hl ne
      have := Finset.mem_range.mp hl
      rw [double_mon h (by omega) (by omega), ite_eq_right (by omega)]
  · intro k hk ne
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hk hl
    rw [double_mon h (by omega) (by omega), ite_eq_right (by omega)]

omit h in
lemma tail (m : 0 < μ) (n : ℕ) {x : K} (hx : Price μ x) :
    Price (n*μ) (((1-x)^2)⁻¹ - series n x) := by
  have unit : ExactPrice 0 ((1-x)^2) := by simpa using (ExactPrice.one.sub (hx.high m)).pow 2
  have cn : Price 0 (n:K) := .natCast n
  have e := (cn.add Price.one).sub ((cn.mul hx).mono (by simpa using m.le))
  have eqn : ((1-x)^2)⁻¹ - series n x = x^n * ((n+1)-n*x) / ((1-x)^2) := by
    rw [eq_div_iff unit.low.ne_zero, sub_mul, inv_mul_cancel₀ unit.low.ne_zero]
    linear_combination -(series_mul n x)
  rw [eqn]
  simpa using ((hx.pow n).mul e).div unit.low

lemma fee (m : 0 < μ) {n} (hn : n < g.d) (z : Spot n)
    {Z X : K} (hz : Price 0 Z) (hx : Price 0 X)
    {p : ℝ} {a : KC} (ha : Price p a) :
    Price (g.d*μ+p - n*μ)
      (g.jet n (fun r s => ((1-(Z*r+X*s))^2)⁻¹ • a) z -
        term Z X (z.i+z.j) z.i • a) := by
  have e := collect h (lt_of_le_of_lt z.property hn) Z X a
  rw [← e, show g.double _ z.i z.j = g.jet n (fun r s => series g.d (Z*r+X*s) • a) z from rfl,
    ← Pi.sub_apply, ← Grid.jet_sub]
  refine h.price_jet (fun i j => ?_) n z
  rw [← sub_smul]
  refine (tail m g.d ?_).smul ha
  simpa only [zero_add] using (hz.mul (h.price_node i)).add (hx.mul (h.price_node j))

end Taylor

namespace Display

variable [Request] [Design] [Forecast] {b : Book} {a : Atlas b}
variable {c : a.Cell} {d : Date b.page} (p : Pixel b.page)

lemma splitShade (z : Slot b.page) (v C : K) :
    shade a c d p v C z =
    Taylor.term (ray a c d p 1 / (v*C)) (ray a c d p 2 / (v*C)) (z.i+z.j) z.i *
      (column a c d p v / (v*C)^2) := by
  unfold shade factor Taylor.term
  simp only [Nat.add_sub_cancel_left, pow_add, mul_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

lemma splitField (r s : K) {v C : K} (h : v*C ≠ 0) :
    field a c d p v C r s =
    ((1-(ray a c d p 1 / (v*C)*r + ray a c d p 2 / (v*C)*s))^2)⁻¹ *
      (column a c d p v / (v*C)^2) := by
  unfold field drift
  generalize v*C = T at *
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, one_sub_div h, div_pow, inv_div]
  field_simp

public theorem Ready.sample (rates : Rates b) {g : Ark.Grid} {μ}
    (h : Ready a c d) (hg : g.Law μ) (m : 0 < μ) (hn : G.Spice.optic b.page < g.d)
    {v C} (hv : ExactPrice 0 v) (hC : ExactPrice 0 C)
    {q : ℝ} {A : KC} (ha : Price q A) (z : Slot b.page) :
    Price (g.d*μ + (-(b.i 9 + b.i 9)+q) - G.Spice.optic b.page * μ)
      (g.jet _ (fun r s => field a c d p v C r s • A) z - shade a c d p v C z • A) := by
  have u : ExactPrice 0 (v*C) := by simpa using hv.mul hC
  simp only [splitField _ _ _ u.low.ne_zero, splitShade, mul_smul]
  refine Taylor.fee hg m hn z ?_ ?_ (?_ : Price (-(b.i 9 + b.i 9)+q) _)
  · simpa using ((h.exactZ p rates).price.mono rates.narrow).div u.low
  · simpa using (h.exactX p rates).price.div u.low
  · simpa using ((h.column p rates hv).1.div (u.pow 2).low).smul ha

public theorem Ready.shade_price (rates : Rates b) (h : Ready a c d)
    {v C} (hv : ExactPrice 0 v) (hC : ExactPrice 0 C) (z : Slot b.page) :
    Price (-(b.i 9 + b.i 9)) (shade a c d p v C z) :=
  (((((h.column p rates hv).1.mul (exact_factor hv z).price).mul
    ((((h.exactZ p rates).price.mono rates.narrow).pow z.i).mul
      ((h.exactX p rates).price.pow z.j))).div (hC.pow _).low).mono (by simp))

end Display

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
