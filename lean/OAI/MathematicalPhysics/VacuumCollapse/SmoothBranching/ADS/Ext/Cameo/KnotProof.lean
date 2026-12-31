module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo.Knot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Knot interpolation proofs

The aperture estimates follow by Taylor expansion; to go between
a line test and homogeneous jets we use a constant Vandermonde
matrix. The column response and invertibility use power moment
extraction and a triangular matrix calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Matrix

section Barycentric

/-- Inverse of the integer slope Vandermonde. -/
def L (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (vandermonde fun i : Fin m => (i.val : ℝ))⁻¹

variable [Zoom]

lemma vand_sum {m : ℕ} (a b : Fin m) :
    ∑ i : Fin m, K.real (L m a i) * (i.val : K)^b.val =
      if a = b then 1 else 0 := by
  have hV : IsUnit (vandermonde fun i : Fin m => (i.val : ℝ)).det := by
    rw [isUnit_iff_ne_zero, det_vandermonde_ne_zero_iff]
    exact fun i j h => Fin.ext (Nat.cast_injective h)
  have h := congrArg (fun V : Matrix (Fin m) (Fin m) ℝ => K.real (V a b))
    (nonsing_inv_mul _ hV)
  simpa only [mul_apply, vandermonde_apply, map_sum, map_mul, map_pow,
    map_natCast, one_apply, apply_ite K.real, map_one, map_zero, L] using h

lemma scale_sum {n} (c : Channel n) (e : ℝ) (j : Fin (c.k+1)) :
    ∑ i, c.scale e i * (mon e * i.val)^j.val =
      if Fin.last c.k = j then 1 else 0 := by
  have aux i : c.scale e i * (mon e * i.val)^j.val =
      (mon (-(c.k * e)) * mon e ^ j.val) *
        (K.real (L _ (Fin.last c.k) i) * (i.val : K)^j.val) := by
    rw [c.scale_def, mul_pow, mul_mul_mul_comm]
    rfl
  simp_rw [aux, ← Finset.mul_sum, vand_sum]
  split
  · subst j
    have mon_nsmul (k : ℕ) : mon (k*e) = mon e ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, mon_add, ih, pow_succ]
    rw [mul_one, Fin.val_last, mon_neg, mon_nsmul, inv_mul_cancel₀]
    exact pow_ne_zero _ (mon_pos _).ne'
  · exact mul_zero _

/-- Coefficients synthesizing a value at a vector `z` from the
integer slopes of the same degree. -/
def synth (z : Screen) (k : ℕ) (i : Fin (k+1)) : K :=
  ∑ j : Fin (k+1), ((z 0)^(k-j.val) * (z 1)^j.val) * K.real (L _ j i)

lemma synth_price {z : Screen} (hz : Price 0 z) (k : ℕ) (i : Fin (k+1)) :
    Price 0 (synth z k i) :=
  .sum fun j _ => by
    simpa only [mul_zero, add_zero] using
      (((hz 0).pow (k-j.val)).mul ((hz 1).pow j.val)).mul (Price.real (L _ j i))

lemma synth_pow (z : Screen) {k} (d : Fin (k+1)) :
    ∑ i, synth z k i * (i.val : K)^d.val = (z 0)^(k-d.val) * (z 1)^d.val := by
  simp_rw [synth, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc ((z 0)^_ * _), ← Finset.mul_sum, vand_sum]
  simp

lemma synth_multi {k} {A : Type} [AddCommMonoid A] [Module K A]
    (P : MultilinearMap K (fun _ : Fin k => Screen) A) (z : Screen) :
    ∑ i, synth z k i • P (fun _ => ![1, i.val]) = P (fun _ => z) := by
  let e : Screen := ![1,0]
  let f : Screen := ![0,1]
  let a (s : Finset (Fin k)) := P (s.piecewise (fun _ => f) (fun _ => e))
  have expand (x : Screen) : P (fun _ => x) =
      ∑ s : Finset (Fin k), (x 0 ^ (k-s.card) * x 1 ^ s.card) • a s := by
    have hadd : (fun _ : Fin k => x) =
        (fun _ => x 1 • f) + (fun _ => x 0 • e) := by
      funext _ i; fin_cases i <;> simp [e, f]
    rw [hadd, P.map_add_univ]
    refine Finset.sum_congr rfl fun s _ => ?_
    let v := s.piecewise (fun _ => x 1) (fun _ => x 0)
    have h : s.piecewise (fun _ => x 1 • f) (fun _ => x 0 • e) =
        fun i => v i • s.piecewise (fun _ => f) (fun _ => e) i := by
      funext i
      by_cases hi : i ∈ s <;> simp [v, hi]
    have hv : ∏ i, v i = x 0 ^ (k-s.card) * x 1 ^ s.card := by
      simp [v, Finset.prod_piecewise, show Finset.univ \ s = sᶜ from rfl,
        Finset.card_compl, mul_comm]
    rw [h, P.map_smul_univ, hv]
  simp_rw [expand, Finset.smul_sum, smul_smul, cons_val_zero,
    cons_val_one, one_pow, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_smul]
  let d : Fin (k+1) :=
    ⟨s.card, Nat.lt_succ_iff.mpr ((Finset.card_le_univ s).trans (Fintype.card_fin _).le)⟩
  exact congrArg (fun x : K => x • a s) (synth_pow z d)

end Barycentric

variable [Zoom] [ArcTheory]

section Taylor

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : Screen → A} {p s r : ℝ} {n : ℕ}

def term (h : Hol f (disc s 0)) (j : ℕ) : MultilinearMap K (fun _ : Fin j => Screen) A :=
  (j.factorial : K)⁻¹ • (h.at_disc mem_disc_self).iterZMultilinear j

lemma jet_eq (h : Hol f (disc s 0)) (c : Channel n) :
    jet n f c = term h c.k (fun _ => c.dir) := by
  have H : (fun t : K => f (t • c.dir)) = fun t => f (0 + t • c.dir) :=
    funext fun _ => by rw [zero_add]
  rw [jet, H, coeffZ_line]
  rfl

lemma rem_price (h : Hol f (disc s 0)) (hp : ∀ z ∈ disc s 0, Price p (f z))
    {z : Screen} (hz : Price r z) (hs : s < r) (m : ℕ) :
    Price (p+m*(r-s)) (f z - ∑ i : Fin m, term h i (fun _ => z)) := by
  have h0 : Price r (z - 0) := by rwa [sub_zero]
  have H := h.price_taylor_disc hp (mem_disc.mpr (h0.high hs)) h0 m
  rw [← Fin.sum_univ_eq_sum_range, sub_zero] at H
  exact H

lemma taylorProof (c : Channel n) (h : Hol f (disc s 0)) (hp : ∀ z ∈ disc s 0, Price p (f z)) :
    Price (p - c.k*s) (jet n f c) ∧
    ∀ e, s < e → Price (p+e-(c.k+1)*s) (dd n e f c - jet n f c) := by
  constructor
  · have h' := h.price_iterZ_disc' hp mem_disc_self c.k
      (v := fun _ => c.dir) (q := 0) (fun _ => c.price_dir)
    rw [zero_sub, mul_neg, ← sub_eq_add_neg] at h'
    have hfac := Price.real (c.k.factorial : ℝ)⁻¹
    rw [map_inv₀, map_natCast] at hfac
    rw [jet_eq h]
    exact (hfac.smul h').mono (zero_add _).ge
  intro e he
  let g (z : Screen) := ∑ j : Fin (c.k+1), term h j (fun _ => z)
  have rem := price_dd_raw (f := fun z => f z - g z)
    (fun i => rem_price h hp (c.price_sample e i) he (c.k+1))
  have ddg : dd n e g c = jet n f c := by
    dsimp only [g]
    rw [dd_sum, jet_eq h]
    unfold dd Channel.sample
    simp_rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_smul, ← Finset.sum_smul, scale_sum]
    simp
  rw [dd_sub, ddg, Nat.cast_add, Nat.cast_one] at rem
  convert rem using 1
  ring

lemma recoverProof {w} {z : Screen} (h : Hol f (disc s 0))
    (hp : ∀ z ∈ disc s 0, Price p (f z))
    (jet_price : ∀ c : Channel n, Price w (jet n f c))
    (hz : Price r z) (hs : s < r) (hr : 0 ≤ r) :
    Price (min w (p+((n : ℝ)+1)*(r-s))) (f z) := by
  have rem := rem_price h hp hz hs (n+1)
  rw [Nat.cast_add, Nat.cast_one] at rem
  have poly : Price w (∑ i : Fin (n+1), term h i (fun _ => z)) := by
    refine .sum fun i _ => ?_
    rw [← synth_multi (term h i)]
    refine .sum fun j _ => ?_
    let c : Channel n := ⟨i, Nat.le_of_lt_succ i.isLt, j⟩
    have H := jet_price c
    rw [jet_eq h] at H
    exact ((synth_price (hz.mono hr) i j).smul H).mono (zero_add _).ge
  have H := (rem.mono (min_le_right ..)).add (poly.mono (min_le_left ..))
  rwa [sub_add_cancel] at H

end Taylor

section Column

/-!
A column depends only on one linear form in the angle. Compute
the univariate coefficients from the denominator recurrence, and
use coefficient shift to prove the triangular composition rule.
-/

lemma coeff_mul_var {g : K → K} (hg : Arc g) (j : ℕ) :
    coeffZ (fun x => x * g x) (j+1) = coeffZ g j := by
  rw [← (Arc.id.mul hg).coeffZ_shift]
  suffices shiftZ (fun x => x * g x) = g from by rw [this]
  funext x
  by_cases hx : x = 0
  · rw [hx, shiftZ, slopeZ_zero,
      (Arc.id.atZ zero_mem_delta).difZ_mul (hg.atZ zero_mem_delta), difZ_id]
    simp
  · apply mul_left_cancel₀ hx
    simpa only [zero_mul, sub_zero, smul_eq_mul] using smul_shiftZ (fun x => x * g x) x

lemma denom_recurrence {t β : K} {g f : K → K} (hg : Arc g)
    (hf : ∀ x ∈ delta, (t + β * x) * g x = f x) (j : ℕ) :
    coeffZ f (j+1) = t * coeffZ g (j+1) + β * coeffZ g j := by
  have hvar := Arc.id.mul hg
  have h : coeffZ f (j+1) =
      coeffZ (fun x => t • g x + β • (x * g x)) (j+1) := by
    refine coeffZ_congr ?_ _
    have ev : delta ∈ nhdsZ (0 : K) :=
      mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)
    filter_upwards [ev] with x hx
    rw [← hf x hx, add_mul, mul_assoc]
    rfl
  rw [h, ((Arc.const t).smul hg).coeffZ_add ((Arc.const β).smul hvar),
    hg.coeffZ_const_smul, hvar.coeffZ_const_smul, coeff_mul_var hg]
  rfl

lemma coeff_double_pole {t β : K} (ht : ExactPrice 0 t) (hb : Price 0 β) :
    Arc (fun x => (t + β*x)⁻¹ ^ 2) ∧
    ∀ j, coeffZ (fun x => (t + β*x)⁻¹ ^ 2) j =
      (-1)^j * (j+1 : K) * β^j * t⁻¹^(j+2) := by
  have denom (x) (hx : x ∈ delta) : ExactPrice 0 (t + β*x) :=
    ht.add (by simpa only [add_zero] using hb.mul_high (mem_delta.mp hx))
  let g := fun x => (t + β*x)⁻¹
  let f := fun x => g x ^ 2
  have hg : Arc g :=
    ((Arc.const t).add ((Arc.const β).mul Arc.id)).inv
      (fun x hx => (denom x hx).price) (denom 0 zero_mem_delta).low
  have hf : Arc f := hg.pow _
  have hn := ht.low.ne_zero
  have solve {x y z : K} (h : x = t*y + z) : y = t⁻¹ * (x-z) := by
    rw [h, add_sub_cancel_right, inv_mul_cancel_left₀ hn]
  have simple (j) : coeffZ g j = (-1)^j * β^j * t⁻¹^(j+1) := by
    induction j with
    | zero => simp [g]
    | succ j ih =>
      have h := denom_recurrence hg (f := fun _ => 1)
        (fun x hx => mul_inv_cancel₀ (denom x hx).low.ne_zero) j
      rw [ih, coeffZ_const_succ] at h
      rw [solve h]
      ring
  refine ⟨hf, ?_⟩
  intro j
  change coeffZ f j = _
  induction j with
  | zero => simp [f, g]
  | succ j ih =>
    have h := denom_recurrence (t := t) (β := β) hf (f := g) (fun x hx => by
      dsimp [f, g]
      rw [sq, mul_inv_cancel_left₀ (denom x hx).low.ne_zero]) j
    rw [solve h, simple, ih, Nat.cast_add, Nat.cast_one]
    ring

variable {ι : Type} [Fintype ι] {t : ι → K}

def line (t a : ι → K) (β x : K) : K :=
  ∑ i, a i • ((t i + β * x)⁻¹ ^ 2)

lemma line_coeff (a : ι → K) {β : K}
    (ht : ∀ i, ExactPrice 0 (t i)) (hb : Price 0 β) :
    Arc (line t a β) ∧
    ∀ j, coeffZ (line t a β) j = moment t a j * ((-1)^j * (j+1:K) * β^j) := by
  have hp i := coeff_double_pole (ht i) hb
  have h i (_ : i ∈ Finset.univ) := (Arc.const (a i)).smul (hp i).1
  refine ⟨Arc.sum h, fun j => ?_⟩
  unfold line
  rw [coeffZ_sum h, moment, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hp i).1.coeffZ_const_smul, (hp i).2, smul_eq_mul, ← mul_assoc]
  ac_rfl

lemma jetColumnProof {n : ℕ} (a : ι → K) (c : Channel n)
    {b : Screen} (ht : ∀ i, ExactPrice 0 (t i)) (hb : Price 0 b) :
    jet n (column t a b) c = moment t a c.k * shape b c := by
  have hp : Price 0 (b ⬝ᵥ c.dir) :=
    .sum fun i _ => ((hb i).mul (c.price_dir i)).mono (zero_add _).ge
  have eq : (fun x => column t a b (x • c.dir)) = line t a (b ⬝ᵥ c.dir) := by
    funext x
    simp only [column, kernel, line, dotProduct_smul, smul_eq_mul,
      mul_comm x (b ⬝ᵥ c.dir)]
  rw [jet, eq, (line_coeff a ht hp).2, shape]

/-- Composition at the first significant term. -/
lemma lead_comp {q m x : K → K}
    (hq : Arc q) (hm : Arc m) (hx : Arc x) (hx0 : x 0 = 0)
    (hd : Set.MapsTo x delta delta)
    (j : ℕ) (hz : ∀ i < j, coeffZ q i = 0) :
    coeffZ (fun s => m s * q (x s)) j =
      m 0 * coeffZ q j * difZ x 0 1 ^ j := by
  induction j generalizing q m with
  | zero => rw [coeffZ_zero, coeffZ_zero, hx0, pow_zero, mul_one]
  | succ j ih =>
    have h0 : q 0 = 0 := by simpa using hz 0 (Nat.zero_lt_succ j)
    have e : (fun s => m s * q (x s)) =
        fun s => s * ((m s * shiftZ x s) * shiftZ q (x s)) := by
      funext s
      have eq := smul_shiftZ q (x s)
      have ex := smul_shiftZ x s
      rw [smul_eq_mul, h0, sub_zero] at eq
      rw [smul_eq_mul, hx0, sub_zero] at ex
      rw [← mul_assoc s, mul_left_comm s, ex, mul_assoc, eq]
    have h := hm.mul hx.shift
    rw [e, coeff_mul_var (h.mul (hq.shift.comp hx hd)),
      ih hq.shift h, hq.coeffZ_shift, pow_succ, shiftZ, slopeZ_zero]
    · ac_rfl
    · intro i hi
      rw [hq.coeffZ_shift, hz (i+1) (Nat.succ_lt_succ hi)]

lemma transformed_lead {R : Screen → K} {Z : Screen → Screen} {b : Screen}
    {n : ℕ} (c : Channel n) (a : ι → K) (j : K)
    (ht : ∀ i, ExactPrice 0 (t i)) (hb : Price 0 b)
    (hR : Hol R (disc 0 0)) (hZ : Hol Z (disc 0 0))
    (hmap : Set.MapsTo Z (disc 0 0) (disc 0 0))
    (h0 : Z 0 = 0) (hd : ∀ v, difZ Z 0 v = j • v)
    (hz : ∀ i < c.k, moment t a i = 0) :
    jet n (fun z => R z * column t a b (Z z)) c =
      R 0 * j^c.k * moment t a c.k * shape b c := by
  let L : Screen →ₗ[K] K :=
    { toFun := fun v => b ⬝ᵥ v
      map_add' := dotProduct_add b
      map_smul' := fun u v => dotProduct_smul .. }
  let z (s : K) := 0 + s • c.dir
  let x s := L (Z (z s))
  let m s := R (z s)
  have hm : Arc m := hR.line c.price_dir
  have hx' : Arc (fun s => Z (z s)) := hZ.line c.price_dir
  have hx : Arc x := hx'.linear L
  have hx0 : x 0 = 0 := by simp [x, z, h0]
  have dv : difZ x 0 1 = j * (b ⬝ᵥ c.dir) := by
    unfold x
    rw [(hx'.atZ zero_mem_delta).difZ_linear]
    dsimp only [z]
    rw [difZ_line, hd, map_smul]
    rfl
  have hxmap : Set.MapsTo x delta delta := by
    intro s hs
    have h : Z (z s) ∈ disc 0 0 := hmap (mapsTo_line_disc 0 c.price_dir hs)
    rw [mem_disc, sub_zero] at h
    show High 0 (b ⬝ᵥ Z (z s))
    exact .sum fun i _ => by
      simpa only [zero_add] using (hb i).mul_high (h.apply i)
  have e : (fun s => R (s • c.dir) * column t a b (Z (s • c.dir))) =
      fun s => m s * line t a 1 (x s) := by
    funext s
    simp [column, kernel, m, x, z, line, L]
  have hf := line_coeff a ht Price.one
  rw [jet, e, lead_comp hf.1 hm hx hx0 hxmap, dv, hf.2]
  · rw [show m 0 = R 0 by simp [m, z], one_pow, mul_one, mul_pow, shape]
    ring
  · intro i hi
    rw [hf.2, hz i hi, zero_mul]

end Column

section Blocks

/-!
Diagonal block determinants are exact units for price. We use this
also to control the inverse matrix, with no loss growing in the degree.
-/

omit [ArcTheory]

lemma exactProd {α : Type} {s : Finset α} {f : α → K}
    (h : ∀ a ∈ s, ExactPrice 0 (f a)) :
    ExactPrice 0 (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact .one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa only [add_zero] using (h a (Finset.mem_insert_self ..)).mul
      (ih fun _ hb => h _ (Finset.mem_insert_of_mem hb))

section
variable {α : Type} [Fintype α] [DecidableEq α] {J : Matrix α α K}

lemma price_det (h : ∀ i k, Price 0 (J i k)) : Price 0 J.det := by
  rw [det_apply]
  refine .sum fun σ _ => ?_
  have hp : Price 0 (∏ i, J (σ i) i) := by
    simpa using Price.prod (s := Finset.univ) (fun i _ => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
  · rw [e, one_smul]
    exact hp
  · rw [e, Units.neg_smul, one_smul]
    exact hp.neg

lemma rightUnit (h : ∀ i k, Price 0 (J i k)) (hd : ExactPrice 0 J.det) :
    ∃ J' : Matrix α α K, (∀ c d, Price 0 (J' c d)) ∧ J * J' = 1 := by
  refine ⟨J⁻¹, fun i k => ?_, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.low.ne_zero)⟩
  rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, adjugate_apply]
  refine (hd.low.inv.smul (price_det ?_)).mono (by simp)
  intro u v
  rw [updateRow_apply, Pi.single_apply]
  split
  · split
    · exact .one
    · exact .zero
  · exact h u v

end

lemma exactNatCast {n : ℕ} (h : 0 < n) : ExactPrice 0 (n : K) := by
  simpa only [map_natCast] using ExactPrice.real (show (n : ℝ) ≠ 0 from by positivity)

lemma exactPower {x : K} (h : ExactPrice 0 x) (k : ℕ) : ExactPrice 0 (x^k) := by
  simpa only [mul_zero] using h.pow k

lemma exactMul {x y : K} (hx : ExactPrice 0 x) (hy : ExactPrice 0 y) :
    ExactPrice 0 (x*y) := by
  simpa only [add_zero] using hx.mul hy

lemma exactVand {k : ℕ} {x : Fin k → K}
    (hx : ∀ i j, i ≠ j → ExactPrice 0 (x i - x j)) :
    ExactPrice 0 (vandermonde x).det := by
  rw [det_vandermonde]
  exact exactProd (fun i _ => exactProd fun j hj => hx j i (Finset.mem_Ioi.mp hj).ne')

/-- Determinant for a single degree, with common factor `q`. -/
lemma exactDegree {k : ℕ} {L u : Fin (k+1) → K} {q : K}
    (hu : ∀ i, ExactPrice 0 (u i))
    (hL : ∀ i j, i ≠ j → ExactPrice 0 (L i - L j))
    (hq : ExactPrice 0 q)
    {B : Matrix (Fin (k+1)) (Fin (k+1)) K}
    (hB : ∀ i j, B i j = q * (u j + u j*L j*i.val)^k) :
    ExactPrice 0 B.det := by
  let x := fun i : Fin (k+1) => (i.val : K)
  have hx : ∀ i j, i ≠ j → ExactPrice 0 (x i - x j) := by
    intro i j hne
    have e : (i.val : ℝ) - j.val ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne (Fin.ext (Nat.cast_injective h)))
    simpa only [map_sub, map_natCast] using ExactPrice.real e
  have eq : B = q • (vandermonde x *
      diagonal (fun i => (k.choose i.val : K)) *
      (vandermonde L)ᵀ * diagonal (fun i => (u i)^k)) := by
    ext i j
    rw [hB, Matrix.smul_apply, smul_eq_mul, mul_diagonal, mul_apply]
    have fac : u j + u j * L j * i.val = (x i * L j + 1) * u j := by
      unfold x; ring
    rw [fac, mul_pow, add_pow, ← Fin.sum_univ_eq_sum_range]
    simp_rw [mul_diagonal, transpose_apply, vandermonde_apply, one_pow, mul_one, mul_pow]
    simp_rw [mul_right_comm ((x i)^_) ((L j)^_)]
  rw [eq, det_smul, det_mul, det_mul, det_mul, det_transpose, det_diagonal, det_diagonal]
  refine exactMul (exactPower hq _) (exactMul (exactMul (exactMul (exactVand hx) ?_)
    (exactVand hL)) (exactProd fun _ _ => exactPower (hu _) _))
  exact exactProd fun i _ => exactNatCast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt))

variable {n : ℕ}

def orderIndex (c : Channel n) : OrderDual (Fin (n+1)) :=
  (⟨c.k, Nat.lt_succ_iff.mpr c.le⟩ : Fin (n+1))

def stripeEquiv (k : Fin (n+1)) :
    Fin (k.val+1) ≃ {c : Channel n // orderIndex c = k} where
  toFun i := ⟨⟨k, Nat.le_of_lt_succ k.isLt, i⟩, rfl⟩
  invFun c := Fin.cast (congrArg (fun i : Fin (n+1) => i.val+1) c.2) c.1.line
  left_inv _ := rfl
  right_inv := by rintro ⟨c,h⟩; subst k; rfl

lemma triangular {b : Fin (n+1) → Screen} {r j : K}
    {J : Matrix (Channel n) (Channel n) K}
    (hb : Spans b) (hr : ExactPrice 0 r) (hj : ExactPrice 0 j)
    (hJ : ∀ c d, c.k ≤ d.k →
      J c d = r * j^c.k * (if c.k = d.k then 1 else 0) * shape (b d.slope) c) :
    ExactPrice 0 J.det := by
  have htri : J.BlockTriangular orderIndex := by
    intro c d h
    change c.k < d.k at h
    rw [hJ c d h.le, ite_eq_right h.ne, mul_zero, zero_mul]
  obtain ⟨u, L, hb, hu, _, hL⟩ := hb.coords
  rw [htri.det_fintype]
  refine exactProd ?_
  intro k _
  rw [← det_submatrix_equiv_self (stripeEquiv k)]
  let k' : Fin (n+1) := k
  let t := k'.val
  let q := r * j^t * ((-1)^t * (t+1:K))
  let c (i : Fin (t+1)) := (stripeEquiv k i).1
  let f (i : Fin (t+1)) := (c i).slope
  have hf : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun i => i.val) e)
  refine exactDegree (u := u ∘ f) (L := L ∘ f) (q := q)
    (fun i => hu _) (fun i l h => hL _ _ (hf.ne h)) ?_ (fun i l => ?_)
  · refine exactMul (exactMul hr (exactPower hj _)) (exactMul
      (exactPower ExactPrice.one.neg _) ?_)
    simpa using (exactNatCast (Nat.zero_lt_succ t))
  · change J (c i) (c l) = _
    have dot : b (f l) ⬝ᵥ (c i).dir = u (f l) + u (f l) * L (f l) * i.val := by
      change b (f l) ⬝ᵥ ![1, i.val] = _
      simp [hb, dotProduct, Fin.sum_univ_succ]
    rw [hJ (c i) (c l) le_rfl, ite_eq_left (show (c i).k = (c l).k from rfl),
      mul_one, shape, dot, ← mul_assoc]
    rfl

end Blocks

section Stencil

/-!
Node weights. Specify moments in one contiguous interval of powers,
leaving one at the end free to avoid zeros.
-/

omit [Zoom] [ArcTheory]

lemma prescribe {N} {t : Fin N → ℝ} (ht : Function.Injective t) (w : ℕ → ℝ) :
    ∃ v : Fin N → ℝ, ∀ j < N, ∑ i, v i * (t i)^j = w j := by
  have h := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ht)
  let u (i : Fin N) := w i
  let v := u ᵥ* (vandermonde t)⁻¹
  have hv : v ᵥ* vandermonde t = u := by
    unfold v
    rw [vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]
  exact ⟨v, fun j hj => congrFun hv ⟨j,hj⟩⟩

lemma prescribe_nonzero {N} {t : Fin (N+1) → ℝ} (ht : Function.Injective t)
    (w : ℕ → ℝ) :
    ∃ v : Fin (N+1) → ℝ, (∀ i, v i ≠ 0) ∧ ∀ j < N, ∑ i, v i * (t i)^j = w j := by
  obtain ⟨x, hx⟩ := prescribe ht w
  obtain ⟨y, hy⟩ := prescribe ht (fun j => if j = N then 1 else 0)
  -- The last row of the inverse Vandermonde has no zeros.
  have hne i : y i ≠ 0 := by
    intro h
    have row (j : ℕ) (hj : j < N+1) :
        ∑ k, y (i.succAbove k) * (t (i.succAbove k))^j =
          if j = N then 1 else 0 := by
      rw [← hy j hj, Fin.sum_univ_succAbove (fun i => y i * (t i)^j) i,
        h, zero_mul, zero_add]
    have eq : (fun k => y (i.succAbove k)) = (0 : Fin N → ℝ) :=
      eq_zero_of_forall_pow_sum_mul_pow_eq_zero
        (ht.comp (Fin.succAbove_right_injective (p := i)))
        (fun j => (row j (by omega)).trans (ite_eq_right j.isLt.ne))
    have ez k : y (i.succAbove k) = 0 := congrFun eq k
    simpa [ez] using row N (by omega)
  obtain ⟨r, hr⟩ := (Set.finite_range (fun i => x i / y i)).exists_notMem
  refine ⟨fun i => x i - r*y i, fun i h => hr ⟨i, (div_eq_iff (hne i)).mpr
    (sub_eq_zero.mp h)⟩, fun j hj => ?_⟩
  simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hx j (by omega), hy j (by omega),
    ite_eq_right hj.ne, mul_zero, sub_zero]

lemma stencilProof (n stop N d : ℕ) (t : Fin N → ℝ)
    (hN : n + stop + 3 ≤ N) (ht : Function.Injective t) (hz : ∀ i, t i ≠ 0) :
    ∃ a : Fin N → ℝ,
      (∀ i, a i ≠ 0) ∧
      (∀ j < stop, ∑ i, a i * (t i)^j = 0) ∧
      (∀ k ≤ n, moment t a k = if k = d then 1 else 0) := by
  cases N with
  | zero => omega
  | succ m =>
    obtain ⟨v, hne, hv⟩ := prescribe_nonzero ht (fun j => if j+d = n then 1 else 0)
    refine ⟨fun i => v i * (t i)^(n+2),
      fun i => mul_ne_zero (hne i) (pow_ne_zero _ (hz i)), ?_, ?_⟩
    · intro j hj
      simp_rw [mul_assoc, ← pow_add]
      rw [hv _ (by omega), ite_eq_right (by omega)]
    · intro k hk
      have shift i : t i ^ (n+2) * (t i)⁻¹ ^ (k+2) = t i ^ (n-k) := by
        conv => lhs; lhs; rhs; rw [show n+2 = n-k + (k+2) by omega]
        rw [pow_add, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (hz i)), mul_one]
      simp_rw [moment, mul_assoc, shift]
      rw [hv (n-k) (by omega)]
      exact if_congr (by omega) rfl rfl

end Stencil

omit [Zoom] in
public theorem makeKnotTheory : KnotTheory where
  taylor := taylorProof
  recover := recoverProof
  jet_column := fun a _ c => jetColumnProof a c
  stencil := stencilProof
  right_inverse := by
    intro _ n ι _ b t a R Z j J hb ht ha hm hR hZ hpR hpZ hr h0 hd hj hJ
    have hmap := hZ.mapsTo_disc hpZ
    rw [h0] at hmap
    refine rightUnit ?_ (triangular hb hr hj ?_)
    · intro c d
      rw [hJ]
      have hf := hR.mul ((hol_column (ht d) (hb.price d.slope)).comp hZ hmap)
        (g := fun z => column (t d) (a d) (b d.slope) (Z z))
      have hp := (taylorProof (p := 0) c hf (fun z hz =>
        ((hpR z hz).mul
          (price_column (ht d) (ha d) (hb.price _) (hmap hz))).mono (zero_add _).ge)).1
      simpa only [mul_zero, sub_zero] using hp
    · intro c d h
      rw [hJ, transformed_lead c (a d) j (ht d) (hb.price _) hR hZ hmap h0 hd, hm d _ c.le]
      intro i hi
      rw [hm d i (hi.le.trans c.le), ite_eq_right (hi.trans_le h).ne]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Cameo.makeKnotTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo
