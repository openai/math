module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Slope.Slope
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Swift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Picking stations: a four-point argument

Working over the zoom field. In place of a metric Diophantine
theorem, we use this short-scale observation:

Suppose four pitches are close, have first frequencies Φ in
arithmetic positions, and there's one simultaneous small divisor
(same charges (a, c)) involving the other two frequencies τ, Ω.
If the first spacing and height parameters are chosen right, this
is impossible. We eliminate the four new integers H by recovering
a collinearity, then use a Vandermonde determinant and the Wronskian
rank condition.

See `four` for the parameters. We use the usual valuation notation;
`s` prices the reciprocal denominator in the grid search.

After the four-point lemma we describe the search in detail: a
finite test on a progression of numerator candidates. Under rank
and regularity hypotheses it succeeds. Then we apply the procedure
twice to provide `Theory` as specified in `Glide.Slope`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Slope

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped DPrice XPay RealArith

open Ultra ZoomCalc
open scoped Matrix Matrix.Norms.Elementwise FastInstances
open scoped FastInstances.Elementwise Swift

section

variable [Zoom] {w s : ℝ} {y : K} {b : Spine K}

/-! ## Controlling the three curves at a center -/

structure Seat (b : Spine K) (y : K) (w : ℝ) : Prop where
  phi : FairZ w y b.Φ
  tau : FairZ w y b.τ
  omega : FairZ w y b.Ω
  rank : Rank b y w

theorem Seat.nn (h : Seat b y w) : 0 ≤ w := h.phi.nonneg

theorem Seat.mono (h : Seat b y w) (e : w ≤ s) : Seat b y s :=
  ⟨h.phi.mono e, h.tau.mono e, h.omega.mono e, Low.mono h.rank e⟩

theorem Ready.seat (h : Ready b w) (hy : b.Wide y) (r : Rank b y w) :
    Seat b y w :=
  ⟨⟨h.width, h.phi.hol _ hy, h.phi.val _ hy⟩,
   ⟨h.width, h.tau.hol _ hy, h.tau.val _ hy⟩,
   ⟨h.width, h.omega.hol _ hy, h.omega.val _ hy⟩, r⟩

variable [ArcTheory]

theorem Seat.mat_fair (h : Seat b y w) :
    FairZ (4*w) y (mat b.Φ b.τ b.Ω) := by
  have nn := h.nn
  refine .matrix (by positivity) fun i j => ?_
  have small : disc (4*w) y ⊆ disc w y := disc_anti (by rarith [nn])
  have key {f : K → K} (hf : FairZ w y f) :
      FairZ (4*w) y (fun p => iterZ (i.val+1) f p (fun _ => 1)) := by
    refine ⟨by positivity, (hf.hol.hol_iterZ_const (.disc ..) ..).mono small, fun p hp => ?_⟩
    apply (hf.hol.price_iterZ_disc' hf.bound (small hp) _ (q := 0) (fun _ => .one)).mono
    have hi : ((i.val+1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast i.isLt
    rarith [hi * nn]
  fin_cases j
  · exact key h.phi
  · exact key h.tau
  · exact key h.omega

theorem Seat.det_fair (h : Seat b y w) :
    FairZ (12*w) y (fun p => (mat b.Φ b.τ b.Ω p).det) :=
  h.mat_fair.det.mono (by rw [Fintype.card_fin]; push_cast; rarith)

theorem Seat.det_low (h : Seat b y w) :
    Low (3*w) (mat b.Φ b.τ b.Ω y).det :=
  fun g => h.rank ((g.mul_price (h.phi.dif .one).price).mono (by rarith))

theorem Seat.slope_low (h : Seat b y w) : Low (13*w) (difZ b.Φ y 1) :=
  fun g => h.rank ((h.det_fair.price.mul_high g).mono (by rarith))

theorem Seat.move (h : Seat b y w) {z : K} (hz : High (29*w) (z-y)) :
    Seat b z w := by
  have hd : z ∈ disc w y := hz.mono (by rarith [h.nn])
  refine ⟨h.phi.center hd, h.tau.center hd, h.omega.center hd, ?_⟩
  exact (h.det_fair.mul (h.phi.dif .one)).low h.rank (hz.mono (by rarith))

theorem linearize {f : K → K} (h : FairZ w y f)
    {p : K} (hp : Price s (p - y)) (hs : w < s) :
    Price (-w + 2*(s-w)) (f p - f y - (p-y) * difZ f y 1) := by
  rw [← smul_eq_mul (p-y), ← h.holAt.difZ_eq_smul]
  exact h.hol.price_sub_difZ_disc h.bound (hp.high hs) hp

/-! ## Finding a pitch for a target -/

theorem Seat.hit (hs : 0 < s) (h : Seat b y (0.000001*s))
    {t : K} (ht : Price (0.564*s) (t - b.Φ y)) :
    ∃ p, High (0.56*s) (p-y) ∧ b.Φ p = t := by
  let L := difZ b.Φ y 1
  have lo : Low (13*(0.000001*s)) L := h.slope_low
  have ne := lo.ne_zero
  let F (p) := p - (b.Φ p - t) * L⁻¹
  have basin : BasinZ F (disc (0.56*s) y) := by
    have hf := (h.phi.mono (show _ ≤ 0.56*s by xpay hs [])).hol
    refine .of_hol (p := 0.561*s)
      (.sub .id ((hf.sub (.const _)).mul (.const _))) (fun p hp => ?_) (by xpay hs [])
    rw [show F p - y = ((t - b.Φ y) - (b.Φ p - b.Φ y - (p-y)*L)) * L⁻¹ by
      unfold F; field_simp; ring]
    have k : Price (0.564*s) (b.Φ p - b.Φ y - (p-y)*L) :=
      (linearize h.phi (mem_disc.mp hp).price (by xpay hs [])).mono (by xpay hs [])
    exact ((ht.sub k).mul lo.inv).mono (by xpay hs [])
  refine ⟨_, basin.mem, ?_⟩
  have e := basin.fixed
  change _ - _ = _ at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp (sub_eq_self.mp e)).resolve_right (inv_ne_zero ne))

/-! ## Four-point interpolation -/

section
omit [ArcTheory]

-- Low on a product of ≤ 4 factors.

theorem low_prod (t : Finset (Fin 4)) (hs : 0 ≤ s) {f : Fin 4 → K}
    (h : ∀ i ∈ t, Low s (f i)) : Low (4*s) (∏ i ∈ t, f i) := by
  have k : (t.card : ℝ) ≤ 4 := by
    exact_mod_cast (show t.card ≤ 4 by simpa using Finset.card_le_univ t)
  refine Low.mono ?_ (mul_le_mul_of_nonneg_right k hs)
  clear k
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.card_empty, Finset.prod_empty, Nat.cast_zero, zero_mul]
      exact ExactPrice.one.low
  | @insert i t hi ih =>
      rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_comm]
      exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj =>
        h j (Finset.mem_insert_of_mem hj))

theorem read_vec {n : ℕ} {M : KMat n n} {v : KV n} {p q r : ℝ}
    (hm : Price p M) (hd : Low q M.det) (hv : Price r (M *ᵥ v)) :
    Price (-q + (n-1:ℝ)*p + r) v := by
  have := (hm.matrix_invZ hd).mulVec hv
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.ne_zero),
    Matrix.one_mulVec, Fintype.card_fin] at this

theorem read_cubic (hs : 0 < s) {z c : Fin 4 → K}
    (hz : ∀ i, Price 0 (z i)) (sep : ∀ i j, i ≠ j → Low (0.011*s) (z i - z j))
    (hp : ∀ i, Price (1.98*s) (∑ j, z i ^ j.val * c j)) :
    Price (1.80*s) c := by
  have hm : Price 0 (Matrix.vandermonde z) := by
    intro i j
    rw [Matrix.vandermonde_apply]
    simpa using (hz i).pow j.val
  have hd : Low (4*(4*(0.011*s))) (Matrix.vandermonde z).det := by
    rw [Matrix.det_vandermonde]
    exact low_prod _ (by positivity) (fun i _ =>
      low_prod _ (by positivity) (fun j hj => sep j i (Finset.mem_Ioi.mp hj).ne'))
  have hv : Price (1.98*s) (Matrix.vandermonde z *ᵥ c) := by
    intro i
    simpa only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using hp i
  exact (read_vec hm hd hv).mono (by push_cast; xpay hs [])

end

-- Evaluate a cubic Taylor sum on the normalized increment.

theorem cubic_eval {v : K → K} (h : HolAt v y) {z m p : K} (e : p-y = z*m) :
    (∑ j ∈ Finset.range 4, (j.factorial : K)⁻¹ • iterZ j v y (fun _ => p-y)) =
    ∑ j : Fin 4, z ^ j.val *
      ((j.val.factorial : K)⁻¹ * (m ^ j.val * iterZ j.val v y (fun _ => 1))) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have eq := h.iterZ_dir_const_smul (z*m) (fun _ : Fin j.val => 1)
  simp only [smul_eq_mul, mul_one] at eq
  rw [e, eq, mul_pow, smul_eq_mul]
  ac_rfl

theorem cubic (hs : 0 < s) {v : K → K} (h : FairZ (0.02*s) y v)
    {p : Fin 4 → K} (hp : ∀ i, Price (0.56*s) (p i - y))
    (sep : ∀ i j, i ≠ j → Low (0.571*s) (p i - p j))
    (hv : ∀ i, Price (1.98*s) (v (p i))) (j : Fin 4) :
    Price (0.12*s) (iterZ j.val v y (fun _ => 1)) := by
  let m := mon (0.56*s)
  have hm : ExactPrice (0.56*s) m := .mon _
  let z (i) := (p i - y) / m
  have hz (i) : Price 0 (z i) := ((hp i).div hm.low).mono (sub_self _).ge
  have sepz i j (ne : i ≠ j) : Low (0.011*s) (z i - z j) := by
    unfold z
    rw [← sub_div, sub_sub_sub_cancel_right]
    exact ((sep i j ne).div hm.price hm.ne_zero).mono (by xpay hs [])
  let c (j : Fin 4) := (j.val.factorial : K)⁻¹ * (m ^ j.val * iterZ j.val v y (fun _ => 1))
  have eval (i) : Price (1.98*s) (∑ j : Fin 4, z i ^ j.val * c j) := by
    unfold c
    rw [← cubic_eval h.holAt (div_mul_cancel₀ (p i - y) hm.ne_zero).symm]
    have rem := h.hol.price_taylor_disc h.bound ((hp i).high (by xpay hs [])) (hp i) 4
    simpa only [sub_sub_cancel] using
      (hv i).sub (rem.mono (by push_cast; xpay hs []))
  have hc := (read_cubic hs hz sepz eval).apply j
  have low : Low (3*(0.56*s)) (m ^ j.val) := by
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    exact (hm.low.pow j.val).mono (mul_le_mul_of_nonneg_right hj (by positivity))
  have k := ((Price.natCast j.val.factorial).mul hc).div low
  have ne : (j.val.factorial : K) ≠ 0 := by exact_mod_cast j.val.factorial_ne_zero
  unfold c at k
  rw [mul_inv_cancel_left₀ ne, mul_div_cancel_left₀ _ low.ne_zero] at k
  exact k.mono (by xpay hs [])

theorem cubic_diff (hs : 0 < s) {v : K → K} (h : FairZ (0.02*s) y v)
    {p : Fin 4 → K} (hp : ∀ i, Price (0.56*s) (p i - y))
    (sep : ∀ i j, i ≠ j → Low (0.571*s) (p i - p j))
    (hv : ∀ i, Price (1.98*s) (v (p i) - v (p 0))) (j : Fin 3) :
    Price (0.12*s) (iterZ (j.val+1) v y (fun _ => 1)) := by
  have c := h.bound _ ((hp 0).high (by xpay hs []))
  have := cubic hs (h.sub (.const h.nonneg c)) hp sep hv j.succ
  rwa [Fin.val_succ, h.holAt.iterZ_sub (.const _), iterZ_const_succ, sub_zero] at this

/-! ## Recovering a collinearity -/

omit [ArcTheory] in
theorem low_int {x : K} (hx : IntK x) (hne : x ≠ 0) : Low 0 x := by
  apply ExactPrice.one.low.of_abs_le
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [abs_of_neg h] using IntK.zero.add_one_le hx.neg (neg_pos.mpr h)
  · simpa [abs_of_pos h] using IntK.zero.add_one_le hx h

omit [ArcTheory] in
theorem zero_int {x : K} (hx : IntK x) (h : High 0 x) : x = 0 :=
  by_contra fun g => low_int hx g h

omit [ArcTheory] in
theorem strip {x z : K} (hx : Low w x) (hz : Price s (x*z)) :
    Price (s-w) z := by
  simpa only [mul_div_cancel_left₀ _ hx.ne_zero] using hz.div hx

-- The scaled value differences are close to integers, and the integer
-- at i=1 is zero. This controls the slope; so all the integers are zero.

theorem collapse (hs : 0 < s) {v : K → K} (h : FairZ (0.02*s) y v)
    {p : Fin 4 → K} (hp : ∀ i, Price (0.56*s) (p i - y))
    (sep : ∀ i j, i ≠ j → Low (0.571*s) (p i - p j))
    {Q : K} (hQ : ExactPrice (-s) Q) {N : Fin 4 → K}
    (hN : ∀ i, IntK (N i)) (one : N 1 = 0)
    (close : ∀ i, Price (0.98*s) (Q*(v (p i) - v (p 0)) - N i))
    (i) : Price (1.98*s) (v (p i) - v (p 0)) := by
  have at_zero j (hz : N j = 0) : Price (1.98*s) (v (p j) - v (p 0)) := by
    have k := close j
    rw [hz, sub_zero] at k
    exact (strip hQ.low k).mono (by xpay hs [])
  have gap (j) : Price (0.56*s) (p j - p 0) := (hp j).sub_trans (hp 0).sub_symm
  have mem j : p j ∈ disc (0.02*s) y := (hp j).high (by xpay hs [])
  have rem j : Price (1.06*s) (v (p j) - v (p 0) - (p j - p 0) * difZ v y 1) := by
    have := h.hol.price_secant_disc h.bound (mem 0) (mem j) le_rfl (hp 0) (gap j)
    rw [h.holAt.difZ_eq_smul, smul_eq_mul] at this
    exact this.mono (by xpay hs [])
  have slope : Price (0.489*s) (difZ v y 1) := by
    refine (strip (s := 1.06*s) (sep 1 0 (by decide)) ?_).mono (by xpay hs [])
    dprice hs [rem 1, at_zero 1 one]
  apply at_zero
  apply zero_int (hN i)
  dprice hs [slope, gap i, rem i, hQ, close i]

/-! ## Using rank -/

-- Any cheap linear combination, almost constant on the four points,
-- has tiny coefficients.

theorem detect (hs : 0 < s) (h : Seat b y (0.000001*s))
    {p : Fin 4 → K} (hp : ∀ i, Price (0.56*s) (p i - y))
    (sep : ∀ i j, i ≠ j → Low (0.571*s) (p i - p j))
    {C A B : K}
    (fair : FairZ (0.02*s) y (fun x => C • b.Φ x + A • b.τ x + B • b.Ω x))
    (tiny : ∀ i, Price (1.98*s)
      ((C • b.Φ (p i) + A • b.τ (p i) + B • b.Ω (p i)) -
       (C • b.Φ (p 0) + A • b.τ (p 0) + B • b.Ω (p 0)))) :
    High 0 A ∧ High 0 B := by
  have hc := (HolAt.const C).smul h.phi.holAt
  have ha := (HolAt.const A).smul h.tau.holAt
  have hb := (HolAt.const B).smul h.omega.holAt
  have prod : Price (0.12*s) (mat b.Φ b.τ b.Ω y *ᵥ ![C, A, B]) := by
    intro i
    have k := cubic_diff hs fair hp sep tiny i
    rw [(hc.add ha).iterZ_add hb, hc.iterZ_add ha,
      h.phi.holAt.iterZ_const_smul, h.tau.holAt.iterZ_const_smul,
      h.omega.holAt.iterZ_const_smul] at k
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm _ (![C, A, B] 0),
      mul_comm _ (![C, A, B] 1), mul_comm _ (![C, A, B] 2)]
    exact k
  have ok : High 0 ![C, A, B] :=
    (read_vec h.mat_fair.price h.det_low prod).high (by push_cast; xpay hs [])
  exact ⟨ok.apply 1, ok.apply 2⟩

/-! ## Four points with the same bad charges are impossible -/

-- Combine two near-integrality estimates after subtracting at p₀.

omit [ArcTheory] in
theorem combine (hs : 0 < s)
    {Q D C a c u v f g h k m n J H : K}
    -- (f, g, h) at point i; (k, m, n) at 0. J, H index/height differences.
    (eQ : ExactPrice (-s) Q)
    (hC : Price (-0.019*s) C)
    (hu : Price (-0.006*s) u)
    (e : Q*C*D = -v)
    (hf : Price (3*s) (f-k - J*D))
    (hg : Price (0.99*s) (Q*(a*g+c*h) - Q*(a*m+c*n) - H)) :
    Price (0.98*s) (Q*((C*f + (u*a)*g + (u*c)*h) - (C*k + (u*a)*m + (u*c)*n)) -
      (u*H - v*J)) := by
  have p := ((eQ.price.mul hC).mul hf).mono (show 0.98*s ≤ _ by xpay hs [])
  have r := p.add ((hu.mul hg).mono (by xpay hs []))
  convert r using 1
  linear_combination J*e

/-- Four-point test.

Prices in units s. Doubled denominator Q costs s.
Pitch perturbations have price 0.56, grid targets for Φ
spaced at price 0.57. The integer index j can cost 0.006.
For the same pair of charges (a, c), there cannot be four
failures of the spacing test (four near-integral values). -/
theorem four (hs : 0 < s) (h : Seat b y (0.000001*s))
    {p : Fin 4 → K} (hp : ∀ i, Price (0.56*s) (p i - y))
    {T D Q : K} (eD : ExactPrice (0.57*s) D) (eQ : ExactPrice (-s) Q)
    {j : Fin 4 → K} (inj : Function.Injective j)
    (ij : ∀ i, IntK (j i)) (pj : ∀ i, Price (-0.006*s) (j i))
    (target : ∀ i, Price (3*s) (b.Φ (p i) - (T + j i * D)))
    {a c : K} (ia : IntK a) (ic : IntK c) (ne : a ≠ 0 ∨ c ≠ 0)
    (pa : Price (-0.002*s) a) (pc : Price (-0.002*s) c)
    {H : Fin 4 → K} (ih : ∀ i, IntK (H i))
    (bad : ∀ i, Price (0.99*s) (Q*(a*b.τ (p i)+c*b.Ω (p i)) - H i)) :
    False := by
  have gap (i k) : Price (3*s) (b.Φ (p i) - b.Φ (p k) - (j i - j k)*D) := by
    have := (target i).sub (target k)
    rwa [sub_sub_sub_comm, add_sub_add_left_eq_sub, ← sub_mul] at this
  have discMem i : p i ∈ disc (0.000001*s) y := (hp i).high (by xpay hs [])
  have sep i k (ne : i ≠ k) : Low (0.571*s) (p i - p k) := by
    have jp := low_int ((ij i).sub (ij k)) (sub_ne_zero.mpr (inj.ne ne))
    have lo : Low (0.57*s) (b.Φ (p i) - b.Φ (p k)) := by
      dprice hs [gap i k, jp, eD]
    intro hi
    exact lo (((h.phi.center (discMem k)).price_sub
      (hi.mono (by xpay hs [])) hi.price).high (by xpay hs []))
  let g (x) := a*b.τ x + c*b.Ω x
  have badDiff (i) : Price (0.99*s) (Q*g (p i) - Q*g (p 0) - (H i - H 0)) := by
    rw [sub_sub_sub_comm]
    exact (bad i).sub (bad 0)
  have height : Price (-0.445*s) (H 1 - H 0) := by
    have scale {z : K} (pz : Price (-0.002*s) z) {f : K → K}
        (hf : FairZ (0.000001*s) y f) : FairZ (0.0021*s) y (fun x => z * f x) :=
      ((FairZ.const (p := 0.002*s) (by positivity) (pz.mono (by xpay hs []))).mul hf).mono
        (by xpay hs [])
    have gf : FairZ (0.0021*s) y g := (scale pa h.tau).add (scale pc h.omega)
    have diff i := gf.price_sub ((hp i).high (by xpay hs [])) (hp i)
    have d := badDiff 1
    rw [← mul_sub] at d
    dprice hs [d, (diff 1).sub_trans (diff 0).sub_symm, eQ]
  -- Eliminate H to rotate the τ, Ω charges by a Φ coefficient.
  let C := -(H 1 - H 0) / (Q * D)
  have pC : Price (-0.019*s) C := by
    unfold C; dprice hs [height, eQ, eD]
  have eC : Q*C*D = -(H 1 - H 0) := by
    rw [mul_comm Q, mul_assoc]
    exact div_mul_cancel₀ _ (eQ.mul eD).ne_zero
  let u := j 1 - j 0
  have iu : IntK u := (ij 1).sub (ij 0)
  have pu : Price (-0.006*s) u := (pj 1).sub (pj 0)
  let v (x) := C • b.Φ x + (u*a) • b.τ x + (u*c) • b.Ω x
  have fair : FairZ (0.02*s) y v := by
    have scale {f : K → K} (hf : FairZ (0.000001*s) y f) {z : K}
        (pz : Price (-0.019*s) z) : FairZ (0.02*s) y (fun x => z • f x) :=
      ((FairZ.const (p := 0.019*s) (by positivity) (pz.mono (by xpay hs []))).mul hf).mono
        (by xpay hs [])
    exact ((scale h.phi pC).add (scale h.tau (by dprice hs [pu, pa]))).add
      (scale h.omega (by dprice hs [pu, pc]))
  let N i := u*(H i-H 0) - (H 1-H 0)*(j i-j 0)
  have tiny := collapse hs fair hp sep eQ (N := N)
    (fun i => (iu.mul ((ih i).sub (ih 0))).sub
      (((ih 1).sub (ih 0)).mul ((ij i).sub (ij 0))))
    (sub_eq_zero.mpr (mul_comm _ _))
    (fun i => combine hs eQ pC pu eC (gap i 0) (badDiff i))
  obtain ⟨ha, hc⟩ := detect hs h hp sep fair tiny
  have nu : u ≠ 0 := sub_ne_zero.mpr (inj.ne (by decide))
  rcases ne with a'|c'
  · exact low_int (iu.mul ia) (mul_ne_zero nu a') ha
  · exact low_int (iu.mul ic) (mul_ne_zero nu c') hc

end

section

/-! ## Raw grid finder

The inputs are three frequency functions, a center pitch y,
a detuning t, a denominator scale L, and a tolerance ε.

* Round to a rational near φ(y) − t with dyadic denominator and
  odd numerator. Seek good arithmetic by changing the numerator in
  steps of order L^0.43, indexed by integers j.
* For each j try for a pitch with the new detuning target.
  Try to find a clear index: no small charge pair hits a resonance at
  the selected pitch. We do *not* have to screen out infeasible pitch
  choices in this test, thanks to the pitch subroutine (`Scan.pitch`).
* The number of indices forces collisions if none is clear.

This is a choice rule. It need not be computable or work on arbitrary
inputs.
-/

structure Dial where
  φ : ℝ → ℝ
  τ : ℝ → ℝ
  Ω : ℝ → ℝ
  y : ℝ
  t : ℝ
  L : ℝ
  ε : ℝ

namespace Dial

variable (r : Dial)

def dyadic (L : ℝ) : ℕ := Classical.epsilon (fun n => L ≤ 2^n ∧ (2:ℝ)^n ≤ 2*L)

def q : ℤ := 2 ^ dyadic r.L
def offset : ℤ := 2 * ⌊(r.q : ℝ) * (r.φ r.y - r.t) / 2⌋ + 1
def stride : ℤ := 2 * ⌊(r.L ^ (0.43:ℝ)) / 2⌋
def num (j : ℤ) : ℤ := r.offset + j*r.stride
def goal (j : ℤ) : ℝ := (r.num j : ℝ) / r.q + r.t
def pitch (j : ℤ) : ℝ :=
  Classical.epsilon (fun x =>
    |x-r.y| ≤ r.L ^ (-0.56:ℝ) ∧ |r.φ x - r.goal j| ≤ r.ε)

def h : ℤ := ⌊r.L ^ (0.002:ℝ)⌋

def Valid (j : ℤ) : Prop := 0 ≤ j ∧ j ≤ (2*r.h+1)^2*3
def Charge (a c : ℤ) : Prop :=
  |a| ≤ r.h ∧ |c| ≤ r.h ∧ (a ≠ 0 ∨ c ≠ 0)
def Hit (j a c H : ℤ) : Prop :=
  |2*r.q*(a*r.τ (r.pitch j) + c*r.Ω (r.pitch j)) - H| ≤ r.L ^ (-0.99:ℝ)

def Clear (j : ℤ) : Prop :=
  r.Valid j ∧ ¬ ∃ a c, r.Charge a c ∧ ∃ H, r.Hit j a c H

def slot : ℤ := Classical.epsilon r.Clear
def point : ℝ := r.pitch r.slot
def grid : Grid ℝ := ⟨r.num r.slot, r.q⟩

theorem clash (hh : 0 ≤ r.h) (failure : ¬ r.Clear r.slot) :
    ∃ (a c : ℤ) (j : Fin 4 → ℤ), r.Charge a c ∧ Function.Injective j ∧
      ∀ i, r.Valid (j i) ∧ ∃ H, r.Hit (j i) a c H := by
  let S := Finset.Icc 0 ((2*r.h+1)^2*3)
  let T := Finset.Icc (-r.h) r.h
  have hx : ∀ n ∈ S, ∃ u : ℤ × ℤ, r.Charge u.1 u.2 ∧ ∃ H, r.Hit n u.1 u.2 H := by
    intro n hn
    by_contra neg
    apply failure
    refine Classical.epsilon_spec (p := r.Clear) ⟨n, Finset.mem_Icc.mp hn, ?_⟩
    exact fun ⟨a, c, h⟩ => neg ⟨(a, c), h⟩
  choose! f hf using hx
  have into : ∀ n ∈ S, f n ∈ T ×ˢ T := by
    intro n hn
    have h := (hf n hn).1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp h.1),
      Finset.mem_Icc.mpr (abs_le.mp h.2.1)⟩
  have size : (T ×ˢ T).card * 3 < S.card := by
    have tc : (T.card : ℤ) = 2*r.h+1 := by unfold T; rw [Int.card_Icc]; omega
    rw [Finset.card_product, ← Int.ofNat_lt]
    unfold S
    rw [Int.card_Icc 0, Int.natCast_mul, Int.natCast_mul, tc, ← sq]
    omega
  obtain ⟨u, -, many⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to into size
  let F := S.filter fun n => f n = u
  let j (i : Fin 4) := F.orderEmbOfFin rfl (Fin.castLE many i)
  have ok i : r.Valid (j i) ∧ r.Charge u.1 u.2 ∧ ∃ H, r.Hit (j i) u.1 u.2 H := by
    have m : j i ∈ F := Finset.orderEmbOfFin_mem ..
    obtain ⟨m', e⟩ := Finset.mem_filter.mp m
    exact ⟨Finset.mem_Icc.mp m', e ▸ hf _ m'⟩
  exact ⟨_, _, j, (ok 0).2.1,
    (F.orderEmbOfFin rfl).injective.comp (Fin.castLE_injective many),
    fun i => ⟨(ok i).1, (ok i).2.2⟩⟩

theorem q_size (h : 1 ≤ r.L) : r.L ≤ r.q ∧ (r.q : ℝ) ≤ 2*r.L := by
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
  unfold q dyadic
  push_cast
  refine Classical.epsilon_spec (p := fun k : ℕ => r.L ≤ 2^k ∧ (2:ℝ)^k ≤ 2*r.L)
    ⟨n+1, hi.le, ?_⟩
  rw [pow_succ']
  gcongr

-- Reduce one Bézout coefficient modulo twice the denominator.

theorem bez (j : ℤ) :
    ∃ u v : ℤ, |u| ≤ 2*r.q ∧ r.num j * u + (2*r.q)*v = 1 := by
  have cp : IsCoprime (r.num j) (2*r.q) := by
    rw [q, ← pow_succ']
    apply IsCoprime.pow_right
    unfold num offset stride
    suffices ∀ a b : ℤ, IsCoprime (2*a+1+j*(2*b)) 2 by exact this _ _
    exact fun a b => ⟨1, -(a+j*b), by ring⟩
  have pos : 0 < 2*r.q := by unfold q; positivity
  obtain ⟨u, v, h⟩ := cp
  refine ⟨u%(2*r.q), v+r.num j*(u/(2*r.q)), ?_, ?_⟩
  · rw [abs_of_nonneg (Int.emod_nonneg u pos.ne')]
    exact (Int.emod_lt_of_pos u pos).le
  · linear_combination h + r.num j * Int.emod_add_mul_ediv u (2*r.q)

theorem h_error : |(r.h:ℝ) - r.L ^ (0.002:ℝ)| ≤ 2 := by
  unfold h
  generalize r.L ^ (0.002:ℝ) = z
  rw [abs_le]
  constructor <;> rarith [Int.floor_le z, Int.lt_floor_add_one z]

theorem offset_error : |(r.offset:ℝ) - (r.q:ℝ)*(r.φ r.y - r.t)| ≤ 2 := by
  unfold offset
  push_cast
  generalize (r.q:ℝ)*(r.φ r.y - r.t) = z
  rw [abs_le]
  constructor <;> rarith [Int.floor_le (z/2), Int.lt_floor_add_one (z/2)]

theorem stride_error : |(r.stride:ℝ) - r.L ^ (0.43:ℝ)| ≤ 2 := by
  unfold stride
  push_cast
  generalize r.L ^ (0.43:ℝ) = z
  rw [abs_le]
  constructor <;> rarith [Int.floor_le (z/2), Int.lt_floor_add_one (z/2)]

end Dial

variable [Zoom]

section
variable {x y z : Hy ℝ} {a b : K} {s : ℝ}

theorem read_le (hy : Reads b y) (py : Price s b) (h : Ev (|x| ≤ y)) :
    ∃ a : K, Reads a x ∧ Price s a := by
  have le : Ev (|x| ≤ |y|) := h.mono fun e => e.trans (le_abs_self _)
  have hx := (hy.moderate.of_bound (.of_abs_le le)).reads
  exact ⟨_, hx, py.of_abs_le (hx.abs.le hy.abs le)⟩

theorem read_close (hy : Reads a y) (hz : Reads b z) (pz : Price s b)
    (h : Ev (|x - y| ≤ z)) : ∃ c, Reads c x ∧ Price s (c-a) := by
  obtain ⟨d, rd, pd⟩ := read_le hz pz h
  exact ⟨d+a, by simpa only [sub_add_cancel] using rd.add hy, by simpa using pd⟩

theorem tiny_ev (hx : Reads a x) (hy : Reads b y) (px : High s a)
    (ly : Low s b) (pos : 0 < b) : Ev (|x| ≤ y) :=
  (hx.abs.ev_lt hy ((px.abs_lt ly).trans_eq (abs_of_pos pos))).mono le_of_lt

theorem int_nonzero {i : Hy ℤ} (h : Reads a (↑i)) : a ≠ 0 ↔ Ev (i ≠ 0) := by
  simpa only [ev_not, ne_eq, Int.cast_zero] using not_congr (h.eq_int_iff (.intCast 0))

theorem two : Reads (2 : K) 2 := .ofNat _
end

/-! ## Reading the grid scan

`Cal` sets up a grid search. Parameter f prices ε;
s prices 1/L; we can read the functions in a disc about y.
Once calibrated:

* Preliminary readings (including rounded quantities): `Cal.scan`.
* For any (hyper)integer in range, the pitch is feasible: `Scan.pitch`.
* A clash is impossible by `four`: `Scan.clear`.
* Clearance gives `Scan.fast`; see `Cal.find` for final estimates.
-/

structure Cal (b : Spine K) (y t : K) (s f : ℝ) (r : Hy Dial) : Prop where
  pos : 0 < s
  big : 3*s ≤ f
  seat : Seat b y (0.000001*s)
  ry : Reads y r.y
  rt : Reads t r.t
  pow (a : ℝ) : Reads (mon (-a*s)) (r.L ^ a)
  re : Reads (mon f) r.ε
  phi : ModelsOn b.Φ r.φ (disc (0.000001*s) y)
  tau : ModelsOn b.τ r.τ (disc (0.000001*s) y)
  omega : ModelsOn b.Ω r.Ω (disc (0.000001*s) y)

-- Fixed readings for the scan; obtained before looking for a good slot.

structure Scan (b : Spine K) (y t : K) (s f : ℝ) (r : Hy Dial) (q h o u : K) : Prop
    extends Cal b y t s f r where
  rq : Reads q (↑r.q)
  rh : Reads h (↑r.h)
  ro : Reads o (↑r.offset)
  ru : Reads u (↑r.stride)
  pq : ExactPrice (-s) q
  qpos : 0 < q
  ph : ExactPrice (-0.002*s) h
  hpos : 0 < h
  po : Price 0 (o - q*(b.Φ y - t))
  pu : ExactPrice (-0.43*s) u

variable {b : Spine K} {y t : K} {s f : ℝ} {r : Hy Dial}

theorem Cal.scan (c : Cal b y t s f r) :
    ∃ q h o u, Scan b y t s f r q h o u := by
  have hs := c.pos
  have p2 : Price 0 (2 : K) := by dprice []
  have rl : Reads (mon (-s)) r.L := by simpa using c.pow 1
  have big := Reads.one.ev_lt rl (by rw [← mon_zero]; exact mon_strictAnti (by xpay hs []))
  obtain ⟨q, rq, pq⟩ := read_le (x := ↑r.q) (two.mul rl)
    (show Price (-s) _ by dprice hs []) (big.mono (by
      intro _ lt
      obtain ⟨lo, hi⟩ := r.q_size lt.le
      rwa [abs_of_pos ((one_pos.trans lt).trans_le lo)]))
  have qlo := rl.le rq (big.mono fun lt => (r.q_size lt.le).1)
  have qpos := (mon_pos _).trans_le qlo
  have qlow := (ExactPrice.mon _).low.of_abs_le
    ((abs_of_pos (mon_pos _)).trans_le (qlo.trans (le_abs_self _)))
  obtain ⟨h, rh, ph⟩ := read_close (c.pow 0.002) two p2 (.of_forall r.h_error)
  have eh : ExactPrice (-0.002*s) h := by dprice hs [ph]
  have hnn := rh.nonneg (big.mono fun lt => by
    have := one_pos.trans lt
    unfold Dial.h
    positivity)
  obtain ⟨o, ro, po⟩ := read_close (x := ↑r.offset)
    (rq.mul ((c.phi.reads mem_disc_self c.ry).sub c.rt)) two p2 (.of_forall r.offset_error)
  obtain ⟨u, ru, pu⟩ := read_close (c.pow 0.43) two p2 (.of_forall r.stride_error)
  exact ⟨_, _, _, _, c, rq, rh, ro, ru, ⟨pq, qlow⟩, qpos, eh, hnn.lt_of_ne (Ne.symm eh.ne_zero),
    po, by dprice hs [pu]⟩

namespace Scan

variable {q h o u : K} (c : Scan b y t s f r q h o u)
include c

theorem num {j : Hy ℤ} {k : K} (rj : Reads k (↑j)) :
    Reads (o+k*u) (↑(r.num j)) := by
  simpa only [Dial.num, Int.cast_add, Int.cast_mul] using c.ro.add (rj.mul c.ru)

theorem index {j : Hy ℤ} (hj : Ev (r.Valid j)) :
    ∃ k : K, Reads k (↑j) ∧ Price (-0.006*s) k := by
  have hs := c.pos
  refine read_le ((((two.mul c.rh).add .one).pow 2).mul (show Reads (3 : K) 3 from .ofNat _)) ?_
    (hj.mono fun e => ?_)
  · dprice hs [c.ph]
  · exact_mod_cast (abs_of_nonneg e.1).trans_le e.2

theorem pitch [ArcTheory] {j : Hy ℤ} {k : K} (rk : Reads k (↑j)) (pk : Price (-0.006*s) k) :
    ∃ p : K, Reads p (r.pitch j) ∧ Price (0.56*s) (p-y) ∧
      Price f (b.Φ p - ((o+k*u)/q + t)) := by
  have hs := c.pos
  have nq := c.pq.ne_zero
  have rtg : Reads ((o+k*u)/q + t) (r.goal j) := ((c.num rk).div c.rq nq).add c.rt
  have rad : Reads (mon (0.56*s)) (r.L ^ (-0.56:ℝ)) := by
    simpa only [neg_neg] using c.pow (-0.56)
  -- First get a feasible point using exact inversion.
  have close : Price (0.564*s) ((o+k*u)/q + t - b.Φ y) := by
    rw [show (o+k*u)/q + t - b.Φ y = (o-q*(b.Φ y-t) + k*u)/q by field_simp; ring]
    dprice hs [pk, c.po, c.pq, c.pu]
  obtain ⟨x, px, ex⟩ := c.seat.hit hs close
  have fx := c.phi.reads (px.mono (by xpay hs [])) (.rep x)
  have fit := tiny_ev ((Reads.rep x).sub c.ry) rad px (ExactPrice.mon _).low (mon_pos _)
  have solves := tiny_ev (fx.sub rtg) c.re (by rw [ex, sub_self]; exact .zero)
    (ExactPrice.mon _).low (mon_pos _)
  have ok : Ev (|r.pitch j - r.y| ≤ r.L ^ (-0.56:ℝ) ∧ |r.φ (r.pitch j)-r.goal j| ≤ r.ε) :=
    (fit.and solves).mono fun e =>
      Classical.epsilon_spec (p := fun p =>
        |p-r.y| ≤ r.L ^ (-0.56:ℝ) ∧ |r.φ p-r.goal j| ≤ r.ε) ⟨_, e⟩
  -- Read back at the pitch chosen by the finder.
  obtain ⟨p, rp, pp⟩ := read_close c.ry rad (.mon _) (ok.mono fun e => e.1)
  have fp := c.phi.reads (pp.high (by xpay hs [])) rp
  exact ⟨p, rp, pp, .of_mon ((fp.sub rtg).abs.le c.re (ok.mono fun e => e.2))⟩

theorem twice : ExactPrice (-s) (2*q) := by dprice c.pos [c.pq]

theorem gap_size : Reads (mon (0.99*s)) (r.L ^ (-0.99:ℝ)) := by
  simpa only [neg_neg] using c.pow (-0.99)

theorem clear [ArcTheory] : Ev (r.Clear r.slot) := by
  have hs := c.pos
  by_contra fail
  obtain ⟨a, f1⟩ := ev_exists.mp
    (((c.rh.ev_pos c.hpos).and (ev_not.mpr fail)).mono fun e =>
      r.clash (by exact_mod_cast e.1.le) e.2)
  obtain ⟨d, f2⟩ := ev_exists.mp f1
  obtain ⟨j, col⟩ := ev_exists.mp f2
  -- Read all four.
  obtain ⟨A, rA, pA⟩ := read_le (x := ↑a) c.rh c.ph.price
    (col.mono fun e => by exact_mod_cast e.1.1)
  obtain ⟨D, rD, pD⟩ := read_le (x := ↑d) c.rh c.ph.price
    (col.mono fun e => by exact_mod_cast e.1.2.1)
  have ne : A ≠ 0 ∨ D ≠ 0 := by
    rw [int_nonzero rA, int_nonzero rD, ← ev_or]
    exact col.mono fun e => e.1.2.2
  choose k rk pk using fun i => c.index (col.mono fun e => (e.2.2 i).1)
  have inj : Function.Injective k := by
    intro i l eq
    have ev := ((rk i).eq_int_iff (rk l)).mp eq
    exact ((col.and ev).mono fun e => e.1.2.1 e.2).exists.choose_spec
  choose p rp pp goal using fun i => c.pitch (rk i) (pk i)
  have hit i : ∃ H, IntK H ∧ Price (0.99*s) (2*q*(A*b.τ (p i)+D*b.Ω (p i))-H) := by
    obtain ⟨m, ev⟩ := ev_exists.mp (col.mono fun e => (e.2.2 i).2)
    have mem : p i ∈ disc (0.000001*s) y := (pp i).high (by xpay hs [])
    have reading := (two.mul c.rq).mul
      ((rA.mul (c.tau.reads mem (rp i))).add (rD.mul (c.omega.reads mem (rp i))))
    obtain ⟨H, rH, gH⟩ := read_close (x := ↑m) reading c.gap_size (.mon _)
      (ev.mono fun e => (abs_sub_comm ..).trans_le e)
    exact ⟨_, ⟨_, rH⟩, gH.sub_symm⟩
  choose H ih bad using hit
  have stride : ExactPrice (0.57*s) (u/q) := by dprice hs [c.pu, c.pq]
  refine four (T := o/q+t) hs c.seat pp stride c.twice inj
    (fun i => ⟨_, rk i⟩) pk ?_ ⟨_, rA⟩ ⟨_, rD⟩ ne pA pD ih bad
  intro i
  rw [show o/q+t+k i*(u/q) = (o+k i*u)/q+t by ring]
  exact (goal i).mono c.big

-- Bézout with moderate coefficients.

theorem bez {j : Hy ℤ} {z : K} (rz : Reads z (↑(r.num j))) :
    ∃ v w, IntK v ∧ IntK w ∧ z*v + (2*q)*w = 1 := by
  obtain ⟨a, ha⟩ := ev_exists.mp (.of_forall (r.bez j))
  obtain ⟨d, eq⟩ := ev_exists.mp ha
  have rq := two.mul c.rq
  have nq := c.twice.ne_zero
  obtain ⟨v, rv, _⟩ := read_le (x := ↑a) rq c.twice.price
    (eq.mono fun e => by exact_mod_cast e.1)
  refine ⟨v, (1-z*v)/(2*q), ⟨_, rv⟩, ⟨d, ?_⟩, by rw [mul_div_cancel₀ _ nq, add_sub_cancel]⟩
  refine ((Reads.one.sub (rz.mul rv)).div rq nq).congr (eq.mono fun e => ?_)
  have pos : 0 < 2*(r.q:ℝ) := by unfold Dial.q; push_cast; positivity
  have be : (r.num j:ℝ)*a + 2*r.q*d = 1 := by exact_mod_cast e.2
  rw [div_eq_iff pos.ne', mul_comm (d:ℝ)]
  exact sub_eq_of_eq_add' be.symm

theorem small {A : K} {a : Hy ℤ} (ra : Reads A (↑a)) (pa : Price (-s/1000) A) :
    Ev (|a| ≤ r.h) :=
  (tiny_ev ra c.rh (pa.high (by xpay c.pos [])) c.ph.low c.hpos).mono fun e =>
    by exact_mod_cast e

-- Raw clearance implies a symbolic grid gap.

theorem fast {j : Hy ℤ} (clear : Ev (r.Clear j))
    {τ Ω : K} (rt : Reads τ (r.τ (r.pitch j))) (ro : Reads Ω (r.Ω (r.pitch j)))
    {A D J : K} (ia : IntK A) (id : IntK D) (ij : IntK J)
    (ne : A ≠ 0 ∨ D ≠ 0) (pa : Price (-s/1000) A) (pd : Price (-s/1000) D) :
    Low (2*s) (τ*A + Ω*D + J/(2*q)) := by
  intro high
  have near : High (0.99*s) (2*q*(A*τ+D*Ω) - -J) := by
    have k := c.twice.price.mul_high high
    rw [mul_add, mul_div_cancel₀ _ c.twice.ne_zero, mul_comm τ, mul_comm Ω] at k
    rw [sub_neg_eq_add]
    exact k.mono (by xpay c.pos [])
  obtain ⟨a, ra⟩ := ia
  obtain ⟨d, rd⟩ := id
  obtain ⟨m, rm⟩ := ij.neg
  rw [int_nonzero ra, int_nonzero rd, ← ev_or] at ne
  have hit : Ev (r.Hit j a d m) := tiny_ev
    (((two.mul c.rq).mul ((ra.mul rt).add (rd.mul ro))).sub rm)
    c.gap_size near (ExactPrice.mon _).low (mon_pos _)
  have charge : Ev (r.Charge a d) := (c.small ra pa).and ((c.small rd pd).and ne)
  exact (((charge.and hit).and clear).mono fun e =>
    e.2.2 ⟨_, _, e.1.1, _, e.1.2⟩).exists.choose_spec

end Scan

theorem Cal.find [ArcTheory] (c : Cal b y t s f r) :
    ∃ (p : K) (g : Grid K), Reads p r.point ∧ g.Link r.grid ∧
      Price (0.56*s) (p-y) ∧ g.Gap (b.τ p) (b.Ω p) s ∧ Price f (g.dx (b.Φ p) - t) := by
  obtain ⟨q, h, o, u, k⟩ := c.scan
  have clear := k.clear
  obtain ⟨n, rn, pn⟩ := k.index (clear.mono fun e => e.1)
  obtain ⟨p, rp, pp, goal⟩ := k.pitch rn pn
  have rz := k.num rn
  refine ⟨p, ⟨_, q⟩, rp, ⟨rz, k.rq⟩, pp, ?_, ?_⟩
  · have mem : p ∈ disc (0.000001*s) y := pp.high (by xpay c.pos [])
    exact ⟨c.pos, ⟨_, rz⟩, ⟨_, k.rq⟩, k.qpos, k.pq, k.bez rz,
      k.fast clear (c.tau.reads mem rp) (c.omega.reads mem rp)⟩
  · rw [Grid.dx, sub_sub]
    exact goal

end

/-! ## Picking the station -/

open Spot

section

variable [Zoom]

theorem pos_low {w : ℝ} {z : K} (h : Pos w z) : Low w z := by
  simpa only [inv_inv, neg_neg] using h.inv.inv (inv_ne_zero h.pos.ne')

-- We can work in a disc about a quiet point.

theorem Ready.room {b : Spine K} {w : ℝ} (h : Ready b w)
    {y : K} (hy : b.Quiet y) : disc w y ⊆ b.pitches := by
  intro p hp
  unfold Spine.Quiet at hy
  have gap := (mem_disc.mp hp).abs_lt (pos_low h.quiet)
  rw [abs_of_pos h.quiet.pos] at gap
  exact (abs_sub_le p y b.p₀).trans_lt
    (by linarith only [hy, gap, h.quiet.pos, h.quiet_small, h.near_small])

theorem read_power (f g h : ℝ) (eq : -h = f*g) :
    Reads (mon h) (stepR (-f) ^ g) := by
  apply (Reads.mon h).congr
  exact .of_forall (by
    intro
    rw [stepR, stepR, neg_neg, eq, Real.rpow_mul Zoom.big_pos.le])

theorem read_two_powers (f g a h : ℝ) (eq : -h = f*(g*a)) :
    Reads (mon h) ((stepR (-f)^g)^a) :=
  (read_power f (g*a) h eq).congr (.of_forall (Real.rpow_mul (stepR_pos _).le _ _))

end

variable [Request] [Design] [Forecast]

def first (r : Spine ℝ) (m : Menu) (X y : ℝ) : Dial :=
  ⟨r.Φ, r.τ, r.Ω, y, 0, X^(m.ratio * γ m * 0.0005), X^(-(m.ratio : ℝ))⟩

def second (r : Spine ℝ) (m : Menu) (X y : ℝ) : Dial :=
  ⟨r.Φ, r.τ, r.Ω, (first r m X y).point, X^(-(m.ratio * (β m * D₀ m)))/2,
    X^(m.ratio * ν m), X^(-(m.ratio : ℝ))⟩

def trim (X y p : ℝ) : ℝ := if |p-y| ≤ 1/(8*X) then p else y

def pick (r : Spine ℝ) (m : Menu) (X y : ℝ) : Spot ℝ :=
  ⟨trim X y (second r m X y).point, (second r m X y).grid, (first r m X y).grid⟩

theorem bound (r : Spine ℝ) (m : Menu) {X : ℝ} (y : ℝ) (hX : 1 < X) :
    |(pick r m X y).pJ - y| ≤ 1/(8*X) := by
  change |trim X y _ - y| ≤ _
  unfold trim
  split
  · assumption
  · rw [sub_self, abs_zero]
    have := one_pos.trans hX
    positivity

abbrev F (m : Menu) (x : ℝ) : ℝ := x * m.ratio

section

variable [Zoom] {b : Spine K} {m : Menu} {x w : ℝ}

omit [Request] [Design] [Forecast] in
theorem trim_ok {p c : K} {z y : Hy ℝ} (hx : 0 < x)
    (rp : Reads p z) (rc : Reads c y) (d : High x (p-c)) :
    Reads p (trim (stepR (-x)) y z) := by
  have pos : 0 < 8*mon (-x) := mul_pos (by norm_num) (mon_pos _)
  have lo : Low x (1/(8*mon (-x))) := by dprice hx []
  have win := tiny_ev (rp.sub rc)
    (Reads.one.div ((Reads.ofNat 8).mul (.mon _)) pos.ne') d lo (one_div_pos.mpr pos)
  exact rp.congr (win.mono fun e => (ite_eq_left e).symm)

-- Main picking argument. Only three raw functions matter.

theorem picked [ArcTheory] (hx : 0 < x) (hw : w ≤ x/1000) (h : Ready b w)
    {c : K} (quiet : b.Quiet c) (rank : Rank b c w)
    {r : Hy (Spine ℝ)} {y : Hy ℝ} (ry : Reads c y)
    (phi : ModelsOn b.Φ r.Φ b.pitches)
    (tau : ModelsOn b.τ r.τ b.pitches)
    (omega : ModelsOn b.Ω r.Ω b.pitches) (m : Menu) :
    ∃ z : Spot K, z.Link (pick r m (stepR (-x)) y) ∧
      Cert b z m (F m x) ∧ High x (z.pJ-c) := by
  have room := (h.mono hw).room quiet
  have seat := (h.seat (room mem_disc_self) rank).mono hw
  have re := read_power x (-(m.ratio : ℝ)) (F m x) (by unfold F; ring)
  -- Find the E-grid.
  have dw : x/1000 ≤ 0.000001*(F m x * γ m * 0.0005) := by xpay hx []
  have here := (disc_anti dw).trans room
  have c1 : Cal b c 0 (F m x * γ m * 0.0005) (F m x) (first r m (stepR (-x)) y) :=
    ⟨by xpay hx [], by xpay hx [], seat.mono dw, ry, .zero,
      fun a => read_two_powers _ _ _ _ (by unfold F; ring), re,
      phi.mono here, tau.mono here, omega.mono here⟩
  obtain ⟨p, g, rp, rg, dp, eg, ep⟩ := c1.find
  rw [sub_zero] at ep
  have sp := seat.move (dp.high (by xpay hx []))
  -- Find the J-grid about p.
  have dw' : x/1000 ≤ 0.000001*(F m x * ν m) := by xpay hx []
  have near : p ∈ disc (x/1000) c := dp.high (by xpay hx [])
  have there := (disc_anti dw').trans ((disc_subset near).trans room)
  have c2 : Cal b p (mon (F m x * (β m * D₀ m))/2) (F m x * ν m) (F m x)
      (second r m (stepR (-x)) y) :=
    ⟨by xpay hx [], by xpay hx [], sp.mono dw', rp,
      (read_power _ _ _ (by unfold F; ring)).div two two_ne_zero,
      fun a => read_two_powers _ _ _ _ (by unfold F; ring), re,
      phi.mono there, tau.mono there, omega.mono there⟩
  obtain ⟨q, j, rq, rj, dq, gj, eq⟩ := c2.find
  -- Preserve E data at q.
  have qc : High x (q-c) :=
    (dq.high (by xpay hx [])).sub_trans (dp.high (by xpay hx []))
  have near' : q ∈ disc (x/1000) p := dq.high (by xpay hx [])
  refine ⟨⟨q, j, g⟩, ⟨trim_ok hx rq ry qc, rj, rg⟩, ?_, qc⟩
  refine ⟨gj, eq.high (by xpay hx []),
    eg.stable ((sp.tau.price_sub near' dq).high (by xpay hx []))
      ((sp.omega.price_sub near' dq).high (by xpay hx [])), ?_⟩
  exact ((sp.phi.price_sub near' dq).mono (by xpay hx [])).sub_trans (ep.mono (by xpay hx []))

/-! ## Using certificates -/

omit [Request] [Design] [Forecast] in
theorem margin {a b : K} (da : High w a) (db : Low w b) (pos : 0 < b) :
    |a| < b/4 := by
  have four : Price 0 (4 : K) := by dprice []
  have lo : Low w (b/4) := by
    simpa only [sub_zero] using db.div four (by norm_num)
  exact (da.abs_lt lo).trans_eq (abs_of_pos (by positivity))

variable {z : Spot K} {f : ℝ}

theorem Cert.jok (h : Cert b z m f) (inside : |z.pJ-b.p₀| < b.quiet/2) : z.JOK b m f := by
  obtain ⟨lo, hi⟩ := abs_lt.mp (margin h.j_detune (ExactPrice.mon _).low (mon_pos _))
  exact ⟨inside, h.j, by linarith only [lo], by linarith only [hi]⟩

theorem startup [ArcTheory] (m : Menu) (hx : 0 < x) (hw : w ≤ x/1000) (h : Ready b w)
    (rank : Rank b b.p₀ w) :
    ∃ z, Cert b z m (F m x) ∧ z.JOK b m (F m x) ∧ High x (z.pJ-b.p₀) := by
  have pos := h.quiet.pos
  have quiet : b.Quiet b.p₀ := by rwa [Spine.Quiet, sub_self, abs_zero]
  obtain ⟨phi, g1⟩ := h.phi.lifts
  obtain ⟨tau, g2⟩ := h.tau.lifts
  obtain ⟨omega, g3⟩ := h.omega.lifts
  let r : Hy (Spine ℝ) := { (default : Spine ℝ) with Φ := phi, τ := tau, Ω := omega }
  obtain ⟨z, _, cert, d⟩ := picked hx hw h quiet rank (r := r) (.rep _) g1 g2 g3 m
  refine ⟨z, cert, cert.jok ?_, d⟩
  exact (margin (d.mono (hw.trans (by xpay hx []))) (pos_low h.quiet) pos).trans
    (by linarith only [pos])

theorem stable {b' : Spine K} (hf : 0 < f) (h : Cert b z m f)
    (p : Price f (b'.Φ z.pJ - b.Φ z.pJ))
    (t : Price f (b'.τ z.pJ - b.τ z.pJ))
    (o : Price f (b'.Ω z.pJ - b.Ω z.pJ)) :
    Cert b' z m f := by
  refine ⟨h.j.stable (t.high (by xpay hf [])) (o.high (by xpay hf [])), ?_,
    h.e.stable (t.high (by xpay hf [])) (o.high (by xpay hf [])),
    (p.mono (by xpay hf [])).sub_trans h.e_detune⟩
  rw [Grid.dx, sub_sub]
  refine (p.high (by xpay hf [])).sub_trans ?_
  rw [← sub_sub]
  exact h.j_detune

end

section

variable [Zoom] {b : Ann K} {m : Menu} {x : ℝ}

-- Express prices for the emission window in terms of G = fγ.

abbrev G (m : Menu) (x : ℝ) := F m x * γ m

-- From depth to displacement.

theorem displace (hx : 0 < x) (h : Ready b.toSpine (x/1000))
    (ctr : |b.pdag-b.p₀| ≤ b.quiet/8)
    {p} (d : Price (G m x * 0.27495) (b.x p)) :
    Price (G m x * 0.27494) (p-b.pdag) ∧ |p-b.p₀| < b.quiet/2 := by
  have k := d.div (pos_low h.a)
  rw [Ann.x, mul_div_cancel_left₀ _ h.a.pos.ne'] at k
  have little := margin (k.high (by xpay hx [])) (pos_low h.quiet) h.quiet.pos
  exact ⟨k.mono (by xpay hx []), (abs_sub_le p b.pdag b.p₀).trans_lt
    (by linarith only [little, ctr, h.quiet.pos])⟩

theorem placement [ArcTheory] (hx : 0 < x) (h : Sound b.toSpine (x/1000))
    (ctr : |b.pdag-b.p₀| ≤ b.quiet/8)
    {z} (c : Cert b.toSpine z m (F m x))
    (d : Price (F m x) (b.x z.pJ - mon (F m x * Spot.w m))) :
    z.Placed b m (F m x) := by
  have dj : Price (F m x * Spot.w m) (b.x z.pJ) := by dprice hx [d]
  obtain ⟨pj, inJ⟩ := displace (m := m) hx h.toReady ctr (dj.mono (by xpay hx []))
  have jok := c.jok inJ
  have pos := mon_pos (F m x * Spot.w m)
  obtain ⟨lo, hi⟩ := abs_lt.mp (margin (d.high (by xpay hx [])) (ExactPrice.mon _).low pos)
  refine ⟨jok, by linarith only [lo, pos], by linarith only [hi, pos], ?_⟩
  have quiet := jok.quiet
  have seat := h.toReady.seat (h.toReady.room quiet mem_disc_self) (h.rank quiet)
  intro p lower upper
  have pp := (Price.mon _).of_le ((mon_pos _).le.trans lower) upper
  obtain ⟨pd, inP⟩ := displace hx h.toReady ctr pp
  have dp := pd.sub_trans pj.sub_symm
  have near : p ∈ disc (x/1000) z.pJ := dp.high (by xpay hx [])
  have depthLo := (ExactPrice.mon _).low.of_abs_le
    ((abs_of_pos (mon_pos _)).trans_le (lower.trans (le_abs_self _)))
  have pitchLo : Low (G m x * 0.27506) (p-z.pJ) := by
    have k := (depthLo.sub (dj.high (by xpay hx []))).div h.a.val h.a.pos.ne'
    rw [Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right,
      mul_div_cancel_left₀ _ h.a.pos.ne'] at k
    exact k.mono (by xpay hx [])
  refine ⟨inP,
    c.e.stable ((seat.tau.price_sub near dp).high (by xpay hx []))
      ((seat.omega.price_sub near dp).high (by xpay hx [])),
    ?_, ?_⟩
  · -- Linear drift beats both existing detuning and nonlinear remainder.
    have diffLo : Low (G m x * 0.27507) (b.Φ p - b.Φ z.pJ) := by
      dprice hx [pitchLo, seat.slope_low, linearize seat.phi dp (by xpay hx [])]
    have lo' := diffLo.add (c.e_detune.high (by xpay hx []))
    rw [Grid.dx, ← add_sub_assoc, sub_add_cancel] at lo'
    exact (lo'.mon_lt_abs (by xpay hx [])).le
  · exact (((seat.phi.price_sub near dp).high (by xpay hx [])).sub_trans
        (c.e_detune.high (by xpay hx []))).abs_lt_mon.le

end

/-! ## Assembly -/

@[instance_reducible]
public def provide [ArcTheory] : Theory where
  pick := pick
  bound := bound
  works m hx hw h l q k ry := by
    obtain ⟨z, link, cert, _⟩ := picked hx hw h q k ry l.Φ l.τ l.Ω m
    dsimp only
    rw [link.shadow_eq]
    exact ⟨link, cert⟩
  startup := startup
  stable := stable
  placed hx e hw h ctr c d := by
    subst_vars
    exact placement hx ⟨h.toReady.mono hw, fun q => Low.mono (h.rank q) hw⟩ ctr c d

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.Slope.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Slope
