module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Rotor.Rotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Spin around a glider : local algebra and asymptotics

Use Ell's vacuum calculus, including the tangent identity, to estimate:

* spin around the loop versus the plane integrand `B/A`, with the error
  exhibiting **two** small powers from vertical frame cancellation;
* spin curvature to leading order, the factor -1/9 coming from the fiber
  gram gradient and its pressure.

These are the local differential-geometric calculations underlying the
ADS `tglide` return-curve spin increment. We prove the integrated
increment for a strip in K, and deduce `Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Rotor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.KRing

section

open ZoomCalc Ell.Orbit Matrix
open scoped Matrix

variable [Zoom]

/-! ## Measuring the spin by bending -/

structure Edge (g : MetricField K) (x k y : Pt K) (o A B : K) : Prop where
  placed : Placed g x
  circular : Circular g x
  orient : o^2 = 1
  pos : 0 < A
  k2 : k 2 = 0
  k3 : k 3 = 1
  y2 : y 2 = 0
  y3 : y 3 = 0
  kk : pair (g x) k k = 0
  ky : pair (g x) k y = 0
  yy : pair (g x) y y = A^2
  bend_k :
    (∑ i, ∑ j, EE.Spot.christ g x 2 i j * k i * k j) = 0
  bend_y :
    2 * lapse (g x) *
      (∑ i, ∑ j, EE.Spot.christ g x 2 i j * k i * y j) = B

def side (m : Ten K) (y : Pt K) (o A : K) : KV 2 :=
  (-o / A) • component m y

def front (m : Ten K) (k : Pt K) : KV 2 :=
  (speed m)⁻¹ • component m k

private theorem pair_comm {H : BlockMat K} (h : H.IsSymm) (v w : KV 2) :
    v ⬝ᵥ H *ᵥ w = w ⬝ᵥ H *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

private theorem dot_split (v w : Pt K) :
    v ⬝ᵥ w = (v ∘ fib) ⬝ᵥ (w ∘ fib) + (v ∘ bas) ⬝ᵥ (w ∘ bas) :=
  Fin.sum_univ_add (a := 2) (b := 2) _

private theorem pair_split {m : Ten K} (sym : m.IsSymm)
    (det : (gram m).det < 0) (v w : Pt K) :
    pair m v w =
      component m v ⬝ᵥ gram m *ᵥ component m w +
        (v ∘ bas) ⬝ᵥ base m *ᵥ (w ∘ bas) := by
  have slide_mul : gram m * Ell.Orbit.slide m = mixed m := by
    rw [Ell.Orbit.slide, ← Matrix.mul_assoc, mul_nonsing_inv _ det.ne.isUnit, Matrix.one_mul]
  have slide_trans : (Ell.Orbit.slide m)ᵀ * gram m = (mixed m)ᵀ := by
    have gr : (gram m)ᵀ = gram m := (sym.submatrix _).eq
    rw [← slide_mul, transpose_mul, gr]
  have upper :
      (m *ᵥ w) ∘ fib = gram m *ᵥ component m w := by
    rw [component, mulVec_add, mulVec_mulVec, slide_mul]
    funext i
    exact dot_split _ _
  have lower :
      (m *ᵥ w) ∘ bas = (Ell.Orbit.slide m)ᵀ *ᵥ (gram m *ᵥ component m w) +
        base m *ᵥ (w ∘ bas) := by
    rw [mulVec_mulVec, slide_trans, component, base, mulVec_add, mulVec_mulVec, sub_mulVec]
    rw [add_add_sub_cancel]
    have bm : (mixed m)ᵀ = m.submatrix bas fib := by
      ext i j
      exact sym.apply _ _
    rw [bm]
    funext i
    exact dot_split _ _
  rw [pair, dot_split, upper, lower, dotProduct_add,
    dotProduct_mulVec (v ∘ bas), vecMul_transpose, ← add_assoc, ← add_dotProduct]
  rfl

private theorem dyad_inv_aux {m : BlockMat K} (sym : m.IsSymm)
    {f u : KV 2} (ff : f ⬝ᵥ m *ᵥ f = 1)
    (uf : u ⬝ᵥ m *ᵥ f = 0) (uu : u ⬝ᵥ m *ᵥ u = -1) :
    m⁻¹ = vecMulVec f f - vecMulVec u u := by
  let p : BlockMat K := Matrix.of fun i j => if j = 0 then f i else u i
  let q : BlockMat K := Matrix.of fun i => if i = 0 then f else -u
  have hp : p * q = vecMulVec f f - vecMulVec u u := by
    ext i j
    simp [mul_apply, p, q, Fin.sum_univ_two, vecMulVec, sub_eq_add_neg]
  have hq : (q * m) * p = 1 := by
    rw [Matrix.mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j
    · exact ff
    · exact (pair_comm sym ..).trans uf
    · change -u ⬝ᵥ m *ᵥ f = 0
      rw [neg_dotProduct, uf, neg_zero]
    · change -u ⬝ᵥ m *ᵥ u = 1
      rw [neg_dotProduct, uu, neg_neg]
  rw [← hp]
  apply inv_eq_left_inv
  rw [Matrix.mul_assoc]
  exact mul_eq_one_comm.mp hq

private theorem base_sym {m : Ten K} (sym : m.IsSymm) : (base m).IsSymm := by
  have gm : (gram m).IsSymm := sym.submatrix _
  apply (sym.submatrix _).sub
  rw [Ell.Orbit.slide, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    gm.inv.eq, Matrix.mul_assoc]

private theorem trace_dyad (f : KV 2) (h : BlockMat K) :
    trace (vecMulVec f f * h) = f ⬝ᵥ h *ᵥ f := by
  rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

namespace Edge

variable {g : MetricField K} {x k y : Pt K} {o A B : K} (h : Edge g x k y o A B)
include h

private theorem base_y : y ∘ bas = 0 := by
  funext i
  fin_cases i
  · exact h.y2
  · exact h.y3

theorem component_y : component (g x) y = y ∘ fib := by
  rw [component, h.base_y, mulVec_zero, add_zero]

private theorem base_k : k ∘ bas = Pi.single 1 1 := by
  funext i
  fin_cases i
  · exact h.k2
  · exact h.k3

variable [Cal.ZoomTheory]

theorem speed_pos : 0 < speed (g x) :=
  Cal.rt_pos h.placed.ss.ne'

private theorem normal_sym : (normalDerivative g x).IsSymm := by
  have m := h.placed.toIsMetricAt
  have he (i : Fin 2) : (Ell.Orbit.diff (gram ∘ g) x i).IsSymm :=
    (EE.Spot.dm_isSymm m.nice m.eventually_isSymm (bas i)).submatrix _
  rw [normalDerivative, Fin.sum_univ_two]
  exact ((he _).smul _).add ((he _).smul _)

/-- The vertical dyad and the fiber inverse in it. -/
theorem dyad :
    (gram (g x))⁻¹ =
      vecMulVec (side (g x) y o A) (side (g x) y o A) -
      vecMulVec (front (g x) k) (front (g x) k) := by
  have sym := h.placed.toIsMetricAt.isSymm
  apply dyad_inv_aux (m := gram (g x)) (sym.submatrix _)
  · rw [side, mulVec_smul, smul_dotProduct, dotProduct_smul]
    have e := h.yy
    rw [pair_split sym h.placed.gram_neg, h.base_y, zero_dotProduct, add_zero] at e
    rw [e]
    kring [h.pos.ne', h.orient]
  · rw [front, side, mulVec_smul, smul_dotProduct, dotProduct_smul]
    have e := h.ky
    rw [pair_split sym h.placed.gram_neg, h.base_y, mulVec_zero, dotProduct_zero, add_zero] at e
    rw [e, smul_zero, smul_zero]
  · rw [front, mulVec_smul, smul_dotProduct, dotProduct_smul]
    have e := h.kk
    have eq : speed (g x)^2 = base (g x) 1 1 :=
      (Cal.rt_sq _).trans (abs_of_pos h.placed.ss)
    rw [pair_split sym h.placed.gram_neg, h.base_k, single_dotProduct, one_mul,
      mulVec_single, MulOpposite.op_one, one_smul, col_apply, ← eq] at e
    kring +merge [e, h.speed_pos.ne']

variable [Ell.OrbitTheory]

private theorem spin_trace :
    spin g x 1 = -angle g x 1 + speed (g x) / 4 *
      trace ((gram (g x))⁻¹ * normalDerivative g x) := by
  rw [normalDerivative, Fin.sum_univ_two, Matrix.mul_add, trace_add,
    Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, spin,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
  have rr :
      Ell.Orbit.rotate (g x) (rate g x) 1 =
      measureB (g x) * ((base (g x))⁻¹ 0 0 * rate g x 0 +
        (base (g x))⁻¹ 0 1 * rate g x 1) := by
    unfold Ell.Orbit.rotate
    change _ * ((base (g x))⁻¹ *ᵥ rate g x) 0 = _
    rw [mulVec, dotProduct, Fin.sum_univ_two]
  rw [rr, h.placed.facts.rate_eq, h.placed.facts.rate_eq]
  unfold current normal lapse
  rw [(base_sym h.placed.toIsMetricAt.isSymm).inv.apply 0 1]
  kring +merge [h.speed_pos.ne']

/-- Exact mismatch as a quadratic form. -/
theorem error :
    let n := side (g x) y o A - front (g x) k;
    -(B / A) - 2 * o * spin g x 1 =
      -(o * speed (g x) / 2) * (n ⬝ᵥ normalDerivative g x *ᵥ n) := by
  have aa := h.placed.facts.tangent_eq h.circular k k h.k2 h.k2
  have bb := h.placed.facts.tangent_eq h.circular k y h.k2 h.y2
  rw [h.bend_k, h.k3] at aa
  rw [h.k3, h.y3] at bb
  have bb' := h.bend_y
  rw [_root_.mul_assoc, bb] at bb'
  dsimp only
  rw [h.spin_trace, h.dyad, Matrix.sub_mul, trace_sub, trace_dyad, trace_dyad,
    mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    pair_comm h.normal_sym (side _ _ _ _) (front _ _)]
  -- Substitute the dyad now that the side-side term cancels structurally.
  simp only [front, side, mulVec_smul, dotProduct_smul, smul_dotProduct]
  kring +merge [aa, bb', h.speed_pos.ne', h.orient]

end Edge

/-! ## Leading-order matrix arithmetic -/

structure Hazy (d : ℝ) (a b : K) : Prop where
  diff : Price d (a - b)
  left : Price 0 a
  right : Price 0 b

variable {d : ℝ}

namespace Hazy

variable {a b a' b' : K}

theorem same (h : Price 0 a) : Hazy d a a :=
  ⟨by rw [sub_self]; exact .zero, h, h⟩

theorem of_diff (hd : 0 < d) (h : Price d (a - b)) (hb : Price 0 b) :
    Hazy d a b :=
  ⟨h, by zprice [hd, h, hb], hb⟩

theorem add (h : Hazy d a b) (h' : Hazy d a' b') : Hazy d (a+a') (b+b') :=
  ⟨by rw [add_sub_add_comm]; exact h.diff.add h'.diff,
    h.left.add h'.left, h.right.add h'.right⟩

theorem neg (h : Hazy d a b) : Hazy d (-a) (-b) :=
  ⟨by rw [show -a - -b = -(a - b) by kring]; exact h.diff.neg, h.left.neg, h.right.neg⟩

theorem sub (h : Hazy d a b) (h' : Hazy d a' b') : Hazy d (a-a') (b-b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem mul (h : Hazy d a b) (h' : Hazy d a' b') : Hazy d (a*a') (b*b') := by
  constructor
  · rw [show a * a' - b * b' = (a-b)*a'+b*(a'-b') by kring]
    exact (by simpa only [add_zero] using h.diff.mul h'.left : Price d _).add
      (by simpa only [zero_add] using h.right.mul h'.diff)
  · simpa only [add_zero] using h.left.mul h'.left
  · simpa only [add_zero] using h.right.mul h'.right

theorem low (h : Hazy d a b) (hd : 0 < d) (hb : Low 0 b) : Low 0 a := by
  zprice [hd, hb, h.diff]

theorem inv (h : Hazy d a b) (hd : 0 < d) (hb : Low 0 b) : Hazy d a⁻¹ b⁻¹ := by
  have ha := h.low hd hb
  constructor
  · have e : a⁻¹ - b⁻¹ = -(a - b) / (a*b) := by kring [ha.ne_zero, hb.ne_zero]
    rw [e]
    zprice [ha, hb, h.diff]
  · zprice [ha]
  · zprice [hb]

theorem sqrt (h : Hazy d (a^2) (b^2)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : Low 0 b) :
    Hazy d a b := by
  constructor
  · have e : a^2 - b^2 = (a-b)*(a+b) := by kring
    have g : Price d ((a-b)*(a+b)) := e ▸ h.diff
    zprice +sign [g, ha, hb, hl]
  · zprice [h.left]
  · zprice [h.right]

theorem sum {ι : Type} [Fintype ι] {f g : ι → K} (h : ∀ i, Hazy d (f i) (g i)) :
    Hazy d (∑ i, f i) (∑ i, g i) where
  diff := by rw [← Finset.sum_sub_distrib]; exact Price.sum fun i _ => (h i).diff
  left := Price.sum fun i _ => (h i).left
  right := Price.sum fun i _ => (h i).right

end Hazy

def HazyM {n : ℕ} (d : ℝ) (m w : KMat n n) : Prop :=
  ∀ i j, Hazy d (m i j) (w i j)

namespace HazyM

section

variable {n : ℕ} {m w m' w' : KMat n n}

theorem left (h : HazyM d m w) : Price 0 m := fun i j => (h i j).left

theorem same (h : Price 0 m) : HazyM d m m := fun i j => .same (h.entry i j)

theorem of_diff (hd : 0 < d) (he : Price d (m - w)) (h : Price 0 w) :
    HazyM d m w :=
  fun i j => .of_diff hd (he.entry i j) (h.entry i j)

theorem sub (h : HazyM d m w) (h' : HazyM d m' w') :
    HazyM d (m - m') (w - w') :=
  fun i j => (h i j).sub (h' i j)

theorem mul (h : HazyM d m w) (h' : HazyM d m' w') : HazyM d (m*m') (w*w') :=
  fun i j => .sum fun k => (h i k).mul (h' k j)

theorem smul (h : HazyM d m w) {a b} (h' : Hazy d a b) :
    HazyM d (a • m) (b • w) :=
  fun i j => h'.mul (h i j)

theorem transpose (h : HazyM d m w) : HazyM d mᵀ wᵀ := fun _ _ => h _ _

theorem trace (h : HazyM d m w) : Hazy d m.trace w.trace := .sum fun i => h i i

end

variable {m w : KMat 2 2}

theorem det (h : HazyM d m w) : Hazy d m.det w.det := by
  rw [det_fin_two, det_fin_two]
  exact ((h ..).mul (h ..)).sub ((h ..).mul (h ..))

theorem inv (h : HazyM d m w) (hd : 0 < d) (hw : Low 0 w.det) : HazyM d m⁻¹ w⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  refine smul ?_ (h.det.inv hd hw)
  rw [adjugate_fin_two, adjugate_fin_two]
  intro i j
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  · exact h 0 0

end HazyM

private theorem eta_sq : keta 2 * keta 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [keta]

private theorem eta_det : (keta 2).det = -1 := by
  rw [det_fin_two]
  simp [keta]

/-! ## The local asymptotics

Inputs. Price `d` is the accuracy wanted; `ℓ` the belt length exponent;
`b` measures the large boost. In particular we get room from
`2*b ≥ ℓ+d` via the quadratic mismatch.
-/

structure Lock (g : MetricField K) (x k y : Pt K) (o A B : K)
    (D : KMat 2 2) (c L : K) (d ℓ b : ℝ) : Prop extends Edge g x k y o A B where
  vacuum : EE.Spot.ricci g x = 0
  circularity : ∀ᶠ z in Cal.hood x, Circular g z
  accuracy : 0 < d
  scale : ExactPrice ℓ L
  size : c^2 = 4 / 27
  pose : Price 0 D
  orientation : 0 ≤ -o * D.det
  area_low : Low 0 D.det
  gram0 : HazyM d (gram (g x)) (keta 2)
  mixed0 : HazyM d (mixed (g x)) 0
  base0 : HazyM d ((g x).submatrix bas bas) (Dᵀ * D)
  grad (i) : HazyM d (L⁻¹ • Ell.Orbit.diff (gram ∘ g) x i) ((c * D 0 i) • keta 2)
  boost : 0 < b
  room : ℓ + d ≤ 2 * b
  k_large (i) : 0 < k (fib i) ∧ Low (-b) (k (fib i))
  y_sign (i) : 0 ≤ -o * y (fib i)

namespace Lock

variable {g : MetricField K} {x k y : Pt K} {o A B : K}
  {D : KMat 2 2} {c L : K} {ℓ b : ℝ}
  (h : Lock g x k y o A B D c L d ℓ b)
include h

theorem inverse_gram : HazyM d (gram (g x))⁻¹ (keta 2) := by
  have e := h.gram0.inv h.accuracy (by rw [eta_det]; zprice [])
  rw [inv_eq_left_inv eta_sq] at e
  exact e

theorem slide0 : HazyM d (Ell.Orbit.slide (g x)) 0 := by
  have e := h.inverse_gram.mul h.mixed0
  rw [Matrix.mul_zero] at e
  exact e

theorem orbit_base : HazyM d (base (g x)) (Dᵀ * D) := by
  have e := h.base0.sub (h.mixed0.transpose.mul h.slide0)
  rw [Matrix.mul_zero, sub_zero] at e
  exact e

theorem inverse_base : HazyM d (base (g x))⁻¹ (Dᵀ * D)⁻¹ := by
  apply h.orbit_base.inv h.accuracy
  rw [det_mul, det_transpose]
  zprice [h.area_low]

theorem ss : ExactPrice 0 (base (g x) 1 1) := by
  refine ⟨(h.orbit_base 1 1).left, (h.orbit_base 1 1).low h.accuracy ?_⟩
  rw [mul_apply, Fin.sum_univ_two, transpose_apply, transpose_apply]
  have a := h.area_low
  rw [det_fin_two] at a
  zprice +sign [h.pose, a]

theorem velocity : ExactPrice 0 (speed (g x)) := by
  change ExactPrice 0 (K.sqrt |base (g x) 1 1|)
  zprice +sign [h.ss]

theorem flux (i) :
    HazyM d (L⁻¹ • current g x i) ((c * D 0 i) • (1 : KMat 2 2)) := by
  have e := h.inverse_gram.mul (h.grad i)
  rw [Matrix.mul_smul, Matrix.mul_smul, eta_sq] at e
  exact e

variable [Cal.ZoomTheory]

theorem measure : Hazy d (measureB (g x)) (-o * D.det) := by
  have a := h.placed.base_pos
  have pos : 0 < measureB (g x) := Cal.rt_pos a.ne'
  apply Hazy.sqrt _ pos.le h.orientation (by zprice [h.orient, h.area_low])
  rw [measureB, Cal.rt_sq, abs_of_pos a]
  rw [show (-o * D.det)^2 = (Dᵀ * D).det by
    rw [det_mul, det_transpose]
    kring [h.orient]]
  exact h.orbit_base.det

theorem normal_bound (i) : Price 0 (normal (g x) i) := by
  unfold normal lapse
  zprice [h.measure.left, h.velocity.low, h.inverse_base.left]

theorem normal_derivative_bound : Price ℓ (normalDerivative g x) := by
  unfold normalDerivative
  apply Price.sum
  intro i _
  zprice [h.normal_bound i, (h.grad i).left, h.scale]

theorem front_large (i) :
    0 < front (g x) k i ∧ Low (-b) (front (g x) k i) := by
  rw [front, Pi.smul_apply, smul_eq_mul, component, h.toEdge.base_k,
    Pi.add_apply, Function.comp_apply, mulVec_single, MulOpposite.op_one,
    one_smul, col_apply]
  zprice +sign [h.velocity, h.toEdge.speed_pos, h.slide0.left, h.boost,
    (h.k_large i).1, (h.k_large i).2]

theorem cancel :
    Price b (side (g x) y o A - front (g x) k) := by
  intro i
  have ps : 0 ≤ side (g x) y o A i := by
    rw [side, h.toEdge.component_y, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
    exact div_nonneg (h.y_sign i) h.pos.le
  have pe : Price 0 ((side (g x) y o A i - front (g x) k i) *
      (side (g x) y o A i + front (g x) k i)) := by
    have pp := (h.inverse_gram i i).left
    rw [h.toEdge.dyad, Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply] at pp
    rw [(by kring :
      (side (g x) y o A i - front (g x) k i) * (side (g x) y o A i + front (g x) k i) =
        side (g x) y o A i * side (g x) y o A i - front (g x) k i * front (g x) k i)]
    exact pp
  rw [Pi.sub_apply]
  zprice +sign [pe, ps, (h.front_large i).1, (h.front_large i).2]

variable [Ell.OrbitTheory]

/-- Plane integrand approximation per unit length squared. -/
theorem ring_bound :
    Price d ((-(B / A) - 2 * o * spin g x 1) / L^2) := by
  rw [h.toEdge.error]
  zprice [h.cancel, h.normal_derivative_bound, h.scale, h.orient, h.velocity, h.room]

theorem expansion (i) :
    Hazy d (L⁻¹ * rate g x i) (c * D 0 i) := by
  have e := ((h.flux i).trace).mul
    (.same (by zprice [] : Price 0 (2 : K)⁻¹))
  rw [trace_smul, trace_smul, trace_fin_two, trace_fin_two] at e
  rw [h.placed.facts.rate_eq]
  convert e using 1
  · rw [trace_fin_two]
    kring +merge
  · rw [one_apply_eq, one_apply_eq]
    kring +merge

theorem stress :
    HazyM d ((L^2)⁻¹ • pressure g x)
      ((-1 / 9 : K) • vecMulVec (D 0) (D 0)) := by
  intro i j
  have e := ((((h.flux i).mul (h.flux j)).trace).mul
    (.same (by zprice [] : Price 0 (8 : K)⁻¹))).sub
    ((h.expansion i).mul (h.expansion j))
  convert e using 1
  · rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
      pressure, Matrix.smul_apply, of_apply]
    kring +merge
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, trace_smul,
      trace_smul, trace_fin_two, one_apply_eq, one_apply_eq, Matrix.smul_apply, vecMulVec_apply]
    kring +merge [h.size]

theorem contraction :
    Hazy d ((L^2)⁻¹ * trace ((base (g x))⁻¹ * pressure g x)) (-1 / 9) := by
  have inv : D * ((Dᵀ * D)⁻¹ * Dᵀ) = 1 := by
    apply mul_eq_one_comm.mp
    rw [Matrix.mul_assoc]
    apply nonsing_inv_mul
    rw [det_mul, det_transpose]
    exact h.area_low.ne_zero.isUnit.mul h.area_low.ne_zero.isUnit
  have trace_n : trace ((Dᵀ * D)⁻¹ * vecMulVec (D 0) (D 0)) = 1 := by
    rw [trace_mul_comm, trace_dyad]
    exact congrArg (fun m => m 0 0) inv
  have e := (h.inverse_base.mul h.stress).trace
  rw [Matrix.mul_smul, trace_smul, Matrix.mul_smul, trace_smul,
    trace_n, smul_eq_mul, smul_eq_mul, mul_one] at e
  exact e

/-- Spin-curvature approximation. -/
theorem curl_bound :
    Price d (2 * o * curl (spin g) x / L^2 + 2/9 * D.det) := by
  have e := ((Hazy.same (by zprice [h.orient] : Price 0 (2 * o))).mul
    (h.measure.neg.mul h.contraction)).diff
  rw [(h.placed.facts.vacuum h.circularity h.vacuum).spin_eq]
  convert e using 1
  kring +merge [h.orient]

end Lock

/-! ## Passing to integrals -/

/-- Local certificate interface. -/
structure Signal (g : MetricField K) (x : Pt K) (o L ratio flux : K) (d : ℝ) : Prop where
  gramdet : ExactPrice 0 (gram (g x)).det
  basedet : ExactPrice 0 (base (g x)).det
  ss : ExactPrice 0 (base (g x) 1 1)
  ring_err : Price d ((-ratio - 2 * o * spin g x 1) / L^2)
  curl_err : Price d (2 * o * curl (spin g) x / L^2 + 2/9 * flux)

theorem Lock.signal [Ell.OrbitTheory] [Cal.ZoomTheory]
    {g x k y o A B D c L ℓ b} (h : Lock g x k y o A B D c L d ℓ b) :
    Signal g x o L (B / A) D.det d where
  gramdet := ⟨h.gram0.det.left, h.gram0.det.low h.accuracy (by rw [eta_det]; zprice [])⟩
  basedet := ⟨h.orbit_base.det.left, h.orbit_base.det.low h.accuracy
    (by rw [det_mul, det_transpose]; zprice [h.area_low])⟩
  ss := h.ss
  ring_err := h.ring_bound
  curl_err := h.curl_bound

def turn : K := 2 * K.pi

def deck : Pt K := Pi.single 3 turn

def backstrip (P : Set K) : Set (Pt K) := {x | x 2 ∈ P}

def cycleAvg (f : K → K) : K :=
  integralZ (boxZ 0 turn) f / turn

structure Strip (P : Set K) (w : ℝ) (g : MetricField K) (o L : K)
    (ratio flux : K → K → K) (d : ℝ) : Prop where
  span : ∀ p ∈ P, disc w p ⊆ P
  signal {x} : x 2 ∈ P → Signal g x o L (ratio (x 2) (x 3)) (flux (x 2) (x 3)) d
  adap : Glide.Adapted w (backstrip P) g
  periodic {x} : x 2 ∈ P → g (x + deck) = g x
  ratio_reg {p} : p ∈ P → LiftsOn (ratio p) Set.univ
  flux_reg : LiftsOn (Function.uncurry flux) (P ×ˢ Set.univ)

/-! ### Regularity: a periodic scalar circuit -/

def Girdle (P : Set K) (w : ℝ) : Prop :=
  ∀ x ∈ backstrip P, disc w x ⊆ backstrip P

structure Cog (P : Set K) (w : ℝ) (f : Pt K → K) : Prop extends
    Glide.Adapted w (backstrip P) f where
  periodic {x} : x ∈ backstrip P → f (x + deck) = f x

variable {P : Set K} {w : ℝ}

namespace Cog

variable {f g : Pt K → K}

theorem const (a : K) : Cog P w (fun _ => a) :=
  ⟨.const _, fun _ => rfl⟩

theorem add (a : Cog P w f) (b : Cog P w g) : Cog P w (fun x => f x + g x) :=
  ⟨a.toAdapted.add b.toAdapted, fun hx => by rw [a.periodic hx, b.periodic hx]⟩

theorem sub (a : Cog P w f) (b : Cog P w g) : Cog P w (fun x => f x - g x) :=
  ⟨a.toAdapted.sub b.toAdapted, fun hx => by rw [a.periodic hx, b.periodic hx]⟩

theorem mul (a : Cog P w f) (b : Cog P w g) : Cog P w (fun x => f x * g x) :=
  ⟨a.toAdapted.mul b.toAdapted, fun hx => by rw [a.periodic hx, b.periodic hx]⟩

theorem neg (a : Cog P w f) : Cog P w (fun x => -(f x)) :=
  ⟨a.toAdapted.neg, fun hx => by rw [a.periodic hx]⟩

theorem sum {F : Pt K → Fin 2 → K} (a : ∀ i, Cog P w (fun x => F x i)) :
    Cog P w (fun x => ∑ i, F x i) := by
  simp only [Fin.sum_univ_two]
  exact (a 0).add (a 1)

theorem inv [ArcTheory] (a : Cog P w f) (girth : Girdle P w)
    (h : ∀ x ∈ backstrip P, ExactPrice 0 (f x)) :
    Cog P w (fun x => (f x)⁻¹) where
  lifts := a.lifts.inv fun _ hx => (h _ hx).low.ne_zero
  hol _ hx := (a.hol _ hx).inv fun _ hy => h _ (girth _ hx hy)
  periodic hx := by rw [a.periodic hx]

theorem div [ArcTheory] (a : Cog P w f) (b : Cog P w g) (girth : Girdle P w)
    (h : ∀ x ∈ backstrip P, ExactPrice 0 (g x)) :
    Cog P w (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact a.mul (b.inv girth h)

theorem sqrt [ElemTheory] (a : Cog P w f) (girth : Girdle P w)
    (h : ∀ x ∈ backstrip P, ExactPrice 0 (f x)) :
    Cog P w (fun x => K.sqrt (f x)) where
  lifts := a.lifts.sqrt
  hol _ hx _ arc sub :=
    let center := h _ (girth _ hx (sub zero_mem_delta))
    (a.hol _ hx arc sub).sqrt center.low fun _ ht =>
      (h _ (girth _ hx (sub ht))).price.sub center.price
  periodic hx := by rw [a.periodic hx]

theorem rt [ElemTheory] (a : Cog P w f) (girth : Girdle P w)
    (h : ∀ x ∈ backstrip P, ExactPrice 0 (f x)) :
    Cog P w (fun x => Cal.rt (f x)) := by
  change Cog P w (fun x => K.sqrt |f x|)
  apply sqrt _ girth (fun x hx => by zprice [h x hx])
  simp only [← K.sqrt_sq_eq_abs, pow_two]
  exact (a.mul a).sqrt girth (fun x hx => by zprice [h x hx])

open Cal in
theorem diff [ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    (a : Cog P w f) (girth : Girdle P w) (i) :
    Cog P w (Cal.D i f) where
  toAdapted :=
    a.toAdapted.difZ_along (.const (Pi.single i 1)) ⟨w, girth⟩
  periodic {x} hx := by
    have hd : (x + deck) ∈ backstrip P := by
      show x 2 + 0 ∈ P
      rw [add_zero]
      exact hx
    have eq : f =ᶠ[hood x] (fun y => f (y + deck)) :=
      ⟨w, fun _ hy => (a.periodic (girth _ hx hy)).symm⟩
    have dx : niceV (fun y => y + deck) x :=
      fun j => (nice_proj _).add (nice_const _)
    rw [D_congr (nice_zoom.mpr (a.atZ hx)) eq,
      D_comp (g := fun y => y + deck) (nice_zoom.mpr (a.atZ hd)) dx]
    simp only [Pi.add_apply, D_add (nice_proj _) (nice_const _), D_const, D_proj, add_zero]
    simp

end Cog

def CogM (P : Set K) (w : ℝ) (f : Pt K → KMat 2 2) : Prop :=
  ∀ i j, Cog P w (fun x => f x i j)

namespace CogM

variable {f g : Pt K → KMat 2 2}

theorem mul (a : CogM P w f) (b : CogM P w g) : CogM P w (fun x => f x * g x) :=
  fun i j => .sum fun k => (a i k).mul (b k j)

theorem transpose (a : CogM P w f) : CogM P w (fun x => (f x)ᵀ) :=
  fun i j => a j i

theorem det (a : CogM P w f) : Cog P w (fun x => (f x).det) := by
  simp only [det_fin_two]
  exact ((a 0 0).mul (a 1 1)).sub ((a 0 1).mul (a 1 0))

theorem inv [ArcTheory] (a : CogM P w f) (girth : Girdle P w)
    (h : ∀ x ∈ backstrip P, ExactPrice 0 (f x).det) :
    CogM P w (fun x => (f x)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two, Matrix.smul_apply]
  apply (a.det.inv girth h).mul
  fin_cases i <;> fin_cases j
  · exact a 1 1
  · exact (a 0 1).neg
  · exact (a 1 0).neg
  · exact a 0 0

end CogM

variable {g : MetricField K} {o L : K} {ratio flux : K → K → K}

theorem Strip.girdle (h : Strip P w g o L ratio flux d) : Girdle P w :=
  fun x hx _ hy => h.span (x 2) hx ((high_pi_iff.mp hy) 2)

section
variable [Cal.ZoomTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem Strip.spin_reg (h : Strip P w g o L ratio flux d) (i : Fin 2) :
    Cog P w (fun x => spin g x i) := by
  have m (i j) : Cog P w (fun x => g x i j) :=
    ⟨h.adap.entry i j, fun hx => by rw [h.periodic hx]⟩
  have gm : CogM P w (fun x => gram (g x)) := fun i j => m _ _
  have mm : CogM P w (fun x => mixed (g x)) := fun i j => m _ _
  have sl := (gm.inv h.girdle (fun _ hx => (h.signal hx).gramdet)).mul mm
  have p : CogM P w (fun x => base (g x)) :=
    fun i j => (m (bas i) (bas j)).sub (mm.transpose.mul sl i j)
  have ip := p.inv h.girdle (fun _ hx => (h.signal hx).basedet)
  have u : Cog P w (fun x => area (g x)) :=
    gm.det.rt h.girdle (fun _ hx => (h.signal hx).gramdet)
  have iu := u.inv h.girdle (by
    intro x hx
    change ExactPrice 0 (K.sqrt |(gram (g x)).det|)
    zprice +sign [(h.signal hx).gramdet])
  have r (i) : Cog P w (fun x => rate g x i) :=
    iu.mul (u.diff h.girdle (bas i))
  have v : Cog P w (fun x => speed (g x)) :=
    (p 1 1).rt h.girdle (fun _ hx => (h.signal hx).ss)
  have n : Cog P w (fun x => measureB (g x)) :=
    p.det.rt h.girdle (fun _ hx => (h.signal hx).basedet)
  have vp (x) (hx : x ∈ backstrip P) : ExactPrice 0 (speed (g x)) := by
    change ExactPrice 0 (K.sqrt |base (g x) 1 1|)
    zprice +sign [(h.signal hx).ss]
  have l : Cog P w (fun x => lapse (g x)) := n.div v h.girdle vp
  have γ : Cog P w (fun x => gamma g x 0 i 1) := by
    unfold gamma EE.christ
    exact .mul (.const _) (.sum fun a =>
      (ip 0 a).mul ((((p 1 a).diff h.girdle (bas i)).add
        ((p i a).diff h.girdle (bas 1))).sub
        ((p i 1).diff h.girdle (bas a))))
  have a : Cog P w (fun x => angle g x i) :=
    (l.mul γ).div v h.girdle vp
  have inr (j) : Cog P w (fun x => ((base (g x))⁻¹ *ᵥ rate g x) j) :=
    .sum fun k => (ip j k).mul (r k)
  have star : Cog P w (fun x => Ell.Orbit.rotate (g x) (rate g x) i) := by
    fin_cases i
    · exact n.mul (inr 1).neg
    · exact n.mul (inr 0)
  exact a.neg.sub ((Cog.const (2 : K)⁻¹).mul star)

end

/-! ### Stokes in the zoom -/

private def foot (p s : K) : Pt K := ![0, 0, p, s]

private theorem Cog.joint {f} (a : Cog P w f) :
    LiftsOn (Function.uncurry fun p s => f (foot p s)) (P ×ˢ Set.univ) := by
  unfold Function.uncurry
  refine a.lifts.comp (f := fun t : K × K => foot t.1 t.2) ?_ (fun _ hx => hx.1)
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact .const 0
  · exact .const 0
  · exact LiftsOn.id.fst
  · exact LiftsOn.id.snd

private theorem slice {f : K → K → K} {p}
    (hf : LiftsOn (Function.uncurry f) (P ×ˢ Set.univ)) (hp : p ∈ P) :
    LiftsOn (f p) Set.univ :=
  hf.comp (.pair (.const p) .id) fun _ _ => ⟨hp, trivial⟩

private theorem Cog.line {f} (a : Cog P w f) {p} (hp : p ∈ P) :
    LiftsOn (fun s => f (foot p s)) Set.univ :=
  slice a.joint hp

variable [IntegrationTheory] [GenericTheory]

private theorem price_pair {f g : K → K} (a b : K) {p q : K}
    (h : Price 0 (q - p))
    (hf : LiftsOn f (Set.uIcc p q)) (hg : LiftsOn g (Set.uIcc p q))
    (he : ∀ x ∈ Set.uIcc p q, Price d (a * f x + b * g x)) :
    Price d (a * integralZ (boxZ p q) f + b * integralZ (boxZ p q) g) := by
  rw [← boxZ_mass_k] at h
  rw [← integralZ_const_mul, ← integralZ_const_mul, ← integralZ_add, ← zero_add d]
  apply price_integralZ_finite h
  · rw [boxZ_set_k]
    exact ((LiftsOn.const a).mul hf).add ((LiftsOn.const b).mul hg)
  · rw [boxZ_set_k]
    exact he

private theorem avg_pair {f g : K → K} (a b : K)
    (hf : LiftsOn f Set.univ) (hg : LiftsOn g Set.univ)
    (he : ∀ x, Price d (a * f x + b * g x)) :
    Price d (a * cycleAvg f + b * cycleAvg g) := by
  have ht : ExactPrice 0 turn := by unfold turn; zprice []
  have hh : Price 0 (turn - 0) := by zprice [ht]
  have e := price_pair a b hh (hf.mono (Set.subset_univ _))
    (hg.mono (Set.subset_univ _)) (fun x _ => he x)
  rw [cycleAvg, cycleAvg, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  zprice [e, ht]

private theorem total_reg {f : K → K → K} (hf : LiftsOn (Function.uncurry f) (P ×ˢ Set.univ)) :
    LiftsOn (fun p => integralZ (boxZ 0 turn) (f p)) P :=
  LiftsOn.integralZ_finite (hf.mono fun _ hx => ⟨hx.1, trivial⟩)

private theorem avg_reg {f : K → K → K} (hf : LiftsOn (Function.uncurry f) (P ×ˢ Set.univ)) :
    LiftsOn (fun p => cycleAvg (f p)) P := by
  simp only [cycleAvg, div_eq_mul_inv]
  exact (total_reg hf).mul (.const _)

variable [Cal.ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory]

omit [GenericTheory] in
private theorem zero_around {f} (hf : Cog P w f) (girth : Girdle P w) {p} (hp : p ∈ P) :
    integralZ (boxZ 0 turn) (fun s => Cal.D 3 f (foot p s)) = 0 := by
  have deck_eq : foot p turn = foot p 0 + deck := by
    funext i
    fin_cases i <;> simp [foot, deck]
  rw [integralZ_eq_sub ((hf.line hp).mono (Set.subset_univ _))
    (((hf.diff girth 3).line hp).mono (Set.subset_univ _))]
  · rw [deck_eq, hf.periodic (show foot p 0 ∈ backstrip P from hp), sub_self]
  · intro x _
    have hd : HasDifZ (foot p) x 1 (Pi.single 3 1) := by
      apply hasDifZ_pi_iff.mpr
      intro i
      fin_cases i
      · exact .const 0
      · exact .const 0
      · exact .const p
      · exact .id
    exact hd.comp (hf.atZ (show foot p x ∈ backstrip P from hp))

private theorem across {f} (hf : Cog P w f) (girth : Girdle P w)
    (span : ∀ p ∈ P, disc w p ⊆ P) {p q} (both : Set.uIcc p q ⊆ P) :
    integralZ (boxZ p q) (fun t => cycleAvg fun s => Cal.D 2 f (foot t s)) =
      (cycleAvg fun s => f (foot q s)) - cycleAvg fun s => f (foot p s) := by
  simp only [cycleAvg, div_eq_mul_inv, integralZ_mul_const, ← _root_.sub_mul]
  congr 1
  apply integralZ_eq_sub ((total_reg hf.joint).mono both)
    ((total_reg (hf.diff girth 2).joint).mono both)
  intro x hx
  have hs : NearZ x P := ⟨w, span x (both (Set.uIoo_subset_uIcc_self hx))⟩
  have sub : P ×ˢ (boxZ 0 turn).set ⊆ P ×ˢ Set.univ := fun _ h => ⟨h.1, trivial⟩
  refine hasDifZ_integralZ (μ := boxZ 0 turn)
    (f := fun t s => f (foot t s)) (g := fun t s => Cal.D 2 f (foot t s))
    hs (hf.joint.mono sub) ((hf.diff girth 2).joint.mono sub) ?_
  intro t ht s _
  have hd : HasDifZ (foot · s) t 1 (Pi.single 2 1) := by
    apply hasDifZ_pi_iff.mpr
    intro i
    fin_cases i
    · exact .const 0
    · exact .const 0
    · exact .id
    · exact .const s
  exact hd.comp (hf.atZ (show foot t s ∈ backstrip P from ht))

variable [ElemTheory]

/-- Integrate the two local approximations and combine via Stokes. -/
theorem Strip.increment (h : Strip P w g o L ratio flux d) {p q : K}
    (both : Set.uIcc p q ⊆ P) (distance : Price 0 (q - p)) :
    Price d ((-cycleAvg (ratio q) + cycleAvg (ratio p))/L^2 +
      2/9 * integralZ (boxZ p q) (fun t => cycleAvg (flux t))) := by
  let asp := fun x => spin g x 1
  let app := fun x => spin g x 0
  have gs : Cog P w asp := h.spin_reg 1
  have gp : Cog P w app := h.spin_reg 0
  have wire (p : K) (hp : p ∈ P) :
      Price d (-(L^2)⁻¹ * cycleAvg (ratio p) +
        -(2 * o / L^2) * cycleAvg (fun s => asp (foot p s))) := by
    apply avg_pair _ _ (h.ratio_reg hp) (gs.line hp)
    intro s
    have e := (h.signal (x := foot p s) hp).ring_err
    change Price d ((-ratio p s - 2 * o * asp (foot p s)) / L^2) at e
    convert e using 1
    kring +merge
  have slab (p : K) (hp : p ∈ P) :
      Price d (2 * o / L^2 * cycleAvg (fun s => Cal.D 2 asp (foot p s)) +
        2/9 * cycleAvg (flux p)) := by
    have curve : Cog P w (curl (spin g)) :=
      (gs.diff h.girdle 2).sub (gp.diff h.girdle 3)
    have eq : (cycleAvg fun s => curl (spin g) (foot p s)) =
        cycleAvg fun s => Cal.D 2 asp (foot p s) := by
      unfold cycleAvg
      change integralZ _ (fun s => Cal.D 2 asp (foot p s) - Cal.D 3 app (foot p s)) / turn = _
      rw [integralZ_sub, zero_around gp h.girdle hp, sub_zero]
    rw [← eq]
    apply avg_pair _ _ (curve.line hp) (slice h.flux_reg hp)
    intro s
    rw [div_mul_eq_mul_div]
    exact (h.signal (x := foot p s) hp).curl_err
  have cost := price_pair (2 * o / L^2) (2/9) distance
    ((avg_reg (gs.diff h.girdle 2).joint).mono both)
    ((avg_reg h.flux_reg).mono both) (fun t ht => slab t (both ht))
  rw [across gs h.girdle h.span both] at cost
  have wp := wire p (both Set.left_mem_uIcc)
  have wq := wire q (both Set.right_mem_uIcc)
  convert cost.add (wq.sub wp) using 1
  kring +merge

end

/-! # Application to the glider shell -/

open scoped KArith
open ZoomCalc Wing Wing.Shell Quay Ell.Orbit Matrix
open scoped Matrix

section
variable [Zoom]

/-! ## The shell block calculation -/

def block (D : KMat 2 2) (m : Ten K) : Ten K :=
  (diag2 1 D)ᵀ * m * diag2 1 D

theorem block_gram (D : KMat 2 2) (m : Ten K) :
    gram (block D m) = gram m := by
  let e : Fin 4 → Pt K := fun i => Pi.single i 1
  have unit (i) : diag2 1 D *ᵥ (e (fib i)) = e (fib i) := by
    rw [mulVec_single_one]
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have slot (g : Ten K) (i j) : gram g i j = e (fib i) ⬝ᵥ g *ᵥ e (fib j) := by
    simp [gram, e]
  ext i j
  rw [slot, slot, block, ← mulVec_mulVec, ← mulVec_mulVec, unit, dotProduct_mulVec,
    vecMul_transpose, unit]

theorem eta_price : Price 0 (keta 4) := by
  intro i j
  simp [keta, diagonal_apply]
  split
  · split
    · exact Price.one.neg
    · exact Price.one
  · exact .zero

theorem block_bounds {d} (hd : 0 < d) {D} (p : Price 0 D)
    {m : Ten K} (h : Price d (m - keta 4)) :
    HazyM d (gram (block D m)) (keta 2) ∧
    HazyM d (mixed (block D m)) 0 ∧
    HazyM d ((block D m).submatrix bas bas) (Dᵀ * D) := by
  have q : Price 0 (diag2 1 D) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first | exact .zero | exact Price.one | skip
    · exact p 0 0
    · exact p 0 1
    · exact p 1 0
    · exact p 1 1
  have b : HazyM d (block D m) (diag2 (keta 2) (Dᵀ * D)) := by
    have t := ((HazyM.same q).transpose.mul (.of_diff hd h eta_price)).mul (.same q)
    rw [show keta 4 = diag2 (keta 2) 1 by ext i j; fin_cases i <;> fin_cases j <;> rfl]
      at t
    rw [block, diag2_transpose, transpose_one]
    rw [diag2_transpose, transpose_one] at t
    rwa [diag2_mul, diag2_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at t
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · have := b (fib i) (fib j)
    fin_cases i <;> fin_cases j <;> exact this
  · have := b (fib i) (bas j)
    fin_cases i <;> fin_cases j <;> exact this
  · have := b (bas i) (bas j)
    fin_cases i <;> fin_cases j <;> exact this

def steep : K := K.real (2/(3*√3))

theorem steep_sq : steep^2 = 4/27 := by
  unfold steep
  rw [← map_pow, div_pow, mul_pow, Real.sq_sqrt]
  · norm_num
    rw [map_ofNat, map_ofNat]
  · norm_num

theorem block_grad [ArcTheory] {d : ℝ} (hd : 0 < d)
    {D : Pt K → KMat 2 2} {z : Pt K → KV 2} {m : Sheet K}
    {x : Pt K} {i : Fin 2} {L : K}
    (M : HolAt m (z x))
    (Z : HasDifZ z x (Pi.single (bas i) 1) ((D x).col i))
    (p : Price 0 (D x 0 i))
    (e : Price d (L⁻¹ • difZ m (z x) ((D x).col i) -
      (steep * D x 0 i) • keta 4)) :
    HazyM d (L⁻¹ • Ell.Orbit.diff
      (fun u => gram (block (D u) (m (z u)))) x i)
      ((steep * D x 0 i) • keta 2) := by
  have eq : Ell.Orbit.diff (fun u => gram (m (z u))) x i =
      gram (difZ m (z x) ((D x).col i)) := by
    ext a b
    exact ((Z.comp M).entryZ (fib a) (fib b)).difZ
  have ep : Price 0 ((steep * D x 0 i) • keta 4) := by
    unfold steep
    zprice [p, eta_price]
  simp only [block_gram, eq]
  intro a b
  have := HazyM.of_diff hd e ep (fib a) (fib b)
  fin_cases a <;> fin_cases b <;> exact this

/-- Holomorphy extracted from a constant change of frame. -/
theorem peel {m : Sheet K} {b : Ten K} {z}
    (h : HolAt (fun z => bᵀ * m z * b) z)
    (g : (bᵀ * m z * b).det < -(1/2)) : HolAt m z := by
  have a := (g.trans (by norm_num : (-(1/2) : K) < 0)).ne

  rw [det_mul] at a
  have u := (right_ne_zero_of_mul a).isUnit
  have ut := (show IsUnit bᵀ.det by rwa [det_transpose])
  have e : m = fun z => (bᵀ)⁻¹ * ((bᵀ * m z * b) * b⁻¹) := by
    funext z
    rw [Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one, ← Matrix.mul_assoc,
      nonsing_inv_mul _ ut, Matrix.one_mul]
  rw [e]
  exact .mul (.const _) (h.mul (.const _))

/-! ## The loop determinant -/

structure Facing (D : KMat 2 2) (o : K) : Prop where
  pose : Price 0 D
  small (i) : Limited (D.col i)
  sign : 0 ≤ -o * D.det
  low : Low 0 D.det

theorem settle {a b : K} (h : |a - b| ≤ 1/10^7) (p : |b| ≤ 1) : |a| ≤ 2 :=
  calc
    |a| ≤ |a-b| + |b| := by simpa using abs_add_le (a-b) b
    _ ≤ 2 := by karith [h, p]

theorem drifted {a b c d : K} (h : |a - b| ≤ 1/10^7) (j : |c - d| ≤ 1/10^7)
    (p : |b| ≤ 1) (q : |d| ≤ 1) :
    -(1/100) ≤ a*c - b*d ∧ a*c - b*d ≤ 1/100 := by
  apply abs_le.mp
  rw [show a*c - b*d = (a-b)*c+b*(c-d) by kring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  calc
    _ ≤ 1/10^7 * 2 + 1 * (1/10^7) :=
      add_le_add (mul_le_mul h (settle j q) (abs_nonneg _) (by norm_num))
        (mul_le_mul p j (abs_nonneg _) (by norm_num))
    _ ≤ _ := by norm_num

open ZoomCalc.Cart in
theorem facing [GenericTheory] {o} (ho : o = 1 ∨ o = -1)
    {t : K} {D : KMat 2 2}
    (h : size (D.col 0 + o • circle t) ≤ 1/10^7)
    (j : size (D.col 1 - tangent t) ≤ 1/10^7) :
    Facing D o := by
  rw [← sub_neg_eq_add, ← neg_smul] at h
  have a : |D 0 0 - (-o * t.cos)| ≤ 1/10^7 := BigZ.size_vector_le_iff.mp h 0
  have b : |D 1 0 - (-o * t.sin)| ≤ 1/10^7 := BigZ.size_vector_le_iff.mp h 1
  have c : |D 0 1 - (-t.sin)| ≤ 1/10^7 := BigZ.size_vector_le_iff.mp j 0
  have d : |D 1 1 - t.cos| ≤ 1/10^7 := BigZ.size_vector_le_iff.mp j 1
  have d' := t.abs_cos_le_one
  have c' : |-t.sin| ≤ 1 := by rw [abs_neg]; exact t.abs_sin_le_one

  have no : |-o| = 1 := by rcases ho with rfl | rfl <;> simp
  have a' : |-o * t.cos| ≤ 1 := by rw [abs_mul, no, one_mul]; exact d'
  have b' : |-o * t.sin| ≤ 1 := by rw [abs_mul, no, one_mul]; exact t.abs_sin_le_one
  have p (i j) : Limited (D i j) := by
    apply (Limited.real 2).of_abs_le
    rw [map_ofNat]
    apply le_trans _ (le_abs_self _)
    fin_cases i <;> fin_cases j
    · exact settle a a'
    · exact settle c c'
    · exact settle b b'
    · exact settle d d'
  have area : 1/2 ≤ -o * D.det := by
    obtain ⟨ad, ad'⟩ := drifted a d a' d'
    obtain ⟨bc, bc'⟩ := drifted b c b' c'
    rw [det_fin_two]
    rcases ho with rfl | rfl <;> karith [ad, ad', bc, bc', t.sin_sq_add_cos_sq]
  refine ⟨fun i j => (p i j).price,
      fun i => limited_pi_iff.mpr (fun j => p j i),
      le_trans (by norm_num) area, ?_⟩
  have two : Low 0 (1/2 : K) := by zprice []
  apply two.of_abs_le
  have := area.trans (le_abs_self _)
  rwa [abs_mul, no, one_mul, ← abs_of_pos (by norm_num : (0:K) < 1/2)] at this

/-! ## Regularity of pose -/

def pose (r : Roll K) (x : K × K) := r.z x.1 0 x.2

structure RegularPose (r : Roll K) (P : Set K) (w : ℝ) : Prop where
  span : ∀ p ∈ P, disc w p ⊆ P
  reg : Glide.Adapted w (P ×ˢ Set.univ) (pose r)

namespace RegularPose

variable {r : Roll K} {P : Set K} {w : ℝ}
variable (h : RegularPose r P w)
include h

theorem wide : WideZ (P ×ˢ (Set.univ : Set K)) :=
  ⟨w, fun _ hx _ hy => ⟨h.span _ hx.1 (High.fst hy), trivial⟩⟩

variable [ArcTheory]

theorem left {p : K} (hp : p ∈ P) (s) :
    r.zp p s = difZ (pose r) (p, s) (1, 0) := by
  have d : HasDifZ (fun x => (x, s)) p 1 (1, 0) := .pair .id (.const _)
  exact (d.comp (h.reg.atZ ⟨hp, trivial⟩)).difZ

theorem right {p : K} (hp : p ∈ P) (s) :
    r.zs p s = difZ (pose r) (p, s) (0, 1) := by
  have d : HasDifZ (fun x => (p, x)) s 1 (0, 1) := .pair (.const _) .id
  exact (d.comp (h.reg.atZ ⟨hp, trivial⟩)).difZ

theorem column {x : Pt K} (hx : x 2 ∈ P) (i) :
    HasDifZ (fun q => r.z (q 2) 0 (q 3)) x (Pi.single (bas i) 1)
      ((dz r (x 2) (x 3)).col i) := by
  let v : Pt K := Pi.single (bas i) (1 : K)
  have hv : HasDifZ (fun q => q) x v v := .id

  have b := ((hv.apply 2).pair (hv.apply 3)).comp (h.reg.atZ ⟨hx, trivial⟩)
  fin_cases i
  · change HasDifZ _ _ _ (r.zp _ _)
    rw [h.left hx]
    exact b
  · change HasDifZ _ _ _ (r.zs _ _)
    rw [h.right hx]
    exact b

theorem flux [TransferTheory] [FilterTheory] :
    LiftsOn (Function.uncurry r.poseDet) (P ×ˢ Set.univ) := by
  have a : LiftsOn (Function.uncurry r.zp) (P ×ˢ Set.univ) :=
    (h.reg.difZ_along (.const (1, 0)) h.wide).lifts.congr (fun _ hx => (h.left hx.1 _).symm)
  have b : LiftsOn (Function.uncurry r.zs) (P ×ˢ Set.univ) :=
    (h.reg.difZ_along (.const (0, 1)) h.wide).lifts.congr (fun _ hx => (h.right hx.1 _).symm)
  exact ((a.apply 0).mul (b.apply 1)).sub ((a.apply 1).mul (b.apply 0))

end RegularPose

theorem pose_det (r : Roll K) (p s) : r.poseDet p s = (dz r p s).det := by
  rw [det_fin_two, Roll.poseDet, detPair, mul_comm (r.zp p s 1)]
  rfl

def quotient (r : Roll K) (p s : K) := r.B p s / r.A p s

/-! ## Thickening the pitch interval -/

theorem thicken {p q c δ : K}
    (hp : |p-c| < δ) (hq : |q-c| < δ) (w : ℝ) :
    ∃ (P : Set K) (v : ℝ), Set.uIcc p q ⊆ P ∧
      (∀ t ∈ P, |t-c| < δ) ∧
      w ≤ v ∧ ∀ t ∈ P, disc v t ⊆ P := by
  let m := max |p-c| |q-c|
  have h : 0 < δ - m := sub_pos.mpr (max_lt hp hq)
  have lo : c-m ≤ min p q := by
    apply le_min
    · exact sub_le_comm.mp ((le_abs_self _).trans (by rw [abs_sub_comm]; exact le_max_left _ _))
    · exact sub_le_comm.mp ((le_abs_self _).trans (by rw [abs_sub_comm]; exact le_max_right _ _))
  have hi : max p q ≤ m+c :=
    max_le
      (sub_le_iff_le_add.mp ((le_abs_self _).trans (le_max_left _ _)))
      (sub_le_iff_le_add.mp ((le_abs_self _).trans (le_max_right _ _)))
  obtain ⟨u, hu⟩ := exists_exact h.ne'
  let P : Set K := {t | ∃ x ∈ Set.uIcc p q, t ∈ disc u x}
  refine ⟨P, max w u, fun _ hx => ⟨_, hx, mem_disc_self⟩, ?_, le_max_left _ _, ?_⟩
  · rintro t ⟨x, hx, ht⟩
    have e := (show High u (t-x) from ht).abs_lt hu.low
    rw [abs_of_pos h] at e
    obtain ⟨a, b⟩ := abs_lt.mp e
    rw [abs_lt]
    constructor <;> karith [a, b, lo.trans hx.1, hx.2.trans hi]
  · rintro t ⟨x, hx, ht⟩ y hy
    have g : y ∈ disc u t := disc_anti (le_max_right w u) hy
    exact ⟨x, hx, disc_eq ht ▸ g⟩

end

/-! ## On a block -/

variable [Request] [Design] [Block]

theorem expense : DVal + (s 285 : ℝ) ≤ 2*hVal := by
  unfold DVal hVal εVal
  eprice []

theorem boost_pos : 0 < hVal :=
  Nat.cast_pos.mpr (s_pos (by decide))

theorem toll_pos : (0 : ℝ) < s 285 :=
  Nat.cast_pos.mpr (s_pos (by decide))

variable [Ridge] [Loop]

/-- Ready over a tube of pitches. -/
structure Band (u : Pin) (l : Stage.Lane) (b : Spine K) (r : Roll K)
    (U : Set (KV 2)) (w : ℝ) (P : Set K) (v : ℝ) : Prop where
  ready : Ready u (.base l) b r U w
  shell : Holds (.base l) b r
  sized : b.boost.Sized (.base l)
  flat : Flat U ((Belt.base l).met b.gCart) b.len
  wide : ∀ p ∈ P, b.Wide p
  span : ∀ p ∈ P, disc v p ⊆ P
  widths : w ≤ v
  adap : Glide.Adapted v b.band (metric (.base l) b r)

namespace Band

variable {u : Pin} {l : Stage.Lane} {b : Spine K} {r : Roll K}
    {U : Set (KV 2)} {w : ℝ} {P : Set K} {v : ℝ}
    (h : Band u l b r U w P v)
    {p : K}

local notation "belt" => Belt.base l

include h

theorem len : 0 < (Belt.base l).len := h.ready.rig.len ▸ h.ready.rig.sizes.len.pos

theorem scale : ExactPrice DVal (Belt.base l).len := by
  have g := h.len
  unfold Belt.len at *
  have m := right_ne_zero_of_mul g.ne'

  have nz : Loop.L l ≠ 0 := (map_ne_zero_iff _ K.real.injective).mp m
  have p : ExactPrice DVal (Belt.base l).mag.D := ExactPrice.mon _
  simpa using p.mul ((Shadows.real _).exactPrice nz)

theorem orient : b.orient^2 = 1 := by
  rcases h.ready.rig.sizes.orient with g | g <;> rw [g] <;> norm_num

theorem wide_pos : 0 < u.wide := h.ready.rig.wide ▸ h.ready.rig.sizes.wide.pos

theorem range (hp : p ∈ P) : u.Range p := by
  have g := h.wide _ hp
  have k := h.ready.rig.center
  rw [Spine.Wide, h.ready.rig.wide, abs_lt] at g
  rw [abs_lt] at k
  rw [Pin.Range, abs_lt]
  constructor <;> karith [g.1, g.2, k.1, k.2]

theorem room (hp : p ∈ P) : u.Room p 0 := by
  refine ⟨lt_trans (h.range hp) (by karith [h.wide_pos]), ?_⟩
  rw [abs_zero]
  exact mul_pos (by norm_num) h.wide_pos

theorem pitch (hp : p ∈ P) : Price 0 p := by
  have g : Price 0 (p-b.p₀) :=
    (show Price 0 b.wide by simpa using h.ready.rig.sizes.wide.val).of_abs_le
      ((h.wide _ hp).le.trans (le_abs_self _))
  simpa using g.add h.ready.rig.sizes.p₀

theorem pos (hp : p ∈ P) (s) : 0 < r.A p s :=
  (h.ready.steady.pos _ (h.range hp)).1

theorem faced [GenericTheory] (hp : p ∈ P) (s) :
    Facing (dz r p s) b.orient :=
  facing (t := s) h.ready.rig.sizes.orient
    (h.ready.follows.posP _ (h.room hp)) (h.ready.follows.posT _ (h.room hp))

theorem field (f) :
    Glide.Adapted v (P ×ˢ Set.univ) (fun x : K × K => r.val f (vec3 x.1 0 x.2)) := by
  let i := fun x : K × K => vec3 x.1 0 x.2
  refine ((h.ready.follows.reg f).toAdapted.mono h.widths).comp_of_disc
    (f := i) ?_ (fun _ hx => h.room hx.1) ?_
  · apply Glide.Adapted.pi
    intro j
    fin_cases j
    · exact Glide.Adapted.id.fst
    · exact .const 0
    · exact Glide.Adapted.id.snd
  · intro x _ y hy
    apply high_pi_iff.mpr
    intro j
    fin_cases j
    · exact High.fst hy
    · change High _ ((0 : K) - 0)
      rw [sub_self]
      exact .zero
    · exact High.snd hy

theorem ratio (hp : p ∈ P) : LiftsOn (quotient r p) Set.univ := by
  have e (f) : LiftsOn (fun x => r.val f (vec3 p 0 x)) Set.univ :=
    (h.field f).lifts.comp (.pair (.const p) .id) (fun _ _ => ⟨hp, trivial⟩)
  exact (e .B).div (e .A) (fun _ _ => (h.pos hp _).ne')

theorem pose_regular : RegularPose r P v where
  span := h.span
  reg := by
    apply Glide.Adapted.pi
    intro j
    fin_cases j
    · exact h.field (.pos 2)
    · exact h.field (.pos 3)

/-! ### Boost and vertical components -/

theorem ut : Low (DVal-hVal) b.boost.ut := by
  have g := h.sized.ut.2.price
  change Price 0 ((belt).len / mon hVal / b.boost.ut) at g
  zprice [g, h.scale, h.sized.ut_pos.ne']

theorem uz : Low (DVal-hVal) b.boost.uz := by
  have g := h.sized.uz.2.price
  change Price 0 ((belt).len / mon hVal / b.boost.uz) at g
  zprice [g, h.scale, h.sized.uz_pos.ne']

theorem vz : Price (DVal+hVal) b.boost.vz := by
  have g := h.sized.vz.1.price
  change Price 0 (b.boost.vz / ((belt).len * mon hVal)) at g
  zprice [g, h.scale]

omit h [Ridge] in
theorem actions (l' : Stage.Lane) (b : Spine K) (v : KV 2) :
    let bpp := b.boost.axes *ᵥ v
    let u := b.boost.fiber (Belt.base l') *ᵥ v
    u 0 = bpp 0 / (Belt.base l').len / K.real (√3) ∧
      u 1 = 3 * bpp 1 / (Belt.base l').len := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · change b.boost.ut / (Belt.base l').len / K.real (√3) * v 0 + 0 * v 1 =
      (b.boost.ut * v 0 + 0 * v 1) / (Belt.base l').len / K.real (√3)
    kring
  · change 3 * b.boost.uz / (Belt.base l').len * v 0 + 3 * b.boost.vz / (Belt.base l').len * v 1 =
      3 * (b.boost.uz * v 0 + b.boost.vz * v 1) / (Belt.base l').len
    kring

theorem rush {x : Pt K} (hx : x 2 ∈ P) (i) :
    0 < k belt b r x (fib i) ∧ Low (-hVal) (k belt b r x (fib i)) := by
  obtain ⟨ut, uz⟩ := h.ready.steady.vel (x 3) (h.range hx)
  have spec :
      k belt b r x 0 = b.k (x 2) (x 3) 0 / (belt).len / K.real (√3) ∧
      k belt b r x 1 = 3 * b.k (x 2) (x 3) 1 / (belt).len := by
    rw [h.ready.couple.k _ (h.room hx)]
    exact actions l b _
  have rt := (Shadows.real (√3)).pos (by positivity)
  fin_cases i
  · change 0 < k _ _ _ _ 0 ∧ Low _ (k _ _ _ _ 0)
    rw [spec.1]
    change b.boost.ut / 2 < _ at ut
    zprice +sign [ut, h.ut, h.len, h.scale, rt, h.sized.ut_pos]
  · change 0 < k _ _ _ _ 1 ∧ Low _ (k _ _ _ _ 1)
    rw [spec.2]
    change b.boost.uz / 2 < _ at uz
    zprice +sign [uz, h.uz, h.len, h.scale, h.sized.uz_pos]

theorem screen (hp : p ∈ P) :
    y belt b r p 2 = 0 ∧ y belt b r p 3 = 0 ∧
      ∀ i, 0 ≤ -b.orient * y belt b r p (fib i) := by
  rw [y, Roll.Y, Boost.basis, mulVec_smul, diag2_mulVec, one_mulVec]
  refine ⟨mul_zero _, mul_zero _, ?_⟩
  let v : KV 2 := vec2 1 (-b.orient * p)
  have pp₁ : 0 < b.boost.uz + b.boost.vz * (-b.orient * p) := by
    zprice +sign [h.uz, h.sized.uz_pos, h.vz, h.pitch hp, h.orient, boost_pos]
  have pos (i : Fin 2) : 0 < (b.boost.fiber belt *ᵥ v) i := by
    fin_cases i
    · change 0 < (b.boost.fiber belt *ᵥ v) 0
      rw [(actions l b v).1]
      refine div_pos (div_pos ?_ h.len) ((Shadows.real (√3)).pos (by positivity))
      rw [mulVec, dotProduct, Fin.sum_univ_two]
      change 0 < b.boost.ut * 1 + 0 * _
      simpa using h.sized.ut_pos
    · change 0 < (b.boost.fiber belt *ᵥ v) 1
      rw [(actions l b v).2]
      refine div_pos (mul_pos (by norm_num) ?_) h.len
      rw [mulVec, dotProduct, Fin.sum_univ_two]
      change 0 < b.boost.uz * 1 + b.boost.vz * (-b.orient * p)
      rwa [mul_one]
  have pack : 0 ≤ -b.orient * (-b.orient / r.ℓ p) := by
    rw [← mul_div_assoc]
    exact div_nonneg (mul_self_nonneg _) (le_trans (by norm_num)
      (h.ready.steady.ell (h.range hp)).1.le)
  intro i
  rw [Pi.smul_apply, smul_eq_mul, ← _root_.mul_assoc]
  refine mul_nonneg pack ?_
  fin_cases i
  · exact (pos 0).le
  · exact (pos 1).le

/-! ### The local inputs together -/

theorem card {x : Pt K} (hx : x 2 ∈ P) : Card belt b r x :=
  h.shell.card (h.wide _ hx)

variable [GenericTheory] [ArcTheory]

theorem lock {x : Pt K} (hx : x 2 ∈ P) :
    Lock (metric belt b r) x (k belt b r x) (y belt b r (x 2)) b.orient
      (r.A (x 2) (x 3)) (r.B (x 2) (x 3))
      (dz r (x 2) (x 3)) steep b.len (s 285) DVal hVal := by
  have m := h.card (x := x) hx
  have z := h.ready.path (x 3) (h.room hx)
  have f := h.faced hx (x 3)
  obtain ⟨a, d, g⟩ := block_bounds toll_pos f.pose (h.flat.close z)
  obtain ⟨y2, y3, ys⟩ := h.screen hx

  exact {
    placed := m.placed
    circular := m.circular
    orient := h.orient
    pos := h.pos hx _
    k2 := rfl
    k3 := rfl
    y2 := y2
    y3 := y3
    kk := m.kk
    ky := m.ky
    yy := m.yy
    bend_k := m.bend_k
    bend_y := m.bend_y
    vacuum := m.vacuum
    circularity := ⟨v, fun _ hu => (h.card (h.span _ hx (High.apply hu 2))).circular⟩
    accuracy := toll_pos
    scale := h.ready.rig.len.symm ▸ h.scale
    size := steep_sq
    pose := f.pose
    orientation := f.sign
    area_low := f.low
    gram0 := a
    mixed0 := d
    base0 := g
    grad i := block_grad toll_pos (D := fun x => dz r (x 2) (x 3))
      (peel (h.ready.retreat.pp.toAdapted.atZ z) (h.ready.retreat.det z))
      (h.pose_regular.column hx i) (f.pose 0 i)
      (h.flat.gradient z _ (f.small i))
    boost := boost_pos
    room := expense
    k_large := h.rush hx
    y_sign := ys }

variable [Ell.OrbitTheory] [Cal.ZoomTheory] [TransferTheory] [FilterTheory]

theorem strip :
    Strip P v (metric belt b r) b.orient b.len (quotient r) r.poseDet (s 285) where
  span := h.span
  signal hx := by
    rw [pose_det]
    exact (h.lock hx).signal
  adap := h.adap.restrict (fun _ hx => h.wide _ hx)
  periodic hx := h.shell.periodic (h.wide _ hx)
  ratio_reg := h.ratio
  flux_reg := h.pose_regular.flux

end Band

public theorem makeTheory [GenericTheory] [ArcTheory] [Ell.OrbitTheory] [Cal.ZoomTheory]
    [TransferTheory] [FilterTheory] [ElemTheory] [IntegrationTheory] : Theory where
  increment {l u b r U w} ready shell boost flat p q hp hq := by
    obtain ⟨k, hk⟩ := shell.regular
    obtain ⟨P, v, core, wide, hv, span⟩ := thicken hp hq (max w k)
    have h : Band u l b r U w P v :=
      ⟨ready, shell, boost, flat, wide, span,
       (le_max_left w k).trans hv,
       hk.mono ((le_max_right w k).trans hv)⟩
    have px := core Set.left_mem_uIcc
    have qx := core Set.right_mem_uIcc
    have e (x) (hx : x ∈ P) : -cycleAvg (quotient r x) = r.Ω x :=
      (ready.profile (h.room hx)).omega
    rw [← e p px, ← e q qx, sub_neg_eq_add]
    exact h.strip.increment core ((h.pitch qx).sub (h.pitch px))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.Rotor.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Rotor
