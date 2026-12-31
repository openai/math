module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split.Peel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.More
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Transport and divergence for the disk split

* Reduction of the divergence settlement step to scalar primitives
  and frame data satisfying a system of identities.
* Verification of the frame identities in a straightened chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Divergence restoration by two transports

For the disk split. Compare ADS `tprivate`, splitting on the central
congruence. Use the following frame criterion, to restore a vector
density j as the divergence of a symmetric tensor density.

* Let V be the geodesic affine velocity.
* `dual` = four covectors F_i as rows; `field` = inverse frame,
  vector densities G_i as columns (related to Jacobi fields).
* For each i, we want V⊗G_i + G_i⊗V already to have divergence
  proportional to V, namely (coordinate divergence of G_i) ⋅ V.
* Likewise we want ρ V⊗V to have zero divergence, for ρ the
  transported volume density (`density`).
* With these identities, expand j along the frame. Modulate each
  mixed tensor by the V-primitive of the corresponding scalar.
  The remaining divergence error along V is then also addressed by
  scalar primitive, modulating the last tensor.

This is convenient also across periods and for sharp auxiliary
regularity: we need to transport only scalar quantities with no
rotation on the output.

This part is the use of these identities (the `Harps` criterion);
their derivation and the primitive constructions are separate.
-/

section

open ZoomCalc Filter Rotate
open scoped Matrix

variable [Zoom]

open Net

def trace (G : Flux) : Fn := fun z => ∑ j, grad (fun y => G y j) z j

def square (V : Flux) : Mat := fun z =>
  Matrix.vecMulVec (V z) (V z)

def mix (V G : Flux) : Mat := fun z =>
  Matrix.vecMulVec (V z) (G z) + Matrix.vecMulVec (G z) (V z)

structure Harp where
  V : Flux
  dual : Fin 4 → Flux
  field : Fin 4 → Flux
  density : Fn
  inverse : Fn
  /-- Possible propagation from primitive input to observation. -/
  reach : Here → Here → Prop

def Map.live (m : Map) (a : Pen) (z : Here) : Prop :=
  m.check z ∧ Ready m.l a (m.mer z)

def Harp.pure (H : Harp) : Mat := fun z => H.density z • square H.V z

/-- Frame criterion and scalar primitive operation. -/
structure Harps (c : Climate) (m : Map) (a : Pen) (H : Harp) : Prop where
  check_spot {z} : m.check z → m.spot z
  velocity : Vector c 0 H.V
  dual (i) : Vector c 0 (H.dual i)
  field (i) : Vector c 0 (H.field i)
  density : Scalar c 0 H.density
  inverse : Scalar c 0 H.inverse
  frame {z} : m.live a z → ∀ j : K4, ∑ i, (H.dual i z ⬝ᵥ j) • H.field i z = j
  cancel {z} : m.live a z → H.density z * H.inverse z = 1
  mixed {z} : m.live a z → ∀ i, divergence m.Γ (mix H.V (H.field i)) z =
    trace (H.field i) z • H.V z
  pure {z} : m.live a z → divergence m.Γ H.pure z = 0
  trans {x y z} : H.reach x y → H.reach y z → H.reach x z
  travel {y z} : m.spot y → m.spot z → H.reach y z → Travel m.l a (m.mer y) (m.mer z)
  primitive {p f} : Scalar c p f →
    ∃ g, Scalar c p g ∧
      (∀ z, m.live a z → H.V z ⬝ᵥ grad g z = f z) ∧
      ∀ z, m.spot z → Active g z → ∃ y, m.spot y ∧ H.reach y z ∧ Active f y

/-! ### Elementary flux calculus -/

def jac (G : Flux) : Mat := fun z => Matrix.of fun i => grad (fun y => G y i) z

theorem vmv (u v w : K4) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  funext _
  exact mul_comm ..

variable {c : Climate} {p q : ℝ} {V G : Flux} {z : Here}

theorem Vector.sq (h : Vector c 0 V) : Tensor c 0 (square V) where
  entry i j := ((h.entry i).mul (h.entry j)).mono (by rw [zero_add])
  jump e x := by
    unfold square
    rw [h.jump e, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  symm _ := Matrix.transpose_vecMulVec ..

theorem Vector.mixed (h : Vector c 0 V) (k : Vector c 0 G) : Tensor c 0 (mix V G) where
  entry i j := (((h.entry i).mul (k.entry j)).add ((k.entry i).mul (h.entry j))).mono
    (by rw [zero_add])
  jump e x := by
    simp only [mix, h.jump e, k.jump e, mul_add, add_mul, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  symm _ := by rw [Matrix.IsSymm, mix, Matrix.transpose_add,
    Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, add_comm]

theorem Vector.dot (h : Vector c 0 V) (k : Vector c p G) :
    Scalar c p (fun z => V z ⬝ᵥ G z) where
  toPaid := (Paid.sum fun i => (h.entry i).mul (k.entry i)).mono (by rw [zero_add])
  jump {v v' i} e x := by
    rw [h.jump e, k.jump e, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, i.orth, Matrix.one_mulVec]

variable [ArcTheory]

theorem Vector.jac_jump (h : Vector c p G) {v v' i} (e : c.jump v v' i) (x) :
    jac G (v', i.pos x) = i.m * jac G (v, x) * i.mᵀ := by
  suffices eq : jac G (v', i.pos x) * i.m = i.m * jac G (v, x) by
    rw [← eq, mul_assoc, i.orth', mul_one]
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let y : K4 := Pi.single k 1
  let col := i.m.col k
  change grad (fun z => G z j) (v', i.pos x) ⬝ᵥ col = ∑ r, i.m j r * grad (fun z => G z r) (v, x) k
  rw [← ((h.entry j).hasDir _ _).difZ]

  have hs : HasDifZ (fun u => ∑ r, i.m j r * G (v, u) r)
      x y (∑ r, i.m j r * grad (fun z => G z r) (v, x) k) := by
    apply HasDifZ.sum (f := fun u r => i.m j r * G (v, u) r)
    intro r _
    simpa only [zero_mul, zero_add] using
      (HasDifZ.const (i.m j r)).mul ((h.entry r).hasGrad (v, x) k)
  rw [← hs.difZ]
  refine difZ_congr_line (.of_forall fun t => ?_)
  have et : i.pos (x + t • y) = i.pos x + t • col := by
    rw [Iso.pos, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, add_right_comm]
    rfl
  dsimp only
  rw [← et, h.jump e]
  rfl

theorem Vector.scalar_trace (h : Vector c p G) :
    Scalar c (p-c.w) (trace G) where
  toPaid := .sum (fun j => (h.entry j).diff j)
  jump {v v' i} e x := by
    change (jac G (v', i.pos x)).trace = _
    rw [h.jac_jump e, Matrix.trace_mul_comm, ← mul_assoc, i.orth, one_mul]
    rfl

omit [ArcTheory] in
theorem div_of_inactive {S : Mat} (h : ¬ Active S z) (Γ) :
    divergence Γ S z = 0 := by
  have hz : S z = 0 := by_contra fun n => h (.of_ne n)
  funext i
  unfold divergence
  rw [hz]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  unfold grad
  rw [difZ_congr (g := fun _ => 0), difZ_const]
  exact (not_not.mp h).mono fun y e => by dsimp only; rw [e]; rfl

/-! ### Restoration -/

namespace Harps
variable {m : Map} {a : Pen} {H : Harp} (h : Harps c m a H)

def tail (G : Flux) (f : Fn) : Fn := fun z =>
  f z * trace G z + G z ⬝ᵥ grad f z

theorem scalar_tail {f} (g : Vector c 0 G) (s : Scalar c p f) :
    Scalar c (p-c.w) (tail G f) := by
  refine Scalar.add ?_ (g.dot s.gradient)
  rw [show p-c.w = p+(0-c.w) by abel]
  exact s.mul g.scalar_trace

omit [ArcTheory] in
theorem active_tail {f} (a : Active (tail G f) z) : Active f z := by
  change Active ((fun y => f y * trace G y) + (fun y => G y ⬝ᵥ grad f y)) z at a
  rcases a.add with a|a
  · exact a.of_zero (fun _ e => by rw [e, zero_mul])
  · exact Active.of_grad (a.of_zero (fun _ e => by rw [e, dotProduct_zero]))

include h

theorem one (i : Fin 4) {f} (s : Scalar c p f) :
    ∃ S, Tensor c (p-c.w) S ∧
      (∀ z, m.live a z → divergence m.Γ S z = f z • H.field i z) ∧
      ∀ z, m.spot z → Active S z → ∃ y, m.spot y ∧ H.reach y z ∧ Active f y := by
  obtain ⟨u, su, du, tu⟩ := h.primitive s
  obtain ⟨v, sv, dv, tv⟩ := h.primitive (h.inverse.mul (scalar_tail (h.field i) su))
  have bm := h.velocity.mixed (h.field i)
  have bp : Tensor c 0 H.pure := Tensor.smul h.density h.velocity.sq
  have tm := Tensor.mul su bm
  have tp := Tensor.mul sv bp
  refine ⟨_, (tm.mono (by linarith only [c.nonneg])).sub (tp.mono (by simp)), ?_, ?_⟩
  · intro z hz
    rw [tm.div_sub tp, Tensor.div_smul su bm, Tensor.div_smul sv bp, h.mixed hz, h.pure hz]
    rw [mix, Matrix.add_mulVec, vmv, vmv, Harp.pure, Matrix.smul_mulVec, square, vmv]
    rw [du z hz, dv z hz, ← mul_smul (H.density z), ← mul_assoc, h.cancel hz, one_mul, tail,
      add_smul, mul_smul, smul_zero, zero_add, ← add_assoc]
    exact add_sub_cancel_left ..
  · intro z hz a
    rcases a.sub with a|a
    · exact tu z hz a.smul.1
    · obtain ⟨y, hy, e, ay⟩ := tv z hz a.smul.1
      obtain ⟨x, hx, d, ax⟩ := tu y hy (active_tail ay.smul.2)
      exact ⟨x, hx, h.trans d e, ax⟩

theorem restore (size : Size m.l) {j} (b : Vector c p j)
    (aim : ∀ z, m.spot z → Active j z → Aim m.l a (m.mer z)) :
    ∃ S, Restores c m a p j S := by
  choose T t d path using fun i => h.one i ((h.dual i).dot b)
  have tail {z} (hz : m.spot z) (aT : Active (∑ i, T i) z) :
      ∃ y, m.spot y ∧ Active j y ∧ Travel m.l a (m.mer y) (m.mer z) := by
    obtain ⟨i, aT⟩ := aT.sum
    obtain ⟨y, hy, e, ay⟩ := path i z hz aT
    exact ⟨y, hy, ay.of_zero (fun _ e => by rw [e, dotProduct_zero]), h.travel hy hz e⟩
  refine ⟨_, (Tensor.sum t).mono (by linarith only [c.nonneg]), ?_, tail⟩
  intro z hz
  by_cases live : m.live a z
  · rw [Tensor.div_sum t]
    simp_rw [d _ z live]
    exact h.frame live (j z)
  have spot := h.check_spot hz
  have zj : j z = 0 := by
    by_contra ne
    exact live ⟨hz, (aim z spot (.of_ne ne)).ready size⟩
  rw [zj]
  refine div_of_inactive (fun aT => live ⟨hz, ?_⟩) _
  obtain ⟨y, hy, ay, moved⟩ := tail spot aT
  exact moved.ready size (aim y hy ay)

end Harps

theorem Film.setup {m : Map} (h : Film c m) (harps : ∀ a, ∃ H, Harps c m a H) :
    Setup c m where
  toFilm := h
  restore a b aim :=
    let ⟨_, k⟩ := harps a
    k.restore h.size b aim

end

/-!
## Divergence restorer: getting the frame identities from charts

Refer to the first part for the target identities. Here,

* check them in coordinates of an optical chart (affine last
  coordinate; last metric row closed);
* use tensor covariance and Piola to transfer to the original
  chart, for fields agreeing with the frame formulas locally.

This part also relates our workspace divergence with the
shared divergence notation (`divergence_eq`).
-/

open ZoomCalc Filter Rotate
open scoped Matrix

variable [Zoom]

open EE.Spot Cal

def connection (g : Mat) : Γs :=
  fun z => christ (freeze g z.1) z.2

theorem divergence_eq (g S : Mat) (s : ∀ z, (S z).IsSymm) (z : Here) :
    divergence (connection g) S z = divDen (freeze g z.1) (freeze S z.1) z.2 := by
  funext i
  unfold divergence divDen EE.divDen
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun y => S y i j) = fun y => S y j i from funext fun y => (s y).apply j i]
  rfl

namespace Straight
abbrev e : K4 := Pi.single 3 1

structure Coordinates (g : K4 → RM) (x : K4) : Prop extends IsMetricAt g x where
  closed (i j) : dm g x i 3 j = dm g x j 3 i
  null (i) : dm g x i 3 3 = 0

namespace Coordinates
variable [Cal.ZoomTheory] {g : K4 → RM} {x : K4} (h : Coordinates g x)
include h

theorem torsion (i j k) : christ g x i j k = christ g x i k j :=
  EE.christ_symm _ h.toIsMetricAt.jet.d_symm ..

theorem double (i j) :
    christ g x i 3 j + christ g x i j 3 = ((g x)⁻¹ * dm g x 3) i j := by
  rw [h.torsion i j, ← two_mul, christ, EE.christ_eq, Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [EE.christLow, h.closed j k, add_sub_cancel_right,
    (h.toIsMetricAt.jet.d_symm 3).apply k j, mul_left_comm, ← mul_assoc 2, EE.two_mul_half,
    one_mul]

theorem geodesic (i) : christ g x i 3 3 = 0 := by
  have eq := h.double i 3
  rw [Matrix.mul_apply, Finset.sum_eq_zero] at eq
  · exact add_self_eq_zero.mp eq
  · intro k _
    rw [(h.toIsMetricAt.jet.d_symm 3).apply 3 k, h.closed 3 k, h.null, mul_zero]

theorem null_div :
    divDen g (fun _ => Matrix.vecMulVec e e) x = 0 := by
  funext i
  simp only [divDen, EE.divDen, dm, Matrix.of_apply, D_const, Finset.sum_const_zero, zero_add,
    Matrix.vecMulVec_apply]
  simp [e, Pi.single_apply, h.geodesic]

theorem transport {G : K4 → K4} {b : K4} (n : niceV G x)
    (fixed : ∀ᶠ y in hood x, g y *ᵥ G y = b) :
    dv G x 3 + ((g x)⁻¹ * dm g x 3) *ᵥ G x = 0 := by
  have eq : dm g x 3 *ᵥ G x + g x *ᵥ dv G x 3 = 0 := by
    funext i
    have k : D 3 (fun y => ∑ j, g y i j * G y j) x = 0 := by
      rw [← D_const (x := x) 3 (b i)]
      exact (D_congr (nice_const _) (fixed.mono fun _ e => congrFun e.symm i) _).symm
    simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, dv, dm, Matrix.of_apply, Pi.zero_apply,
      D_sum (f := fun y j => g y i j * G y j)
      (fun j => (h.nice i j).mul (n j)), D_mul (h.nice i _) (n _),
      Finset.sum_add_distrib] using k
  have unit := Matrix.nonsing_inv_mul _ h.det_ne.isUnit
  rw [add_comm]
  simpa only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec, unit,
    Matrix.one_mulVec] using congrArg ((g x)⁻¹ *ᵥ ·) eq

theorem mixed_div {G : K4 → K4} {b : K4} (n : niceV G x)
    (fixed : ∀ᶠ y in hood x, g y *ᵥ G y = b) :
    divDen g (fun y => EE.sym e (G y)) x = div G x • e := by
  funext i
  unfold divDen EE.divDen
  have deriv j :
      dm (fun y => EE.sym e (G y)) x j j i =
        e j * dv G x j i + dv G x j j * e i := by
    simp only [dm, dv, EE.sym, Matrix.of_apply]
    rw [D_add ((nice_const _).mul (n i)) ((n j).mul (nice_const _)),
      D_mul (nice_const _) (n i), D_mul (n j) (nice_const _)]
    simp only [D_const, zero_mul, mul_zero, zero_add, add_zero]
  have coeff :
      (∑ a, ∑ b, christ g x i a b * EE.sym e (G x) a b) =
      (((g x)⁻¹ * dm g x 3) *ᵥ G x) i := by
    simp only [EE.sym, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
      Matrix.mulVec, dotProduct, ← h.double, add_mul]
    rw [Finset.sum_comm]
    simp [e, Pi.single_apply]
  simp_rw [deriv]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, coeff, add_right_comm]
  rw [show ∑ j, e j * dv G x j i = dv G x 3 i by simp [e, Pi.single_apply]]
  rw [← Pi.add_apply, h.transport n fixed, Pi.zero_apply, zero_add]
  rfl

end Coordinates

/-- Agreement of the harp coefficients at one point of a chart. -/
structure Resonates (H : Harp) (g : Mat) (J : RM) (z : Here) : Prop where
  chart_det : J.det ≠ 0
  metric_det : (g z).det ≠ 0
  velocity : H.V z = J *ᵥ e
  dual (i j) : H.dual i z j = J.det * (Jᵀ * g z) i j
  field (i j) : H.field i z j = J.det⁻¹ * (Jᵀ * g z)⁻¹ j i
  density : H.density z = J.det⁻¹
  inverse : H.inverse z = J.det

namespace Resonates

variable {H : Harp} {g : Mat} {J : RM} {z : Here}
  (r : Resonates H g J z)
include r

theorem cancel : H.density z * H.inverse z = 1 := by
  rw [r.density, r.inverse, inv_mul_cancel₀ r.chart_det]

theorem det : IsUnit (Jᵀ * g z).det := by
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact r.chart_det.isUnit.mul r.metric_det.isUnit

theorem column (i) :
    J.det • H.field i z = (Jᵀ * g z)⁻¹ *ᵥ Pi.single i 1 := by
  rw [Matrix.mulVec_single_one]
  funext j
  rw [Pi.smul_apply, smul_eq_mul, r.field, ← mul_assoc, mul_inv_cancel₀ r.chart_det, one_mul]
  rfl

theorem fixed (i) :
    EE.pull J (g z) *ᵥ (J.det • (J⁻¹ *ᵥ H.field i z)) = Pi.single i 1 := by
  rw [← Matrix.mulVec_smul, r.column, EE.pull, Matrix.mulVec_mulVec, mul_assoc,
    Matrix.mul_nonsing_inv _ r.chart_det.isUnit, mul_one, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ r.det, Matrix.one_mulVec]

theorem frame (w) : ∑ i, (H.dual i z ⬝ᵥ w) • H.field i z = w := by
  have eq : (Jᵀ * g z)⁻¹ *ᵥ (Jᵀ * g z) *ᵥ w = w := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ r.det, Matrix.one_mulVec]
  apply Eq.trans _ eq
  funext j
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, r.dual, mul_assoc, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, r.field, mul_mul_mul_comm, mul_inv_cancel₀ r.chart_det,
    one_mul, mul_comm]

theorem last : J⁻¹ *ᵥ H.V z = e := by
  rw [r.velocity, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ r.chart_det.isUnit,
    Matrix.one_mulVec]

end Resonates

structure String (H : Harp) (g : Mat) (v : Param) (X : K4 → K4) (x : K4) : Prop where
  metric : IsMetricAt (freeze g v) (X x)
  chart : IsChartAt X x
  straight : Coordinates (pull X (freeze g v)) x
  resonates : ∀ᶠ y in hood x, Resonates H g (EE.Spot.jac K X y) (v, X y)

private theorem div_congr {g R S : K4 → RM} {x : K4}
    (h : R =ᶠ[hood x] S) : divDen g R x = divDen g S x := by
  have d : dm R x = dm S x := by
    ext i j k
    simp only [dm, Matrix.of_apply, D_zoom]
    exact difZ_congr (h.mono fun y hp => congrArg (fun M : RM => M j k) hp) _
  rw [divDen, d, show R x = S x from eq_of_eventuallyEq_nhdsZ h]
  rfl

namespace String

variable {H : Harp} {g : Mat} {v : Param} {X : K4 → K4} {x : K4} (s : String H g v X x)
include s

theorem center : Resonates H g (EE.Spot.jac K X x) (v, X x) := by
  have t := of_eventually_nhdsZ s.resonates
  exact t

variable [Cal.ZoomTheory] [EE.Theory] {c : Climate} {p : ℝ}

private theorem push {T} (t : Tensor c p T) {S} (h : pullDen X (freeze T v) =ᶠ[hood x] S) :
    (EE.Spot.jac K X x).det • divergence (connection g) T (v, X x) =
      EE.Spot.jac K X x *ᵥ divDen (pull X (freeze g v)) S x := by
  have n : niceM (freeze T v) (X x) :=
    fun i j => (t.entry i j).atSlice (v, X x)
  rw [divergence_eq _ _ t.symm]
  exact (s.chart.divDen_push s.metric n).symm.trans (congrArg _ (div_congr h))

theorem pure (vel : Vector c 0 H.V) (density : Scalar c 0 H.density) :
    divergence (connection g) H.pure (v, X x) = 0 := by
  have h : pullDen X (freeze H.pure v) =ᶠ[hood x] (fun _ => Matrix.vecMulVec e e) :=
    s.resonates.mono fun y r => by
      simp only [pullDen, freeze, Harp.pure, square, mul_smul_comm, smul_mul_assoc, smul_smul,
        r.density, mul_inv_cancel₀ r.chart_det, one_smul,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, r.last]
  apply smul_right_injective _ s.center.chart_det
  dsimp only
  rw [s.push (T := H.pure) (Tensor.smul density vel.sq) h,
    s.straight.null_div, Matrix.mulVec_zero, smul_zero]

theorem mixed (i) (vel : Vector c 0 H.V) (f : Vector c 0 (H.field i)) :
    divergence (connection g) (mix H.V (H.field i)) (v, X x) =
      trace (H.field i) (v, X x) • H.V (v, X x) := by
  let G := freeze (H.field i) v
  let L := EE.Spot.jac K X
  let Y := fun y => (L y).det • ((L y)⁻¹ *ᵥ G (X y))
  have n : niceV G (X x) := fun j => (f.entry j).atSlice (v, X x)
  have u : niceV Y x :=
    ((s.chart.frame.inv.mulVec ((Fiber.repV n).comp s.chart.nice)).smul
      s.chart.frame.rep.det).nice
  have fixed : ∀ᶠ y in hood x, pull X (freeze g v) y *ᵥ Y y = Pi.single i 1 :=
    s.resonates.mono (fun _ r => r.fixed _)
  have h : pullDen X (freeze (mix H.V (H.field i)) v) =ᶠ[hood x] (fun y => EE.sym e (Y y)) :=
    s.resonates.mono fun y r => by
      change _ = Matrix.vecMulVec e (Y y) + Matrix.vecMulVec (Y y) e
      simp only [pullDen, freeze, mix, mul_add, add_mul, Matrix.mul_vecMulVec,
        Matrix.vecMulVec_mul, Matrix.vecMul_transpose, r.last, Y, L, G,
        Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_add]
  have eq : div Y x = (L x).det * trace (H.field i) (v, X x) :=
    s.chart.div_pull n
  apply smul_right_injective _ s.center.chart_det
  dsimp only
  rw [s.push (vel.mixed f) h, s.straight.mixed_div u fixed, Matrix.mulVec_smul,
    eq, mul_smul, s.center.velocity]

end String
end Straight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split
