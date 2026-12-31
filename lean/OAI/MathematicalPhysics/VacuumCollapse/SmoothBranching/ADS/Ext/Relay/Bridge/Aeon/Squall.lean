module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Ramp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Mount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.Breeze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# Weather near the equator

We prepare transversality on polar covectors, the sensor calibration
estimates and a halo recovery argument for a sharp motion test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped D.Geo.Shore KArith RealLinear TrigBox

open scoped ZoomCalc.Fast

/-!
## Near-equatorial visibility

The two tests are against a ray tangent and a dual tile gradient. The
latter is a scalar multiple of the former up to a small absolute error.
The tested polar momentum has only a tiny radial component. Compare both
frequency-sheet slopes, after changing the polar chart back to the actual
ray point.
Also: equatorial meridian drop and accuracy of the radius comparison.
-/

section

open Ultra ZoomCalc

open Silo Stage Lantern Room Room.Zones DSL Stave

open AxK ZoomCalc.Cart
open scoped Matrix ZoomCalc.Ferry

variable [Zoom]

private lemma crudely (m : KMat 4 4) (h : ∀ i j, |m i j| ≤ 4) :
    |m.det| ≤ 10000 := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ (∏ _ : Fin 4, (4 : K)) ?_).trans ?_)
  · intro σ _
    rw [abs_mul, ← Int.cast_abs]
    simp only [Int.units_natAbs, Int.abs_eq_natAbs, Nat.cast_one, Int.cast_one, one_mul, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => h ..)
  · rw [Finset.card_univ,Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.factorial]

open ZoomCalc.BigZ

private lemma cart_small [GenericTheory] {m : KMat 4 4} {p : KV 4}
    (h : size m ≤ 4) (d : 1 ≤ |m.det|) (k : ∀ i, |(mᵀ *ᵥ p) i| ≤ 4) :
    size p ≤ 10000 := by
  apply size_vector_le_iff.mpr
  intro i
  have b : ∀ j l, |(mᵀ.updateCol i (mᵀ *ᵥ p)) j l| ≤ 4 := by
    intro j l
    rw [Matrix.updateCol_apply]
    split
    · exact k _
    · exact size_matrixK_le_iff.mp h _ _
  have z := crudely _ b
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.det_transpose,
    Pi.smul_apply, smul_eq_mul, abs_mul] at z
  exact (le_mul_of_one_le_left (abs_nonneg _) d).trans z

lemma mist {x : K} (h : High 0 x) : |x| ≤ 1e-20 := by
  have l := h.abs_lt (ExactPrice.real (show (1/10^20 : ℝ) ≠ 0 by positivity)).low
  rw [map_div₀, map_one, map_pow, map_ofNat, abs_of_pos (by positivity : (0 : K) < 1/10^20)] at l
  karith [l]

/-! ## Returning from Cartesian variables -/

/-- The whole bridge stays in good polar charts. -/
structure Air (q : KV 4) : Prop where
  lo : 2 ≤ q 2
  hi : q 2 ≤ 3.5
  lat : |q 3| ≤ 0.97

namespace Air

variable {q : KV 4} (e : Air q)
include e

lemma dom : q ∈ polarDom := by
  have : (2 : K) ≤ K.pi := by simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.two_le_pi
  exact ⟨by karith [e.lo], by karith [e.lat,this]⟩

lemma cos : 0.5 ≤ K.cos (q 3) := by
  have l {x : K} : |x| < 0.98 → 0.5 ≤ K.cos x := by
    ferry [x]
    intro x h
    trigbox [abs_le.mp h.le]
  exact l (by karith [e.lat])

lemma patch : q ∈ polarPatch (q 1) :=
  ⟨e.dom, by simpa using K.pi_pos⟩

variable [AxK.Theory]

lemma facing : 1 ≤ rot (-q 1) (polar q) 1 := by
  rw [← polar_shiftZ]
  change 1 ≤ q 2 * (K.cos (q 3) * K.cos (q 1 + -q 1))
  rw [add_neg_cancel, K.cos_zero, mul_one]
  exact (by karith : 1 ≤ (2:K) * 0.5).trans (mul_le_mul e.lo e.cos (by norm_num) e.dom.1.le)

lemma ahead {x} (h : High 0 (x - polar q)) : 0.1 ≤ rot (-q 1) x 1 := by
  have s : High 0 (rot (-q 1) x 1 - rot (-q 1) (polar q) 1) := by
    obtain ⟨l,r,h⟩ := h
    have z := price_rot (-q 1) h
    rw [← rotM_mulVec, Matrix.mulVec_sub, rotM_mulVec, rotM_mulVec] at z
    exact ⟨_,r,z.apply 1⟩
  karith [abs_le.mp (mist s), e.facing]

variable [GenericTheory]

lemma chart_high {x} (h : High 0 (x - polar q)) :
    High 0 (polarInv (q 1) x - q) := by
  have b := polarInv_lip (e.ahead h) (show 0.1 ≤ rot (-q 1) (polar q) 1 by karith [e.facing])
    (by rw [srad_polar e.dom]; karith [e.hi])
  rw [polarInv_polar e.patch] at b
  rw [← high_size]
  refine High.of_abs_le (((Price.ofNat 1000).mul_high (high_size.mpr h)).mono (by simp)) ?_
  rw [abs_of_nonneg (size_nonneg _)]
  exact b.trans (le_abs_self _)

omit [AxK.Theory] in
lemma jac_price {y} (h : High 0 (y - q)) : Price 0 (polarJac y) := by
  rw [← price_size]
  apply (Price.ofNat 4).of_abs_le
  rw [abs_of_nonneg (size_nonneg _)]
  refine (polar_jac_bound y ?_).trans (le_abs_self _)
  have r : |y 2 - q 2| ≤ 1e-20 := mist (h.apply 2)
  rw [abs_le]
  constructor <;> karith [abs_le.mp r,e.lo,e.hi]

variable [ArcTheory]

lemma jac_high {y} (hy : y ∈ polarDom) (h : High 0 (polar y - polar q)) :
    High 0 (polarJac y - polarJac q) := by
  let z := polarInv (q 1) (polar y)
  have t : polar y ∈ polarTarget (q 1) := lt_of_lt_of_le (by norm_num) (e.ahead h)
  have r : polarJac y = polarJac z := by
    have hz : z ∈ polarDom := (polarInv_maps t).1
    obtain ⟨k,v,l⟩ := (polar_eq_polar_iff hz hy).mp (polar_polarInv t)
    rw [l]
    simp [polarJac,AxK.shiftZ,K.sin_add_int_mul_two_pi _ v,K.cos_add_int_mul_two_pi _ v]
  rw [r]
  have g : High 0 (z - q) := e.chart_high h
  simpa using (hol_polarJac q).high_sub_disc (fun _ => e.jac_price) g (by simp) g

lemma k_high {y} (hy : y ∈ polarDom) (h : High 0 (polar y - polar q))
    {p p' : KV 4} (hp : Price 0 p) (w : High 0 (p' - p)) :
    High 0 ((polarJac y)ᵀ *ᵥ p' - (polarJac q)ᵀ *ᵥ p) := by
  apply High.sub_trans (b := (polarJac q)ᵀ *ᵥ p')
  · rw [← Matrix.sub_mulVec, ← Matrix.transpose_sub]
    obtain ⟨l,r,d⟩ := e.jac_high hy h
    exact (d.transposeZ.mulVec (by simpa using w.price.add hp : Price 0 p')).high (by simpa)
  · rw [← Matrix.mulVec_sub]
    obtain ⟨l,r,d⟩ := w
    exact ((e.jac_price (by simp)).transposeZ.mulVec d).high (by simpa)

end Air

structure Scope (k : KV 4) : Prop where
  time : k 0 ∈ Set.Icc (-0.194) (-0.191)
  angle : |k 1| ≤ 0.242
  depth : |k 2| ≤ 0.002
  tilt : |k 3| ≤ 0.974

lemma Air.scope [AxK.Theory] [GenericTheory] [ArcTheory] {q p} (e : Air q)
    (hp : Price 0 p) (h : Coupon.ask (polar q) p) :
    Scope ((polarJac q)ᵀ *ᵥ p) := by
  obtain ⟨y,hy,p',j,g,t,a,b,u⟩ := h
  let k := (polarJac q)ᵀ *ᵥ p
  let l := (polarJac y)ᵀ *ᵥ p'
  have r (i) : |l i - k i| ≤ 1e-20 := mist ((e.k_high hy j.sub_symm hp g.sub_symm).apply i)
  have s (i) : |k i| ≤ |l i| + 1e-20 := by
    karith [abs_sub_abs_le_abs_sub (k i) (l i),abs_sub_comm (l i) (k i),r i]
  change Scope k
  change |l 0 + _| ≤ _ at t
  change |l 1 + _| ≤ _ at a
  change |l 2| ≤ _ at b
  change |(|l 3|) - _| ≤ _ at u
  constructor
  · have : 1 / K.sqrt 27 ∈ Set.Icc (0.1924 : K) 0.1925 := by
      ferry []
      · trigbox []
      · exact (K.sqrt_pos.mpr (by norm_num)).ne'
    constructor <;> karith [this.1,this.2,abs_le.mp t,abs_le.mp (r 0)]
  · rw [abs_le]; constructor <;> karith [abs_le.mp a,abs_le.mp (r 1)]
  · karith [b,s 2]
  · have : K.sqrt (1 - 0.24^2) ≤ (0.972 : K) := by ferry []; trigbox []
    karith [this,abs_le.mp u,s 3]

lemma Scope.small [AxK.Theory] [GenericTheory] {q : KV 4} {p : KV 4}
    (h : Scope ((polarJac q)ᵀ *ᵥ p)) (e : Air q) :
    size p ≤ 10000 := by
  apply cart_small (polar_jac_bound q (by rw [abs_of_pos e.dom.1]; karith [e.hi]))
  · rw [det_polarJac, abs_neg]
    refine le_trans ?_ (le_abs_self _)
    have r := pow_le_pow_left₀ (by norm_num) e.lo 2
    karith [mul_le_mul r e.cos (by norm_num) (sq_nonneg _)]
  · intro i
    fin_cases i
    · rw [abs_le]
      change -4 ≤ ((polarJac q)ᵀ *ᵥ p) 0 ∧ ((polarJac q)ᵀ *ᵥ p) 0 ≤ 4
      constructor <;> karith [h.time.1, h.time.2]
    · exact h.angle.trans (by norm_num)
    · exact h.depth.trans (by norm_num)
    · exact h.tilt.trans (by norm_num)

/-- The polar velocity (we do not need to keep track of signs). -/
structure Passing (w : KV 4) : Prop where
  time : |w 0| ∈ Set.Icc 5.19 5.20
  angle : |w 1| ≤ 0.51
  depth : |w 2| ≤ 1
  tilt : |w 3| ≤ 0.87

private lemma times {a b c d : K} (h : |a| ≤ c) (g : |b| ≤ d) :
    |a*b| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)

private lemma crosses {x y z t : K}
    (a : |x| ∈ Set.Icc (0.191 * 5.19) (0.194 * 5.20))
    (b : |y| ≤ 0.242 * 0.51) (c : |z| ≤ 0.002 * 1)
    (d : |t| ≤ 0.974 * 0.87) :
    |x+y+z+t| ∈ Set.Icc 0.01 2 := by
  rw [add_assoc,add_assoc]
  have s := abs_add_le y (z+t)
  constructor
  · have r := abs_sub (x+(y+(z+t))) (y+(z+t))
    rw [add_sub_cancel_right] at r
    karith [a.1,b,c,d,s,abs_add_le z t,r]
  · karith [a.2,b,c,d,s,abs_add_le z t,abs_add_le x (y+(z+t))]

lemma Passing.cross {w k} (r : Passing w) (h : Scope k) :
    |k ⬝ᵥ w| ∈ Set.Icc 0.01 2 := by
  rw [dotProduct,Fin.sum_univ_four]
  refine crosses ?_ (times h.angle r.angle) (times h.depth r.depth) (times h.tilt r.tilt)
  rw [abs_mul]
  have p : |k 0| ∈ Set.Icc 0.191 0.194 := by
    rw [abs_of_neg (by karith [h.time.2])]
    constructor <;> karith [h.time.1,h.time.2]
  exact ⟨mul_le_mul p.1 r.time.1 (by norm_num) (abs_nonneg _),
    mul_le_mul p.2 r.time.2 (abs_nonneg _) (by norm_num)⟩

private lemma exact_both {x y : K} (h : |x| ∈ Set.Icc 0.01 2) (k : |9*y + x| ≤ 0.001) :
    ExactPrice 0 x ∧ ExactPrice 0 y := by
  have r := abs_sub (9*y+x) x
  rw [add_sub_cancel_right,abs_mul, abs_of_pos (by norm_num : (0:K)<9)] at r
  have l := abs_sub (9*y+x) (9*y)
  rw [add_sub_cancel_left,abs_mul, abs_of_pos (by norm_num : (0:K)<9)] at l
  have good (z : K) (a : 0.001 ≤ |z|) (b : |z| ≤ 2) : ExactPrice 0 z :=
    ⟨(Price.ofNat 2).of_abs_le (b.trans (le_abs_self _)), fun w => by karith [a,mist w]⟩
  exact ⟨good x (by karith [h.1]) h.2, good y (by karith [k,l,h.1]) (by karith [r,k,h.2])⟩

lemma Passing.looks [GenericTheory] [AxK.Theory] [ArcTheory] {w p q v b : KV 4}
    {g : KMat 4 4} (r : Passing w) (e : Air q)
    (vel : v = polarJac q *ᵥ w)
    (hp : Price 0 p) (h : Coupon.ask (polar q) p)
    (heal : Wholesome 1e-7 g)
    (symbol : size (9 • b + g *ᵥ v) ≤ 1e-20) :
    ExactPrice 0 (p ⬝ᵥ v) ∧ ExactPrice 0 (p ⬝ᵥ g⁻¹ *ᵥ b) := by
  have k := e.scope hp h
  apply exact_both
  · rw [vel,Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact r.cross k
  · have unit : IsUnit g.det := isUnit_iff_ne_zero.mpr (ne_of_lt (by karith [heal.det]))
    have t := abs_dotProduct_le_of_le (k.small e)
      (size_mulVec_le_of_le (size_matrixK_le_iff.mpr heal.inv_size) symbol)
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g unit, Matrix.one_mulVec,
      Matrix.mulVec_smul, dotProduct_add,dotProduct_smul,nsmul_eq_mul, Nat.cast_ofNat] at t
    exact t.trans (by norm_num)

/-! ## Equatorial meridian precision -/

namespace Meridian

omit [Zoom] in
lemma ready : Plate.eq.Ready := by
  constructor <;> norm_num [Plate.eq]

lemma span_zero : Plate.eq.spanK 0 = (0 : K) := by
  ferry [] via [Plate.Ready.span_reads]
  · rw [Plate.eq_span,lap_zero]
  · exact ready

lemma span {y : K} (h : |y| < 0.97) :
    |Plate.eq.spanK y| ∈ Set.Icc |y| (4*|y|) := by
  have b := ready.secLap h (by norm_num : |(0:K)| < 0.97)
  simpa only [span_zero, sub_zero, Set.mem_Icc] using b

private lemma quad {x : K} (b : |x| < 2.1) :
    coshK x - 1 ∈ Set.Icc (x^2/2) (2*x^2) := by
  have hx : |x| ≤ 100 := by karith [b]
  revert b
  ferry [x] via [cosh_reads]
  · intro x h
    wlog a : 0 ≤ x generalizing x
    · simpa using this (-x) (by simpa) (by rlinear [a])
    obtain ⟨t,k,q⟩ := secant (show 0 ≤ x/2 by positivity) (fun t _ => Real.hasDerivAt_sinh t)
    rw [Real.sinh_zero,sub_zero,sub_zero] at q
    have ct : t ∈ Set.Icc 0 1.05 := by rlinear [h,k]
    have eq : Real.cosh x - 1 = Real.cosh t ^2 * (x^2/2) := by
      conv_lhs => rw [← add_halves x, Real.cosh_add]
      have z := Real.cosh_sq_sub_sinh_sq (x/2)
      rw [q] at z ⊢
      karith [z]
    rw [eq]
    refine ⟨le_mul_of_one_le_left (by positivity) (one_le_pow₀ (Real.one_le_cosh _)), ?_⟩
    karith [mul_le_mul_of_nonneg_right (show Real.cosh t ^2 ≤ 4 by trigbox [ct]) (sq_nonneg x)]
  · norm_num
  · exact hx

lemma stretch {y : K} (h : |y| < 0.97) :
    coshK (Plate.eq.spanK y) - 1 ∈ Set.Icc (y^2/2) (32*y^2) := by
  have s : |Plate.eq.spanK y| < 2.1 := by
    rw [Plate.spanK,Plate.eq_start,map_zero,sub_zero]
    exact (lap_box ..).trans_lt (by norm_num)
  have c := quad s
  have l := sq_le_sq.mpr (span h).1
  have r := pow_le_pow_left₀ (abs_nonneg _) (span h).2 2
  rw [sq_abs,mul_pow,sq_abs] at r
  exact ⟨by karith [l,c.1],by karith [r,c.2]⟩

lemma orbit (a y : K) : Plate.eq.orbitK a y = ridgeK a y := by
  ferry [a,y] via [Plate.Ready.orbit_reads,ridge_reads]
  · exact Plate.eq_orbit
  · exact ready

private lemma pitch : K.real Plate.eq.pitch = (0.5 : K) := by ferry []; rfl

private lemma vel : K.real Plate.eq.vel = (0 : K) := map_zero _

lemma drop {y a : K} (h : |y| < 0.97) (l : 0 ≤ a) (u : a ≤ 0.26) :
    a - Plate.eq.orbitK a y ∈ Set.Icc (y^2/10) (16*y^2) := by
  rw [Plate.orbitK,Plate.trialK,pitch,vel]
  have g := stretch h
  have n : 0 ≤ 0.5 - a := by karith [u]
  constructor
  · karith [mul_le_mul (by karith [u] : 0.2 ≤ 0.5-a) g.1 (by positivity) n]
  · karith [mul_le_mul_of_nonneg_left g.2 n,mul_nonneg l (sq_nonneg y)]

lemma label {y R : K} (h : |y| < 0.97) (l : 0 ≤ R) (u : R ≤ 0.26) :
    |Plate.eq.labelK R y - R| ≤ 16*y^2 := by
  have t := ready.orbit_sub (Plate.eq.labelK R y) y R
  rw [ready.orbit_label] at t
  refine (le_mul_of_one_le_right (abs_nonneg _) (ready.stretchK h).1).trans ?_
  rw [← abs_of_pos (zero_lt_one.trans_le (ready.stretchK h).1), ← abs_mul, ← t]
  exact (abs_of_nonneg ((by positivity : 0 ≤ y^2/10).trans (drop h l u).1)).le.trans
    (drop h l u).2

/-- Both the meridian drop and the lap progress are measured quite
accurately even near the launch itself. -/
lemma drop_run {x q : KV 4} {σ ε : K} (sg : |σ| = 1) (hq : q ∈ Plate.eq.slab 0)
    (p : Plate.eq.Position σ ε q x) :
    q 2 - x 2 ∈ Set.Icc ((x 3)^2/10 - 4*ε) (16*(x 3)^2 + 4*ε) ∧
      |q 3| ≤ 4*|x 3|+ε := by
  have ab : |σ*x 3| = |x 3| := by rw [abs_mul,sg,one_mul]
  have sq : (σ*x 3)^2 = (x 3)^2 := by rw [← sq_abs (σ*x 3),ab,sq_abs]
  have h : |σ*x 3| < 0.97 := by karith [ab,p.latitude]
  constructor
  · have d := drop h (by karith [hq.1.1] : 0 ≤ q 2) (by karith [hq.1.2])
    rw [sq] at d
    have r : |Plate.eq.labelK (x 2) (σ*x 3) - q 2| ≤ ε := p.near (i:=2) (by decide)
    have f := congrArg abs (ready.orbit_sub (Plate.eq.labelK (x 2) (σ*x 3)) (σ*x 3) (q 2))
    have s := ready.stretchK h
    rw [ready.orbit_label, abs_mul, abs_of_pos (zero_lt_one.trans_le s.1)] at f
    have z := abs_le.mp (f.le.trans (mul_le_mul r s.2 (zero_le_one.trans s.1) ((abs_nonneg _).trans r)))
    constructor <;> karith [d.1,d.2,z]
  · have r : |Plate.eq.spanK (σ*x 3) - q 3| ≤ ε := p.near (i:=3) (by decide)
    rw [abs_sub_comm] at r
    karith [abs_sub_abs_le_abs_sub (q 3) (Plate.eq.spanK (σ*x 3)),r,ab,(span h).2]

lemma broad_lit {x : KV 4} (y : |x 3| ≤ 1e-6)
    (l : 0.086 ≤ x 2) (h : x 2 ≤ 0.244) :
    Plate.eq.lit 1 x := by
  have m : |x 3| < 0.97 := by karith [y]
  refine ⟨m, ?_, ?_⟩
  · change Plate.eq.labelK (x 2) (1*x 3) ∈ _
    rw [one_mul]
    have z := label m (by karith [l] : 0 ≤ x 2) (by karith [h])
    have g := pow_le_pow_left₀ (abs_nonneg _) y 2
    rw [sq_abs] at g
    constructor <;> karith [abs_le.mp z,l,h,g]
  · rw [Plate.eq_start,map_zero,zero_add]
    change |Plate.eq.spanK (1*x 3)| ≤ _
    rw [one_mul]
    karith [(span m).2,y]

end Meridian

end

/-!
## Depth calibration

Confirming visibility and distinguishing insignificant signals in the
aft sweep. Here we prepare the estimate that compares the equatorial top
sensor with launch information supplied by (unwrapping either wing of)
the last bridge of a pair of years. Cf. `Beam`.

* If we are already high (`Vane.Top`) and a signal is detected, the
  point is in the narrow collar. This uses only the ideal meridian
  approximation. Thus can use the precision comparison on the collar.
* Comparison also implies adequate clearance in appropriate depths
  (`Awash`); the sensor then reads a positive value, even for a third
  day below the top.

This file only asks for information about one bridge slot; the local
criteria are in `Signal`.
-/

section

open Ultra ZoomCalc

open Silo Stage Lantern Room Room.Zones DSL Stave

open Wind RSky
open Set (Icc)

variable [Zoom]

/-! ## Small spacings

Our uses here are away from the precision threshold; keep crude
explicit factors, even when `d` has positive valuation. -/

structure Fleck (d : K) : Prop where
  pos : 0 < d
  tiny : d ≤ 1e-20

namespace Fleck

variable {d : K} (f : Fleck d)
include f

lemma power (i : ℕ) : 0 < d^i := pow_pos f.pos _

lemma le (i : ℕ) (h : 0 < i) : d^i ≤ d :=
  (pow_le_pow_of_le_one f.pos.le (by karith [f.tiny]) h).trans (pow_one _).le

lemma split (i j : ℕ) (h : i < j) : d^j ≤ 1e-20 * d^i := by
  refine (pow_le_pow_of_le_one f.pos.le (by karith [f.tiny]) h).trans ?_
  rw [pow_succ', mul_le_mul_iff_left₀ (f.power _)]
  exact f.tiny

variable [Request] [Design] [Block]

lemma beam (x y : ℚ) (h : s x < s y := by eprice []) :
    d ^ s y ≤ 1e-20 * d ^ s x := f.split _ _ h

lemma hair (x : ℚ) (h : 0 < s x := by eprice []) :
    d ^ s x ∈ Icc 0 1e-20 := ⟨(f.power _).le,(f.le _ h).trans f.tiny⟩

lemma short (x y : ℚ) (h : s x * 2 < s y := by eprice []) :
    d ^ s y ≤ 1e-20 * (d ^ s x)^2 := by
  simpa only [pow_mul] using f.split _ _ h

end Fleck

def readout (d e : K) : K := min 30 (max (-70) (d / e - 50))

def Nook (q : KV 4) : Prop :=
  q 2 ∈ Icc 0.085 0.245 ∧ |q 3| ≤ 0.001

lemma readout_upper {a b r : K} (p : 0 < b) (l : -20 ≤ r) (h : a ≤ r*b) :
    readout a b ≤ r - 50 := by
  unfold readout
  kshore [l, (div_le_iff₀ p).mpr h]

lemma readout_high {a b : K} (p : 0 < b) (h : -60 ≤ readout a b) :
    -10*b ≤ a := by
  apply (le_div_iff₀ p).mp
  unfold readout at h
  kshore [h]

lemma readout_rise {a b r : K} (p : 0 < b) (l : r < 30) (h : (r+50)*b < a) :
    r < readout a b := by
  unfold readout
  kshore [l, (lt_div_iff₀ p).mpr h]

lemma mist_ratio {a b : K} {l : ℝ} (h : High l a) (k : Low l b) (p : 0 < b) :
    |a| ≤ 1e-20 * b := by
  rw [← div_le_iff₀ p, ← abs_of_pos p, ← abs_div]
  exact mist (by simpa using h.div k)

variable [Request] [Design] [Forecast] [Block] [Tube] [Grain]

abbrev score (b : Brochure) (t v : K) (q : KV 4) :=
  readout (floorD b v q) (floorE b t v q)

abbrev paths (i : Stick) (b : Brochure) (e : Bool) (v : K) :=
  (bulb i b e v).run

/-- Equatorial sensor criterion. 'Detection' cannot be a spurious
signal near or above radius `.24`. At poses near launch on the
positive wing we always read the sensor formula. -/
structure Signal (i : Stick) (dw : ℝ) (μ : K)
    (b : Brochure) (t : K) (sense : K → KV 4 → K) : Prop
    extends LitDay i dw μ b where
  eq : i.plate = .eq
  fleck : Fleck b.hall.d
  m : b.hall.m = b.hall.d ^ s 800
  tax : Taxed b t
  root {z} : Plate.eq.lit 1 z → ∀ v,
    foot i b v z ∈ Plate.eq.slab 0 ∧ paths i b false v (foot i b v z) = z
  local_score {q} : Nook q → ∀ v,
    sense v (paths i b false v q) = score b t v q
  detect {z v} :
    z 2 ∈ Icc (0.24 - b.hall.d ^ s 273) 1.3 → |z 3| ≤ 1.52 →
    -60 ≤ sense v z →
    ∃ e, ∃ q ∈ Plate.eq.slab 0, paths i b e v q 2 = z 2 ∧
      paths i b e v q 3 = z 3 ∧ sense v z = score b t v q

namespace Signal
variable {i : Stick} {dw : ℝ} {μ : K} {b : Brochure} {t : K} {sense : K → KV 4 → K}
variable (day : Signal i dw μ b t sense)
include day

variable {v : K} {z q : KV 4}
local notation "d" => b.hall.d

lemma drop (e : Bool) (s₀ : q ∈ Plate.eq.slab 0)
    (r : paths i b e v q 2 = z 2) (l : paths i b e v q 3 = z 3) :
    q 2 - z 2 ∈ Icc ((z 3)^2/10 - 4 * d ^ s 280) (16*(z 3)^2 + 4 * d ^ s 280) ∧
      |q 3| ≤ 4*|z 3| + d ^ s 280 := by
  obtain ⟨_,g⟩ := day.glow
  have m := g.shape e v
  rw [day.eq] at m
  rw [← r,← l]
  exact Meridian.drop_run (by rcases m.sign with h|h <;> rw [h] <;> simp) s₀ (m.pos s₀)

lemma narrow (v q) :
    |floorE b t v q| ≤ 1e-20 * d ^ s 273 :=
  mist_ratio ((day.toSeason.floorE_high day.tax v q).mono day.toSeason.past)
    (day.coins.d.pow _).low (day.fleck.power _)

lemma approx [GenericTheory] (v q) :
    |floorD b v q - (0.24 - q 2)| ≤ 2e-20 * d ^ s 273 := by
  have r := day.toSeason.floorD_approx v q
  rw [day.m] at r
  exact r.trans (by karith [day.fleck.beam 273 288,day.fleck.beam 273 800])

variable {a : Vane}

lemma close [GenericTheory] (match_d : a.d = d)
    (h : a.Top z) (sensed : -60 ≤ sense v z) : a.Collar z := by
  unfold Vane.Top Vane.Collar at *
  rw [match_d] at h ⊢
  obtain ⟨e,q,s₀,r,l,k⟩ := day.detect ⟨h.1,h.2.1⟩ h.2.2 sensed
  have bound : q 2 ≤ 0.24 + d ^ s 273 := by
    kshore [readout_high (day.toSeason.floorE_pos day.tax ..) (sensed.trans k.le),
      day.approx v q, day.narrow v q]
  have p := (day.drop e s₀ r l).1.1
  have m := day.fleck.beam 273 280
  constructor
  · kshore [bound,p,h.1,m,day.fleck.beam 271 273]
  · rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (day.fleck.power _).le),sq_abs]
    karith [bound,p,h.1,m,day.fleck.short 271 273,sq_nonneg (d ^ s 271)]

lemma bank (match_d : a.d = d) (h : a.Collar z) (v : K) :
    Bank i b v z := by
  unfold Vane.Collar at h
  rw [match_d] at h
  have p := day.fleck.hair 271
  have lt : Plate.eq.lit 1 z :=
    Meridian.broad_lit (by kshore [p,h.2]) (by kshore [p,h.1]) (by kshore [p,h.1])
  obtain ⟨k,r⟩ := day.root lt v
  have t := day.drop false k (congrFun r 2) (congrFun r 3)
  have m := day.fleck.beam 270.9 271
  have n := day.fleck.beam 270.9 280
  have g : (z 3)^2 ≤ |z 3| :=
    by rw [← sq_abs, pow_two]; exact mul_le_of_le_one_right (abs_nonneg _) (by kshore [p,h.2])
  have P : porch b (foot i b v z) :=
    ⟨by kshore [g,t.1,h,m,n],by kshore [t.2,h.2,m,n]⟩
  have tiny : d ^ s 270.9 ≤ 0.001 := by karith [(day.fleck.hair 270.9).2]
  exact ⟨k,r,P,lt,P.1.trans tiny,P.2.trans tiny⟩

lemma read (match_d : a.d = d) (h : a.Collar z) (v : K) :
    sense v z = score b t v (foot i b v z) := by
  have g := day.bank match_d h v
  have k : Nook (foot i b v z) := ⟨by kshore [g.start],g.aff⟩
  exact (congrArg (sense v) g.run.symm).trans (day.local_score k v)

lemma clears [GenericTheory] (match_d : a.d = d) (h : a.Awash v z) (low : ¬a.Top z) :
    19 < sense v z := by
  obtain ⟨l,r,y,_⟩ := h
  unfold Vane.Top at low
  rw [match_d] at r y low
  have n := day.fleck.hair 273
  have s₀ := day.fleck.hair 275
  have below : z 2 < 0.24 - d ^ s 273 :=
    lt_of_not_ge fun g => low ⟨g,by kshore [n,r],by kshore [s₀,y]⟩
  have lt : Plate.eq.lit 1 z :=
    Meridian.broad_lit (by kshore [s₀,y]) (by karith [l]) (by kshore [n,r])
  obtain ⟨k,E⟩ := day.root lt v
  let q := foot i b v z
  have t := day.drop false k (congrFun E 2) (congrFun E 3)
  have step : |q 2 - z 2| ≤ 0.01 * d ^ s 273 := by
    have g : (z 3)^2 ≤ d ^ s 275 := by
      rw [← sq_abs,pow_two]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by kshore [y,s₀])).trans y
    kshore [t.1,g,day.fleck.beam 273 275,day.fleck.beam 273 280]
  have T : Nook q :=
    ⟨by kshore [step,n,l,below],by kshore [t.2,y,s₀,day.fleck.hair 280]⟩
  rw [← congrArg (sense v) E, day.local_score T]
  apply readout_rise (day.toSeason.floorE_pos day.tax ..) (by norm_num)
  kshore [step,below,day.approx v q,day.narrow v q]

lemma collar_awash (match_d : a.d = d) (h : a.Awash v z) (k : a.Top z) : a.Collar z := by
  obtain ⟨_,r,y,_⟩ := h
  have g := k.1
  unfold Vane.Collar
  rw [match_d] at g r y ⊢
  exact ⟨by kshore [g,r,day.fleck.beam 271 273],
    by kshore [y,day.fleck.beam 271 275]⟩

end Signal

/-- Reading the sensor in two successive years. -/
structure Lookout (i : Stick) (c : Coupon) (μ ty tz : K)
    (sy sz : K → KV 4 → K) : Prop where
  left : Signal i c.dw μ c.y ty sy
  right : Signal i c.dw μ c.z tz sz
  agree : c.y.hall.d = c.z.hall.d
  year : Evolving c.dw μ c.y c.z
  abides : Abides i c.y c.z

namespace Lookout

variable {i : Stick} {c : Coupon} {μ ty tz : K} {sy sz : K → KV 4 → K}
variable (see : Lookout i c μ ty tz sy sz)
include see
variable {τ v : K} {z : KV 4}

local notation "b" => vane i c μ τ tz
local notation "q" => foot i c.z v z
local notation "r" => foot i c.y v z
local notation "w" => c.y.slip.width.wide

lemma surcharge : ExactPrice ((s 260 : ℝ) / s 800 * c.y.slip.fee.wide) tz := by
  rw [← see.year.lace.past_fee]
  exact see.right.tax.exact_price

lemma fee_small :
    |floorE c.z tz v q| ≤ 1e-20 * w := by
  have t := see.right.toSeason.floorE_high see.right.tax v q
  rw [see.year.lace.past_fee] at t
  exact mist_ratio t see.left.card.stamps.wide.low see.left.card.stamps.wide.pos

lemma pays (h : (b).a v z ≤ 56 * w) :
    let m := c.z.slip.width.wide + (b).a v z * tz
    0 ≤ m ∧ m ≤ 100 * floorE c.z tz v q := by
  have wp := see.right.card.stamps.wide.pos.le
  have hp := see.right.card.stamps.past.pos
  have a := see.right.toSeason.offset_nonneg v q
  have tax := see.right.tax.pos
  constructor
  · exact add_nonneg wp (mul_nonneg a tax.le)
  · rw [mul_comm _ tz]
    exact charge.pays hp tax a wp
      (h.trans (by rw [← see.year.lace.past]; karith [hp]))

variable [GenericTheory]

lemma safe (h : (b).Needed 0 v z) : sz v z ≤ -49.8 := by
  by_cases t : -60 ≤ sz v z
  · have k := see.right.close see.agree h.1 t
    rw [see.right.read see.agree k]
    have hz : floorD c.z v q ≤ 0 * floorE c.z tz v q := (h.2 k).trans (by rw [zero_mul,zero_mul])
    exact (readout_upper (see.right.toSeason.floorE_pos see.right.tax ..)
      (by karith) hz).trans (by karith)
  · kshore [t]

variable [ArcTheory] [IntegrationTheory]

lemma expenses (k : (b).Collar z) :
    |floorD c.z v q - floorD c.y v r| ≤ 1e-20 * w ∧
    |offset c.z v q - offset c.y v r| ≤ 1e-20 * w := by
  have B := see.left.bank rfl k v
  have C := see.right.bank see.agree k v
  have yr : High c.y.slip.fee.wide (q - r) := by
    rw [see.right.toLitDay.year_iff (v:=v) (e:=false) see.abides
      _ _ (see.year.newer.trans see.year.cost), B.run,C.run]
    · simp
    · rw [see.left.eq]; exact B.slab
    · rw [see.left.eq]; exact C.slab
  have pair := see.year.compare (v:=v) («w»:=v) (by simp) yr
  have stamp := see.left.card.stamps.wide
  exact ⟨mist_ratio pair.1 stamp.low stamp.pos,mist_ratio pair.2 stamp.low stamp.pos⟩

private lemma gauge {s₀} (n : 0 ≤ s₀) (h : (b).Needed s₀ v z) :
    sy v z ≤ s₀ + 1e-20 - 50 := by
  by_cases t : -60 ≤ sy v z
  · have k := see.left.close rfl h.1 t
    rw [see.left.read rfl k]
    refine readout_upper (see.left.toSeason.floorE_pos see.left.tax ..) (by karith [n]) ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (see.left.toSeason.floorE_ge see.left.tax ..)
      (by karith [n] : 0 ≤ s₀ + 1e-20))
    karith [abs_le.mp (see.expenses (v:=v) k).1,show floorD c.z v q ≤ s₀ * w from h.2 k]
  · kshore [t,n]

lemma early (h : (b).Needed 0.01 v z) : sy v z ≤ -49.8 :=
  (see.gauge (by karith) h).trans (by karith)

lemma needed (h : (b).Needed 53.6 v z) : sy v z ≤ 4 :=
  (see.gauge (by karith) h).trans (by karith)

lemma awash (h : (b).Awash v z) :
    1.1 < sy v z ∧ 19 < sz v z := by
  by_cases t : (b).Top z
  · have k := see.left.collar_awash rfl h t
    rw [see.left.read rfl k, see.right.read see.agree k]
    have goal : 51.9 * w ≤ floorD c.z v q ∧ offset c.z v q ≤ 0.001 * w := h.2.2.2 t
    have p := see.left.card.stamps.wide.pos
    constructor
    · apply readout_rise (see.left.toSeason.floorE_pos see.left.tax ..) (by karith)
      have e := see.left.toSeason.floorE_le see.left.tax v r
      have drift := see.expenses (v:=v) k
      karith [abs_le.mp drift.1,abs_le.mp drift.2,goal,e,p]
    · apply readout_rise (see.right.toSeason.floorE_pos see.right.tax ..) (by karith)
      karith [abs_le.mp (see.fee_small (v:=v) (z:=z)),p,goal.1]
  · exact ⟨lt_trans (by karith) (see.left.clears rfl h t),see.right.clears see.agree h t⟩

end Lookout

end

open Ultra ZoomCalc Silo Stage Lantern Room Room.Zones
open AxK
open Set (Icc)
open scoped ZoomCalc.Ferry

/-! ## Downwind at the equator

The capped latitude requirement must be preserved, not merely a
smallness estimate. Use monotonicity along the path, plus the switch
test. Once the latitude passes, the neighboring-radius requirement
then follows with room to spare from estimated depths.
-/

variable [Zoom]

private lemma sine_box {y : K} (h : |y| < 0.97) :
    K.sin y ∈ Icc (min 0 (Plate.eq.spanK y)) (max 0 (Plate.eq.spanK y)) ∧
      |y| ≤ 2 * |K.sin y| := by
  revert h
  ferry [y] via [Plate.Ready.span_reads]
  · intro y h
    rw [Plate.eq_span]
    have p : (0.5:ℝ) ∈ Icc (-0.501) 0.501 := by rlinear
    have yh := abs_le.mp h.le
    have z : (0:ℝ) ∈ Icc (-0.97) 0.97 := by rlinear
    have sec {a b : ℝ} (r : a ∈ Icc (-0.97) 0.97) (t : b ∈ Icc (-0.97) 0.97) (k : a ≤ b) :
        Real.sin b - Real.sin a ∈ Icc (0.5 * (b-a)) (b-a) := by
      obtain ⟨x,hx,q⟩ := secant k (fun x _ => Real.hasDerivAt_sin x)
      rw [q]
      exact ⟨mul_le_mul_of_nonneg_right (by trigbox [Set.Icc_subset_Icc r.1 t.2 hx]) (by rlinear [k]),
        mul_le_of_le_one_left (sub_nonneg.mpr k) (Real.cos_le_one x)⟩
    have l := lap_zero 0.5
    rcases le_total y 0 with s|s
    · rlinear [lap_strong p z yh s,sec yh z s,l,Real.sin_zero,s]
    · rlinear [lap_strong p yh z s,sec z yh s,l,Real.sin_zero,s]
  · exact Meridian.ready

private lemma sine_mono {x y : K} (hx : |x| < 0.97) (hy : |y| < 0.97) (h : x ≤ y) :
    K.sin x ≤ K.sin y := by
  rcases h.eq_or_lt with rfl|k
  · exact le_rfl
  revert hx hy k
  ferry [x,y]
  intro x y a b c
  exact (Real.strictMonoOn_sin (by rlinear [a,Real.two_le_pi])
    (by rlinear [b,Real.two_le_pi]) c).le

variable [Request] [Design] [Block]

def belt (d y : K) : Prop :=
  capped (|K.sin y| / d ^ s 270) 1

lemma belt_abs {d y : K} (f : Fleck d) (hy : |y| < 0.97) (k : belt d y) :
    |y| ≤ 4 * d ^ s 270 := by
  have z := (div_le_iff₀ (f.power _)).mp (k 2 (by norm_num))
  rw [map_ofNat] at z
  karith [(sine_box hy).2,z]

def pivot (d s₀ : K) := K.smoothTransition (0.5 + s₀ / d ^ s 270.5)

private lemma belt_in {d s₀ x y : K} (f : Fleck d)
    (hx : |x| < 0.97) (hy : |y| < 0.97)
    (p : |Plate.eq.spanK x - s₀| ≤ d ^ s 280)
    (w : (0 < pivot d s₀ ∧ x ≤ y) ∨ (pivot d s₀ < 1 ∧ y ≤ x))
    (tail : belt d y) : belt d x := by
  intro r hr
  have n := f.power (s 270)
  have g := (div_le_iff₀ n).mp (tail r hr)
  apply (div_le_iff₀ n).mpr
  have b := (sine_box hx).1
  have c := f.beam 270 270.5
  have a := f.beam 270 280
  rcases w with ⟨l,k⟩|⟨l,k⟩
  · have j : -0.5 * d ^ s 270.5 < s₀ := by
      apply (lt_div_iff₀ (f.power _)).mp
      by_contra! z
      exact l.ne' (K.smoothTransition.zero_of_nonpos (by karith [z]))
    kshore [sine_mono hx hy k,g,p,b,c,a,j,n,hr*n]
  · have j : s₀ < 0.5 * d ^ s 270.5 := by
      apply (div_lt_iff₀ (f.power _)).mp
      by_contra! z
      exact l.ne (K.smoothTransition.one_of_one_le (by karith [z]))
    kshore [sine_mono hy hx k,g,p,b,c,a,j,n,hr*n]

/-- A position within our polar bounds. -/
structure Haven (h : Hall K) (x : KV 4) : Prop where
  spin : h.s ≠ 0
  lo : 2 ≤ 3 + h.s * x 2
  hi : 3 + h.s * x 2 ≤ 3.5
  lat : |x 3| < 0.97

namespace Haven
variable {h : Hall K} {x : KV 4}
variable (H : Haven h x)
include H
local notation "pnt" => cart h.s x

omit [Request] [Design] [Block] in
lemma air : Air (physical h.s x) := ⟨H.lo,H.hi,H.lat.le⟩

variable [AxK.Theory]
section
omit [Request] [Design] [Block]

lemma rad : srad pnt = 3 + h.s * x 2 := srad_polar H.air.dom

lemma R : h.R pnt = x 2 := by
  unfold Hall.R
  change (srad pnt - 3) / h.s = x 2
  rw [H.rad, add_sub_cancel_left, mul_div_cancel_left₀ _ H.spin]

lemma cosine : ray pnt 3 = K.sin (x 3) := by
  change (srad pnt)⁻¹ * ((3 + h.s * x 2) * K.sin (x 3)) = _
  rw [H.rad,inv_mul_cancel_left₀ (ne_of_gt (by karith [H.lo]))]

lemma lat_eq : Zinc.lat pnt = K.sin (x 3) := by
  have lo : 2 ≤ Hall.radius pnt := H.rad.ge.trans' H.lo
  unfold Zinc.lat
  rw [max_eq_right lo, div_eq_inv_mul]
  exact H.cosine

variable [Grain]

private lemma dims :
    4 ≤ CapStage.lat Zinc.p pnt := by
  have t : sdir pnt 2 = K.sin (x 3) := H.cosine
  unfold CapStage.lat
  rw [t]
  have p : 0 < Zinc.p := by simpa using K.real_strictMono Grain.pos
  rw [le_div_iff₀ (sq_pos_of_pos p)]
  have k : (0.5:K)^2 ≤ K.cos (x 3)^2 :=
    pow_le_pow_left₀ (by karith) H.air.cos 2
  have z : Grain.p ≤ 0.1 := Grain.tiny.trans (by norm_num)
  unfold Zinc.p at *
  kshore [K.sin_sq_add_cos_sq (x 3),k,z*p,z]

lemma hood : ¬ CapStage.hood Zinc.p 0.625 pnt := by
  intro e
  kshore [H.dims, e 2 (by norm_num)]

variable [Peaks]

lemma peak : Peaks.peakK (ray pnt 3) = Zinc.peak pnt := by
  rw [Zinc.peak,H.lat_eq,H.cosine]

lemma cut : Zinc.cut pnt = Zinc.peak pnt - Zinc.p^30 := by
  have d : 4 ≤ (1 - Zinc.lat pnt^2) / Zinc.p^2 := by
    rw [show Zinc.lat pnt = sdir pnt 2 from H.lat_eq.trans H.cosine.symm]
    exact H.dims
  have k : 1 ≤ ((1 - Zinc.lat pnt^2) / Zinc.p^2 - 0.39^2) / (0.42^2 - 0.39^2) := by
    rw [le_div_iff₀ (by norm_num)]
    karith [d]
  simp only [Zinc.cut,Zinc.shape,Zinc.peak,Zinc.p]
  rw [min_eq_left k, max_eq_right zero_le_one, sub_self,mul_zero,mul_one,zero_add]

end

lemma crown_iff :
    pnt ∈ Panel.crown h ↔ belt h.d (x 3) ∧ capped (|x 2 - 0.24| / h.d ^ s 270) 1 := by
  simp only [Panel.crown,Set.mem_ofPred_eq,H.cosine,H.R,belt]

lemma near (f : Fleck h.d) (c : pnt ∈ Panel.crown h) :
    |x 3| ≤ 4 * h.d ^ s 270 :=
  belt_abs f H.lat (H.crown_iff.mp c).1

end Haven

/-- Belt preserved downwind. Both positions written in unwrapped
coordinates. -/
lemma sways {d : K} (f : Fleck d) {x y σ s₀ : K}
    (hx : |x| < 0.97) (hy : |y| < 0.97) (sg : σ = 1 ∨ σ = -1)
    (p : |Plate.eq.spanK (σ*x) - s₀| ≤ d ^ s 280)
    (w : (0 < pivot d s₀ ∧ σ*x ≤ σ*y) ∨ (pivot d s₀ < 1 ∧ σ*y ≤ σ*x))
    (tail : belt d y) : belt d x := by
  rcases sg with rfl|rfl
  · simpa using belt_in f (by simpa) (by simpa) p w (by simpa)
  have b (x : K) : belt d (-1*x) ↔ belt d x := by simp [belt, K.sin_neg]
  exact (b x).mp (belt_in f (by simpa) (by simpa) p w ((b y).mpr tail))

variable [Grain] [Peaks] [Mounts]

omit [Request] [Design] [Block] in
lemma peak_lower {y : K} (l : |y| < 0.96) :
    0.24 - Peaks.peakK (K.sin y) ≤ 16*y^2 := by
  have m : ridgeK 0.24 |y| ≤ Peaks.peakK (K.sin y) := by
    rw [Peaks.peakK,Mounts.eq]
    apply le_trans _ ((le_max_left ..).trans (le_max_left ..))
    change _ ≤ riseK _ _
    rw [riseK,crownYK_abs,crownYK_sine l]
    exact le_max_left ..
  have u := (Meridian.drop (by rw [abs_abs]; karith [l] : |(|y|)| < 0.97)
    (by norm_num : (0:K) ≤ 0.24) (by norm_num)).2
  rw [Meridian.orbit,sq_abs] at u
  karith [u,m]

/-- With the belt recovered, the radial test is easy. -/
lemma Haven.finish [AxK.Theory] {h : Hall K} {x : KV 4} (H : Haven h x)
    (f : Fleck h.d)
    (bounds : |Peaks.peakK (ray (cart h.s x) 3) - h.R (cart h.s x)| ≤ h.d ^ s 271.7)
    (upper : Zinc.peak (cart h.s x) ≤ 0.24)
    (k : belt h.d (x 3)) : cart h.s x ∈ Panel.crown h := by
  refine H.crown_iff.mpr ⟨k,fun r hr => ?_⟩
  have p := f.power (s 270)
  rw [div_le_iff₀ p]
  rw [← H.peak,H.cosine] at upper
  rw [H.R,H.cosine] at bounds
  have b := belt_abs f H.lat k
  have u := f.hair 270
  have pl := peak_lower (by karith [b,u.2] : |x 3| < 0.96)
  have m : (x 3)^2 ≤ 0.04*h.d^s 270 := by
    rw [← sq_abs,pow_two]
    exact (mul_le_mul (by karith [b,u.2] : |x 3| ≤ 0.01)
      b (abs_nonneg _) (by karith)).trans (by karith)
  kshore [bounds,upper,pl,m,f.beam 270 271.7,hr*p,p]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon
