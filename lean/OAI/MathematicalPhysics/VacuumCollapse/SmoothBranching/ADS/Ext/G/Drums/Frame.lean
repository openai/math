module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Frame and rigid covariance

Here we plug polar-coordinate regularity into the algebra of the empty frame;
derive the regularity needed for it in the supporting estimates; and handle
rigid motions for the frame and for the nonlinear equations.

See `Rigid` (conventions and frame contract), `Ground` (the algebra),
`API` (reduction contract including rigid covariance).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped TensorLinear

open ZoomCalc AxK Cal Site
open scoped Matrix Accounting

variable [Zoom] {S : Site}

/-! ## Round coordinates -/

theorem half_price : ExactPrice 0 (K.pi / 2) := by
  simpa only [map_div₀, map_ofNat, K.pi] using
    ExactPrice.real (c := Real.pi / 2) (by positivity)

theorem wall_around {x} (h : z x = 0) : x ∈ Around := by
  change High 0 (z x)
  rw [h]
  exact High.zero

theorem around_def {x} : x ∈ Around ↔ High 0 (srad x - K.pi / 2) := by
  rw [← neg_sub]
  exact high_neg_iff.symm

theorem around_low {x} (h : x ∈ Around) : Low 0 (srad x) := by
  simpa using half_price.low.add (around_def.mp h)

theorem around_price {x} (h : x ∈ Around) : Price 0 (srad x) := by
  simpa using half_price.price.add (around_def.mp h).price

theorem sin_high {p : ℝ} {r t : K} (h : High p (r-t)) : High p (r.sin - t.sin) :=
  let ⟨q,l,h⟩ := h
  ⟨q,l,h.sin_sub⟩

theorem around_sin {x} (h : x ∈ Around) : Low 0 (K.sin (srad x)) := by
  simpa using ExactPrice.one.low.add (sin_high (around_def.mp h))

section
variable [AxK.Theory]

theorem srad_high {p : ℝ} {x y : KV 4} (h : y ∈ disc p x) : High p (srad y - srad x) :=
  let ⟨q,l,h⟩ := h
  ⟨q,l,price_srad_sub h⟩

theorem z_high {p : ℝ} {x y : KV 4} (h : y ∈ disc p x) : High p (z y - z x) := by
  rw [z, z, sub_sub_sub_cancel_left, ← neg_sub]
  exact (srad_high h).neg

theorem around_disc {x} (h : x ∈ Around) : disc 0 x ⊆ Around := by
  intro y g
  simpa [Around] using (z_high g).add h

theorem unit {x} (h : 0 < srad x) : sdir x ⬝ᵥ sdir x = 1 := by
  simpa only [sdir, dotProduct, dr, Fin.sum_univ_succ (n := 3), ktx_zero, ktx_succ,
    zero_mul, zero_add] using dr_dot_self h

variable [ArcTheory] [ElemTheory]

theorem round_disc {p q r : ℝ} {x} {d : Drum K} (w : 0 ≤ p)
    (rq : q ≤ p) (h : ExactPrice q (srad x))
    (sr : r ≤ p) (g : ExactPrice r (K.sin (srad x)))
    (e : d.rate ≠ 0) :
    Round d (disc p x) := by
  have rh := hol_srad (h.low.mono rq)
  have rm : Set.MapsTo srad (disc p x) (disc 0 (srad x)) :=
    fun _ hy => (srad_high hy).mono w
  have sh := (hol_sin _).comp rh rm
  have rp y (hy : y ∈ disc p x) : ExactPrice q (srad y) := by
    simpa using h.add ((srad_high hy).mono rq)
  have sp y (hy : y ∈ disc p x) : ExactPrice r (K.sin (srad y)) := by
    simpa using g.add ((sin_high (srad_high hy)).mono sr)
  have pos y hy := (srad_nonneg y).lt_of_ne (Ne.symm (rp _ hy).ne_zero)
  have diff y hy i :=
    ((rh.atZ ⟨p,(disc_eq hy).subset⟩).hasDifZ _).congr_value (D_srad (pos y hy) i)
  exact ⟨fun hy => ⟨pos _ hy, (sp _ hy).ne_zero, e⟩,
    rh, rh.inv rp, sh, (hol_cos _).comp rh rm, sh.inv sp,
    fun hy => unit (pos _ hy), fun hy => D_srad (pos _ hy),
    fun hy i => (diff _ hy i).sin.difZ, fun hy i => (diff _ hy i).cos.difZ⟩

theorem hasRound : HasRound := by
  intro d x h
  obtain ⟨p,hp⟩ := exists_exact h.radius.ne'
  obtain ⟨q,hq⟩ := exists_exact h.sin
  exact ⟨_, round_disc (le_max_left 0 (max p q))
    (le_max_of_le_right (le_max_left ..)) hp
    (le_max_of_le_right (le_max_right ..)) hq h.rate⟩

theorem around_round {d : Drum K} (e : d.rate ≠ 0) {x} (h : x ∈ Around) :
    Round d (disc 0 x) :=
  round_disc le_rfl le_rfl ⟨around_price h, around_low h⟩
    le_rfl ⟨.sin _, around_sin h⟩ e

end

/-! ## The empty fields are velvet on the ribbon -/

def plain : Drum K := ⟨1,0⟩

theorem framed_plain : plain.Framed := by
  refine ⟨one_ne_zero, Price.one, ?_, Price.zero⟩
  simpa [plain] using Price.one (A := K)

namespace Ribbon

section
variable [AxK.Theory]

theorem radius : Velvet srad :=
  ⟨(show LiftsOn srad Set.univ from ⟨_,model_srad⟩).mono (Set.subset_univ _),
    around_price, fun h => hol_srad (around_low h)⟩

theorem depth : Velvet z := (Velvet.const half_price.price).sub radius

theorem space : Velvet (fun x : KV 4 => ksp x) :=
  .pi fun i => ⟨.apply LiftsOn.id _, fun h => price_srad_iff.mp (around_price h) i,
    fun _ => Ground.hol_coord _ i⟩

variable [ElemTheory] [ArcTheory]

theorem radiusInv : Velvet (fun x => (srad x)⁻¹) where
  lift := radius.lift.inv (fun _ h => (around_low h).ne_zero)
  price h := by simpa using (around_low h).inv
  hol h := (around_round framed_plain.ne h).radiusInv

theorem direction : Velvet sdir := radiusInv.smul space

theorem sin : Velvet (fun x => K.sin (srad x)) :=
  ⟨radius.lift.sin, fun _ => .sin _, fun h => (around_round framed_plain.ne h).sin⟩

theorem cos : Velvet omega :=
  ⟨radius.lift.cos, fun _ => .cos _, fun h => (around_round framed_plain.ne h).cos⟩

theorem sinInv : Velvet (fun x => (K.sin (srad x))⁻¹) where
  lift := sin.lift.inv (fun _ h => (around_sin h).ne_zero)
  price h := by simpa using (around_sin h).inv
  hol h := (around_round framed_plain.ne h).sinInv

theorem basic {k : Kit} (h : k.d.Framed) {v} (g : Basic v) : Velvet (v k) := by
  cases g with
  | rate => exact .const h.rate
  | rate_inv => exact .const h.rate_inv
  | spin => exact .const h.spin
  | sdir i => exact direction.apply i
  | srad => exact radius
  | srad_inv => exact radiusInv
  | omega => exact cos
  | sin => exact sin
  | sin_inv => exact sinInv

end

def site : Site := ⟨Around, Subtype.val, fun _ => 0⟩

theorem rat_price (q : ℚ) : Price 0 (algebraMap ℚ K q) := by
  simpa using Price.real (q : ℝ)

section
variable [AxK.Theory] [ElemTheory] [ArcTheory] {d : Drum K} (h : d.Framed)

def ground (h : d.Framed) : Ground site :=
  ⟨fun _ => d, fun o => around_round h.ne o.2⟩

theorem static {u} (g : (ground h).Static u) :
    ∃ f : KV 4 → K, Velvet f ∧ ∀ p : site.Point, p.ev u = f p.x := by
  induction g with
  | @base v hv =>
    exact ⟨v ⟨d,0,0⟩, basic h hv, (ground h).ev_base hv⟩
  | rat q => exact ⟨_, .const (rat_price q), fun p => p.coeff q⟩
  | add _ _ ia ib =>
    obtain ⟨f,hf,ef⟩ := ia
    obtain ⟨g,hg,eg⟩ := ib
    exact ⟨_, hf.add hg, fun p => by reading [ef,eg]⟩
  | neg _ ia =>
    obtain ⟨f,hf,ef⟩ := ia
    exact ⟨_, hf.neg, fun p => by reading [ef]⟩
  | mul _ _ ia ib =>
    obtain ⟨f,hf,ef⟩ := ia
    obtain ⟨g,hg,eg⟩ := ib
    exact ⟨_, hf.mul hg, fun p => by reading [ef,eg]⟩

theorem certify {u} (g : (ground h).fixed.cost 0 u)
    {f : KV 4 → K} (e : ∀ p : site.Point, p.ev u = f p.x) : Velvet f := by
  obtain ⟨F,hF,q⟩ := static h g
  have c : Around.EqOn F f := fun x hx =>
    let p : site.Point := ⟨⟨x,hx⟩,x,mem_disc_self⟩
    (q p).symm.trans (e p)
  exact ⟨hF.lift.congr c, fun hx => c hx ▸ hF.price hx,
    fun hx => (hF.hol hx).congr (c.mono (around_disc hx))⟩

theorem velvet : RibbonVelvet :=
  let k := framed_plain
  let b := ground k
  {
    disc_subset := around_disc
    radius := radius
    radius_inv := radiusInv
    depth := depth
    scale := cos
    sin := sin
    sin_inv := sinInv
    direction := direction
    dr := .pi fun i =>
      certify k (b.fixed_radial i) (fun p => b.ev_radial p i)
    tangent := .pi fun l => .pi fun i =>
      certify k (b.fixed_tang l i) (fun p => b.ev_tang p l i)
    roundQ := .matrix fun l m =>
      certify k (b.fixed_Q l m) (fun p => b.ev_Q p l m)
    X := .pi fun a =>
      certify k (b.fixed_X a) (fun p => b.ev_X p a)
  }

include h in
theorem framed : d.FramedVelvet :=
  let b := ground h
  {
    toRibbonVelvet := velvet
    regularAt := fun hx => (around_round h.ne hx).loc mem_disc_self
    tick := .pi fun i =>
      certify h (b.fixed_tick i) (fun p => b.ev_tick p i)
    dangle := .matrix fun l i =>
      certify h (b.fixed_angle l i) (fun p => b.ev_angle p l i)
    blank := .matrix fun i j =>
      certify h (b.fixed_blank i j) (fun p => b.ev_blank p i j)
    blank_inv := .matrix fun i j =>
      certify h (b.fixed_inv i j) (fun p => b.ev_inv p i j)
    coframe := .pi fun i => .pi fun a =>
      certify h (b.fixed_E i a) (fun p => b.ev_E p i a)
    gamma := .pi fun k => .pi fun i => .pi fun j =>
      certify h (b.fixed_lc k i j) (fun p => b.ev_lc p k i j)
  }

end

theorem dif [ArcTheory] [TransferTheory] [FilterTheory] [AxK.Theory]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : KV 4 → A} {v : KV 4 → KV 4} (hf : Velvet f) (hv : Velvet v) :
    Velvet (fun x => difZ f x (v x)) where
  lift := by
    have m := (hf.lift.difZ_local (fun _ h => ⟨around_disc h, hf.hol h⟩)).comp
      (.pair LiftsOn.id hv.lift) (fun _ h => ⟨h,trivial⟩)
    exact m
  hol h := by
    have m := ((hf.hol h).hol_difZ (.disc ..)).comp
      (.pair Hol.id (hv.hol h)) (fun _ h => ⟨h,trivial⟩)
    exact m
  price h := by
    simpa only [zero_add, sub_zero] using
      (hf.hol h).price_difZ_disc (fun _ g => hf.price (around_disc h g)) mem_disc_self (hv.price h)

end Ribbon

/-! ## Rigid motions of the frame -/

namespace Motion

open Wall
variable (R : Rigid) (d : Drum K) (x : KV 4)

theorem dt_fix : R.mat4 *ᵥ dt = dt := by
  rw [show dt = ktx 1 0 by exact ext4 rfl rfl rfl rfl]
  simp [R.mat4_mulVec]

theorem time : R.mat4 *ᵥ d.dtime = d.dtime := by
  rw [show d.dtime = ktx d.rate 0 by exact ext4 rfl rfl rfl rfl]
  simp [R.mat4_mulVec]

theorem axis_eq : axis x = ktx 0 (rotGen *ᵥ ksp x) := by
  rw [axis]
  have : rotGen *ᵥ ksp x = vec3 (-x 2) (x 1) 0 := by
    apply vecExt3 <;>
      simp [Matrix.mulVec, dotProduct, rotGen, Fin.sum_univ_three, ksp_apply]
  rw [this]
  exact ext4 rfl rfl rfl rfl

theorem tick_eq : tick d (R.φ x) = R.mat4 *ᵥ tick d x := by
  simp only [tick, Matrix.mulVec_smul, Matrix.mulVec_sub, dt_fix]
  simp [axis_eq, R.mat4_mulVec, Matrix.mulVec_mulVec, R.comm]

theorem q_eq : roundQ (R.φ x) * R.ortho = R.ortho * roundQ x := by
  simp [roundQ, R.sdir_φ, sub_mul, mul_sub, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

theorem tang_eq : Drum.angularBasis (R.φ x) * R.mat4 = R.ortho * Drum.angularBasis x := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero => simp [Drum.angularBasis, tangent, Rigid.mat4]
  | succ j =>
    simp [Drum.angularBasis, tangent, Rigid.mat4]
    tensor_linear [q_eq R x]

theorem angle_succ (i j : i3) : d.dangle x i j.succ = roundQ x i j / srad x := by
  simp [Drum.dangle, Drum.dangleAlg, roundQ]

theorem angle_zero (i) : d.dangle x i 0 = (d.turn *ᵥ sdir x) i := rfl

theorem angle : d.dangle (R.φ x) * R.mat4 = R.ortho * d.dangle x := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero =>
    simp [Rigid.mat4, angle_zero, R.sdir_φ, Matrix.mulVec_mulVec, ← R.comm_turn]
    rw [← Matrix.mulVec_mulVec]
    rfl
  | succ j =>
    simp [Rigid.mat4, angle_succ]
    tensor_linear [q_eq R x]

theorem blank_eq :
    d.blank x = Matrix.vecMulVec (dr x) (dr x) -
      Matrix.vecMulVec d.dtime d.dtime +
      (K.sin (srad x))^2 • ((d.dangle x)ᵀ * d.dangle x) := rfl

theorem time' : R.mat4ᵀ *ᵥ d.dtime = d.dtime := by rw [← R.mat4_inv, time]

theorem blank : R.cloth (d.blank (R.φ x)) = d.blank x := by
  rw [R.cloth_apply, blank_eq, blank_eq, R.srad_φ, R.dr_φ]
  tensor_linear [angle R d x, time' R d, R.transpose_mul, R.transpose_mul_mat4]

theorem frame : d.FrameRigid R x :=
  ⟨time R d, tick_eq R d x, angle R d x, tang_eq R x, blank R d x⟩

end Motion

omit [Zoom] in
theorem frameProvider [AxK.Theory] [ArcTheory] [ElemTheory] [ZoomTheory]
    [TransferTheory] [FilterTheory] : FrameTheory where
  wall hz e := (around_round e (wall_around hz)).loc mem_disc_self
  empty h := by
    obtain ⟨_,b,p,rfl,rfl⟩ := hasRound.visit h
    exact b.emptyFrame p
  rigid d R x := Motion.frame R d x
  velvet := Ribbon.velvet
  framed := Ribbon.framed
  dif := Ribbon.dif

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Drums.frameProvider

/-! ## Covariance of pointwise ingredients -/

namespace Motion

variable (R : Rigid) (d : Drum K) (x : KV 4)

theorem regular {x} :
    d.RegularAt (R.φ x) ↔ d.RegularAt x := by
  constructor <;> intro h <;> exact ⟨by simpa using h.radius, by simpa using h.sin, h.rate⟩

omit [Zoom] in
private theorem cases5 (P : i5 → Prop) (a : P 0) (b : P (Fin.succ 0))
    (c : ∀ i : i3, P i.succ.succ) : ∀ i, P i :=
  Fin.cases a (Fin.cases b c)

theorem form_comm :
    R.mat5 * Drum.form = Drum.form * R.mat5 := by
  ext i j
  cases i using cases5 <;> cases j using cases5 <;>
    simp only [Drum.form, Matrix.diagonal_mul, Matrix.mul_diagonal, Rigid.mat5,
      Rigid.mat4, Rigid.extend_zero_zero, Rigid.extend_zero_succ,
      Rigid.extend_succ_zero, Rigid.extend_succ_succ] <;> simp

theorem drift_action (v : KV 5) :
    d.drift *ᵥ v = ktx (-d.rate * ksp v 0) (ktx (d.rate * v 0) (d.turn *ᵥ ksp (ksp v))) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  cases i using cases5 <;>
    simp only [Drum.drift, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, ktx_zero,
      ktx_succ, ksp_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rfl

theorem drift_comm : R.mat5 * d.drift = d.drift * R.mat5 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [drift_action, R.mat5_mulVec, R.mat4_mulVec, ksp_ktx, ktx_zero]
  simp only [Matrix.mulVec_mulVec, R.comm_turn]

theorem form : R.mat5ᵀ * Drum.form * R.mat5 = Drum.form := by
  rw [mul_assoc, ← form_comm, ← mul_assoc, R.transpose_mul_mat5, one_mul]

theorem X : Drum.X x = R.mat5ᵀ *ᵥ Drum.X (R.φ x) := by
  have : Drum.X (R.φ x) = R.mat5 *ᵥ Drum.X x := by
    simp [Drum.X, R.mat5_mulVec, R.mat4_mulVec, R.sdir_φ, Matrix.mulVec_smul]
  simp [this, Matrix.mulVec_mulVec]

theorem skew (a) : Drum.skew (R.paint a) = R.paint (Drum.skew a) := by
  funext i
  simp only [Drum.skew, Drum.sk, R.paint_apply, R.ink_apply]
  have h := form_comm R⁻¹
  rw [R.mat5_inv] at h
  tensor_linear [form_comm R, h]

theorem primer : d.primer = R.paint d.primer := by
  funext i
  simp only [Rigid.paint_apply, Rigid.ink_apply, Drum.primer]
  have t : R.mat4ᵀ *ᵥ dt = dt := by rw [← R.mat4_inv, dt_fix]
  tensor_linear [t, (drift_comm R d).symm, R.transpose_mul_mat5]

variable [ArcTheory]

theorem D_comp {x} {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : KV 4 → A} (h : HolAt f (R.φ x)) (i) :
    difZ (fun x => f (R.φ x)) x (Pi.single i 1) =
      ∑ j, R.mat4 j i • difZ f (R.φ x) (Pi.single j 1) := by
  rw [h.difZ_comp R.holAt_φ, R.difZ_φ, difZ_eq h]
  simp
  rfl

variable {d x}

theorem X_dif (g : HasRound) (h : d.RegularAt (R.φ x)) (i) :
    difZ Drum.X x (Pi.single i 1) =
      R.mat5ᵀ *ᵥ ∑ j, R.mat4 j i • difZ Drum.X (R.φ x) (Pi.single j 1) := by
  have H : HolAt Drum.X (R.φ x) := by
    obtain ⟨_,b,p,_,e⟩ := g.visit h
    rw [← e]
    exact holAt_of_hol (hol1 (fun _ => Drum.X) b.ev_X _) p.mem
  rw [← D_comp R H, ← Matrix.mulVecLin_apply]
  have c : HolAt (fun x => Drum.X (R.φ x)) x := H.comp R.holAt_φ
  rw [← c.difZ_linear]
  exact congrArg (fun f => difZ f x (Pi.single i 1)) (funext (X R))

theorem omega_dif (g : HasRound) (h : d.RegularAt (R.φ x)) (i) :
    difZ omega x (Pi.single i 1) =
      ∑ j, R.mat4 j i * difZ omega (R.φ x) (Pi.single j 1) := by
  obtain ⟨_,H⟩ := g h
  simpa using D_comp R (x := x) ⟨_,H.cos⟩ i

theorem coframe (g : HasRound) (h : d.RegularAt (R.φ x)) (a i) :
    d.coframe x (R.paint a) i =
      ∑ j, R.mat4 j i • (R.mat5ᵀ *ᵥ d.coframe (R.φ x) a j) := by
  unfold Drum.coframe
  rw [X_dif R g h, X R x]
  nth_rw 1 [primer R d]
  simp only [Rigid.paint_apply, Rigid.ink_apply]
  tensor_linear [R.mat5_mul_transpose]

theorem fabric (g : HasRound) (h : d.RegularAt (R.φ x)) (a) :
    d.fabricAt x (R.paint a) = R.cloth (d.fabricAt (R.φ x) a) := by
  have f := form R⁻¹
  rw [R.mat5_inv, Matrix.transpose_transpose] at f
  rw [R.cloth_apply]
  tensor_linear unfolding [Drum.fabricAt, Drum.pair] [coframe R g h a, omega_dif R g h, f]

section
omit [ArcTheory]

theorem inv_cloth (m) : (R.cloth m)⁻¹ = R.cloth m⁻¹ := by
  rw [Rigid.cloth_apply, Rigid.cloth_apply, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv R.mat4_mul_transpose, Matrix.inv_eq_right_inv R.transpose_mul_mat4,
    mul_assoc]

theorem cloth_mul (m n) : R.cloth m * R.cloth n = R.cloth (m * n) := by
  simp only [Rigid.cloth_apply, mul_assoc]
  rw [← mul_assoc R.mat4, R.mat4_mul_transpose, one_mul]

theorem det_cloth (m) : (R.cloth m).det = m.det := by
  rw [Rigid.cloth_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, R.transpose_mul_mat4, Matrix.det_one, one_mul]

end

theorem slope (g : HasRound) (h : d.RegularAt (R.φ x)) (m) :
    d.slope x (R.cloth m) = R.paint (d.slope (R.φ x) m) := by
  funext i
  have e := coframe R g h 0
  rw [map_zero] at e
  simp only [Rigid.paint_apply, Rigid.ink_apply, Drum.slope]
  rw [← blank R d x, inv_cloth, cloth_mul, X R x, Rigid.cloth_apply]
  generalize (d.blank (R.φ x))⁻¹ * m = n
  tensor_linear unfolding [Drum.wedge] [e, R.mat4_mul_transpose, form_comm R]

theorem fit (g : HasRound) {s : Kit} (h : s.FitAt (R.φ x)) : (s.pull R).FitAt x where
  loc := (regular R _).mp h.loc
  A := (h.A.comp R.holAt_φ).linear R.paint
  ink := (h.ink.comp R.holAt_φ).linear R.ink
  det := by
    change (s.d.fabricAt x (R.paint (s.A (R.φ x)))).det ≠ 0
    rw [fabric R g h.loc, det_cloth]
    exact h.det

theorem sound (g : HasRound) {s : Kit} (h : s.SoundAt (R.φ x)) : (s.pull R).SoundAt x where
  toFitAt := fit R g h.toFitAt
  skew := by
    obtain ⟨r,e⟩ := h.skew
    refine ⟨r, fun y hy => ?_⟩
    change Drum.skew (R.paint (s.A (R.φ y))) = R.paint (s.A (R.φ y))
    rw [skew]
    exact congrArg _ (e (R.mapsTo_φ r x hy))

end Motion

/-! ## Comparing formulae at two sites

`Link` tracks equivariance of tensors on paired discs. This permits
easy differentiation of the transformation laws. Tensor slots all
transform by a matrix (here orthogonal), e.g. for a two-tensor
`Link.two A B` means that the first slot pulls by `A` and the second
by `B`. We write these laws for arrays of sections.
-/

variable {T : Site}

structure Link (S T : Site) where
  R : Rigid
  a : S.Obj
  b : T.Obj
  r : ℝ
  x : KV 4
  here : disc r x ⊆ S.discAt a
  there : Set.MapsTo R.φ (disc r x) (T.discAt b)

namespace Link

variable (l : Link S T)

def overlap := disc l.r l.x
abbrev Mark := ↥l.overlap
def center : l.Mark := ⟨l.x,mem_disc_self⟩
def src (p : l.Mark) : S.Point := ⟨l.a,p,l.here p.2⟩
def tgt (p : l.Mark) : T.Point := ⟨l.b,l.R.φ p,l.there p.2⟩

def jet (f : l.Mark → K) (g : l.Mark → i4 → K) : Prop :=
  ∃ F : KV 4 → K, (∀ p : l.Mark, f p = F p) ∧
    ∀ (p : l.Mark) i, HasDifZ F p (Pi.single i 1) (∑ j, l.R.mat4 j i * g p j)

theorem row {ι : Type} [Fintype ι] (w : ι → K) {f : ι → l.Mark → K}
    {g : ι → l.Mark → i4 → K} (h : ∀ i, l.jet (f i) (g i)) :
    l.jet (fun p => ∑ i, w i * f i p) (fun p j => ∑ i, w i * g i p j) := by
  choose F hF dF using h
  refine ⟨fun x => ∑ i, w i • F i x, fun p => by simp [hF], fun p j => ?_⟩
  apply (HasDifZ.sum (fun i _ => (dF i p j).const_smul _)).congr_value
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm (w _)]

theorem twig [ArcTheory] (u : T.R) :
    l.jet (fun p => (l.tgt p).ev u) (fun p j => (l.tgt p).ev (∂[j] u)) := by
  have h := u.rep l.b
  refine ⟨fun y => u.raw l.b (l.R.φ y), fun p => h (l.there p.2), fun p i => ?_⟩
  have g := h.holAt (l.there p.2)
  apply ((g.comp l.R.holAt_φ).hasDifZ _).congr_value
  rw [Motion.D_comp l.R g]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (h.diff j (l.there p.2)).symm

theorem derive [ArcTheory] {u : S.R} {f g}
    (h : ∀ p, (l.src p).ev u = f p) (k : l.jet f g) (p : l.Mark) (i) :
    (l.src p).ev (∂[i] u) = ∑ j, l.R.mat4 j i * g p j := by
  obtain ⟨F,e,d⟩ := k
  have r := u.rep l.a
  have eq : Filter.EventuallyEq (nhdsZ (p : KV 4)) (u.raw l.a) F := by
    refine ⟨l.r, ?_⟩
    rw [disc_eq (show p.val ∈ disc l.r l.x from p.2)]
    intro y hy
    let q : l.Mark := ⟨y,hy⟩
    exact (r (l.here hy)).symm.trans ((h q).trans (e q))
  exact (r.diff i (l.here p.2)).trans ((difZ_congr eq _).trans (d p i).difZ)

section
variable {n0 n1 n2 n3 n4 : ℕ}

def scalar (u : S.R) (v : T.R) : Prop :=
  ∀ p, (l.src p).ev u = (l.tgt p).ev v

def one (M0 : Sq n0 K)
    (u : Fin n0 → S.R)
    (v : Fin n0 → T.R) : Prop :=
  ∀ p a0, (l.src p).ev (u a0) =
    ∑ j0, M0 j0 a0 *
      (l.tgt p).ev (v j0)

def two (M0 : Sq n0 K) (M1 : Sq n1 K)
    (u : Fin n0 → Fin n1 → S.R)
    (v : Fin n0 → Fin n1 → T.R) : Prop :=
  ∀ p a0 a1, (l.src p).ev (u a0 a1) =
    ∑ j0, M0 j0 a0 * ∑ j1, M1 j1 a1 *
      (l.tgt p).ev (v j0 j1)

def three (M0 : Sq n0 K) (M1 : Sq n1 K) (M2 : Sq n2 K)
    (u : Fin n0 → Fin n1 → Fin n2 → S.R)
    (v : Fin n0 → Fin n1 → Fin n2 → T.R) : Prop :=
  ∀ p a0 a1 a2, (l.src p).ev (u a0 a1 a2) =
    ∑ j0, M0 j0 a0 * ∑ j1, M1 j1 a1 * ∑ j2, M2 j2 a2 *
      (l.tgt p).ev (v j0 j1 j2)

def four (M0 : Sq n0 K) (M1 : Sq n1 K) (M2 : Sq n2 K) (M3 : Sq n3 K)
    (u : Fin n0 → Fin n1 → Fin n2 → Fin n3 → S.R)
    (v : Fin n0 → Fin n1 → Fin n2 → Fin n3 → T.R) : Prop :=
  ∀ p a0 a1 a2 a3, (l.src p).ev (u a0 a1 a2 a3) =
    ∑ j0, M0 j0 a0 * ∑ j1, M1 j1 a1 * ∑ j2, M2 j2 a2 * ∑ j3, M3 j3 a3 *
      (l.tgt p).ev (v j0 j1 j2 j3)

def five (M0 : Sq n0 K) (M1 : Sq n1 K) (M2 : Sq n2 K) (M3 : Sq n3 K) (M4 : Sq n4 K)
    (u : Fin n0 → Fin n1 → Fin n2 → Fin n3 → Fin n4 → S.R)
    (v : Fin n0 → Fin n1 → Fin n2 → Fin n3 → Fin n4 → T.R) : Prop :=
  ∀ p a0 a1 a2 a3 a4, (l.src p).ev (u a0 a1 a2 a3 a4) =
    ∑ j0, M0 j0 a0 * ∑ j1, M1 j1 a1 * ∑ j2, M2 j2 a2 * ∑ j3, M3 j3 a3 * ∑ j4, M4 j4 a4 *
      (l.tgt p).ev (v j0 j1 j2 j3 j4)

variable [ArcTheory] {l} {M0 : Sq n0 K} {M1 : Sq n1 K} {M2 : Sq n2 K} {M3 : Sq n3 K}

theorem scalar.diff {u v} (h : l.scalar u v) :
    l.one l.R.mat4
      (fun i => ∂[i] (u))
      (fun i => ∂[i] (v)) :=
  fun p i => l.derive (fun y => h y) (l.twig v) p i

theorem one.diff {u v} (h : l.one M0 u v) :
    l.two l.R.mat4 M0
      (fun i a0 => ∂[i] (u a0))
      (fun i a0 => ∂[i] (v a0)) :=
  fun p i a0 => l.derive (fun y => h y a0)
    (l.row (fun j => M0 j a0) fun j0 =>
      l.twig (v j0)) p i

theorem two.diff {u v} (h : l.two M0 M1 u v) :
    l.three l.R.mat4 M0 M1
      (fun i a0 a1 => ∂[i] (u a0 a1))
      (fun i a0 a1 => ∂[i] (v a0 a1)) :=
  fun p i a0 a1 => l.derive (fun y => h y a0 a1)
    (l.row (fun j => M0 j a0) fun j0 =>
      l.row (fun j => M1 j a1) fun j1 =>
        l.twig (v j0 j1)) p i

theorem three.diff {u v} (h : l.three M0 M1 M2 u v) :
    l.four l.R.mat4 M0 M1 M2
      (fun i a0 a1 a2 => ∂[i] (u a0 a1 a2))
      (fun i a0 a1 a2 => ∂[i] (v a0 a1 a2)) :=
  fun p i a0 a1 a2 => l.derive (fun y => h y a0 a1 a2)
    (l.row (fun j => M0 j a0) fun j0 =>
      l.row (fun j => M1 j a1) fun j1 =>
        l.row (fun j => M2 j a2) fun j2 =>
          l.twig (v j0 j1 j2)) p i

theorem four.diff {u v} (h : l.four M0 M1 M2 M3 u v) :
    l.five l.R.mat4 M0 M1 M2 M3
      (fun i a0 a1 a2 a3 => ∂[i] (u a0 a1 a2 a3))
      (fun i a0 a1 a2 a3 => ∂[i] (v a0 a1 a2 a3)) :=
  fun p i a0 a1 a2 a3 => l.derive (fun y => h y a0 a1 a2 a3)
    (l.row (fun j => M0 j a0) fun j0 =>
      l.row (fun j => M1 j a1) fun j1 =>
        l.row (fun j => M2 j a2) fun j2 =>
          l.row (fun j => M3 j a3) fun j3 =>
            l.twig (v j0 j1 j2 j3)) p i

end

/-! Readout against tensor pullbacks. We have public formulae for the
pullbacks of metrics / connections / gauge blanks. -/

theorem cloth_rule (R : Rigid) (m i j) :
    R.cloth m i j = ∑ a, R.mat4 a i * ∑ b, R.mat4 b j * m a b := by
  rw [Rigid.cloth_apply]
  tensor_linear

theorem ink_rule (R : Rigid) (m i j) :
    R.ink m i j = ∑ a, R.mat5 a i * ∑ b, R.mat5 b j * m a b := by
  rw [Rigid.ink_apply]
  tensor_linear

theorem paint_rule (R : Rigid) (A i a c) :
    R.paint A i a c =
      ∑ j, R.mat4 j i * ∑ b, R.mat5 b a * ∑ d, R.mat5 d c * A j b d := by
  simp only [Rigid.paint_apply, Matrix.sum_apply, Matrix.smul_apply, ink_rule, smul_eq_mul]

/-! Covariance of the operations -/

-- `rotates l using [defs] [covariances]`:
-- Unfold defs in one pass (use ↓ for nested unfolding);
-- then push evaluation through sums/products in one pass;
-- finally tensor algebra: the supplied laws rewrite each
-- source field in terms of the target field, and contractions
-- simplify by orthogonality.

open Lean.Parser.Tactic in
scoped macro "rotates " l:term:max " using " "[" defs:simpLemma,* "]" " [" hs:term,* "]" : tactic => do
  let p := Lean.mkIdent (← Lean.MonadQuotation.addMacroScope `p)
  let rules ← hs.getElems.mapM fun h => `(SmoothBranching.TensorLinear.triggerRule| $h $p)
  `(tactic|
    (intro $p:ident
     simp +singlePass only [$defs,*]
     simp +singlePass -failIfUnchanged only
       [↓Point.sum, ↓Point.mul, ↓Point.add, ↓Point.sub,
        ↓Point.neg, ↓Point.coeff, ↓Point.pow, ↓Point.zero, ↓Point.one]
     tensor_linear [Rigid.mat4_mul_transpose ($l).R, Rigid.mat5_mul_transpose ($l).R, $rules,*]))

variable {l}
local notation "O" => l.R.mat4
local notation "N" => l.R.mat5

theorem gamma [ArcTheory] {a : Fabric S} {b : Fabric T}
    (h : l.two O O a.g b.g) (k : l.two O O a.u b.u) :
    l.three O O O a.Γ b.Γ := by
  rotates l using [Fabric.Γ] [h.diff, k]

def Aligned (l : Link S T) (a : Ground S) (b : Ground T) : Prop :=
  a.d l.a = b.d l.b

namespace Aligned
variable {a : Ground S} {b : Ground T}

theorem depth : l.scalar a.depth b.depth := by
  intro p
  rw [Ground.ev_depth, Ground.ev_depth]
  exact (l.R.z_φ _).symm

theorem Ω : l.scalar a.Ω b.Ω := by
  intro p
  rw [Ground.ev_Ω, Ground.ev_Ω]
  exact (l.R.omega_φ _).symm

theorem form : l.two N N a.η b.η := by
  intro p i j
  simp only [Ground.ev_η, ← ink_rule, Rigid.ink_apply, Motion.form]

theorem X : l.one N a.X b.X := by
  intro p i
  simp only [Ground.ev_X]
  exact congrFun (Motion.X l.R p) i

theorem q [ArcTheory] : l.one O a.q b.q := by
  rotates l using [← Ground.q_eq] [(Ω (a := a) (b := b)).diff]

variable (h : l.Aligned a b)
include h

theorem at_mark (p) : a.d (l.src p).obj = b.d (l.tgt p).obj := h

theorem primer : l.three O N N a.P b.P := by
  intro p i c d
  simp only [Ground.ev_P, h.at_mark, ← paint_rule]
  exact congrArg (fun A => A i c d) (Motion.primer ..)

theorem blank : l.two O O a.blank b.blank := by
  intro p i j
  simp only [Ground.ev_blank, h.at_mark, ← cloth_rule]
  exact congrArg (fun m => m i j) (Motion.blank l.R _ p).symm

theorem inv : l.two O O a.inv b.inv := by
  intro p i j
  simp only [Ground.ev_inv, h.at_mark, ← cloth_rule, ← Motion.inv_cloth]
  exact congrArg (fun m => m⁻¹ i j) (Motion.blank l.R _ p).symm

variable [ArcTheory]

theorem E : l.two O N a.E b.E := by
  rotates l using [sub_eq_iff_eq_add.mp (a.d_X _ _).symm,
    sub_eq_iff_eq_add.mp (b.d_X _ _).symm]
    [(X (a := a) (b := b)).diff, X (a := a) (b := b), h.primer]

theorem lc : l.three O O O a.lc b.lc :=
  gamma (a := a.fabric) (b := b.fabric) h.blank h.inv

theorem B {A A'} (k : l.three O N N A A') :
    l.four O O N N (a.B A) (b.B A') := by
  rotates l using [Ground.B] [k.diff, k, h.primer, h.lc]

end Aligned

/-- Base transform hypotheses of a sync (excluding ink, so we can work in
two steps: constructing the connection and setting the ink). -/
structure Synced (l : Link S T) (a : Studio S) (b : Studio T) : Prop where
  aligned : l.Aligned a.toGround b.toGround
  paints : l.three l.R.mat4 l.R.mat5 l.R.mat5 a.A b.A
  g : l.two l.R.mat4 l.R.mat4 a.g b.g
  u : l.two l.R.mat4 l.R.mat4 a.u b.u

namespace Synced
variable {a : Studio S} {b : Studio T} (h : l.Synced a b)
include h

theorem conn : l.three O N N a.conn b.conn := by
  rotates l using [Studio.conn] [h.aligned.primer, h.paints]

variable [ArcTheory]

theorem Γ : l.three O O O a.Γ b.Γ := gamma (a := a.dynamic) (b := b.dynamic) h.g h.u

theorem backdrop : l.four O O N N (a.B a.A) (b.B b.A) :=
  h.aligned.B h.paints

theorem F : l.four O O N N a.F b.F := by
  rotates l using [Studio.F] [h.backdrop, h.paints]

theorem dF : l.five O O O N N a.dF b.dF := by
  rotates l using [↓Studio.dF, ↓Studio.cov] [h.F.diff, h.conn, h.F, h.Γ]

theorem div : l.two N N a.div b.div := by
  rotates l using [Studio.div] [h.u, h.backdrop]

theorem J : l.three O N N a.J b.J := by
  rotates l using [Studio.J] [h.u, h.dF]

variable (k : l.two l.R.mat5 l.R.mat5 a.ink b.ink)
include k

omit [ArcTheory] h in
theorem target : l.two N N a.target b.target := by
  rotates l using [↓Studio.target, ↓Ground.sk, ↓Ground.adj]
    [Aligned.depth (a := a.toGround) (b := b.toGround), k,
     Aligned.form (a := a.toGround) (b := b.toGround)]

theorem C : l.two N N a.C b.C := by
  rotates l using [Studio.C] [h.div, target k]

theorem W : l.three O N N a.W b.W := by
  rotates l using [↓Studio.W, ↓Studio.cov] [h.J, (h.C k).diff, h.conn, h.C k]

end Synced

variable [ArcTheory] {a : Studio S} {b : Studio T}

omit [ArcTheory] in
theorem paints_iff :
    l.three O N N a.A b.A ↔ ∀ p : l.Mark,
      a.paint (l.src p).obj (l.src p).x = l.R.paint (b.paint (l.tgt p).obj (l.tgt p).x) := by
  simp only [three, Studio.paint_eq, ← paint_rule, funext_iff, Matrix.ext_iff]

theorem sync (g : HasRound) (h : l.Aligned a.toGround b.toGround)
    (k : l.three O N N a.A b.A) : l.Synced a b := by
  have fabric (p : l.Mark) : (a.kit (l.src p).obj).g (l.src p).x =
      l.R.cloth ((b.kit (l.tgt p).obj).g (l.tgt p).x) := by
    simp only [Studio.kit, Kit.g, Drum.fabric]
    rw [paints_iff.mp k p, h.at_mark]
    exact Motion.fabric l.R g (b.loc (l.tgt p)) _
  exact
    { aligned := h
      paints := k
      g := by intro p i j; simp only [Studio.ev_g, fabric, cloth_rule]
      u := by intro p i j; simp only [Studio.ev_u, Kit.u, fabric, Motion.inv_cloth, cloth_rule] }

theorem linked (g : HasRound) (e : a.kit l.a = (b.kit l.b).pull l.R) (p : l.Mark) :
    (a.kit l.a).gauge p = l.R.ink ((b.kit l.b).gauge (l.R.φ p)) ∧
    (a.kit l.a).wave p = l.R.paint ((b.kit l.b).wave (l.R.φ p)) := by
  have h : l.Synced a b := sync g (congrArg Kit.d e)
    (paints_iff.mpr fun q => congrArg (fun k => k.A q) e)
  have k : l.two N N a.ink b.ink := by
    intro q i j
    simp only [Studio.dye_eq, ← ink_rule]
    exact congrArg (fun k => k.ink q i j) e
  constructor
  · have u := h.C k p
    simp only [Studio.ev_C, ← ink_rule] at u
    exact Matrix.ext u
  · have u := h.W k p
    simp only [Studio.ev_W, ← paint_rule] at u
    exact funext (fun i => Matrix.ext (u i))

end Link

theorem HasRound.cov [ArcTheory] [ZoomTheory] (g : HasRound) {s : Kit}
    (R : Rigid) {x} (h : s.FitAt (R.φ x)) : Covariance s R x := by
  have h' := Motion.fit R g h
  obtain ⟨r,h₁,h₂⟩ := ((g.ready h').and (g.ready h)).exists
  let a : Studio (single r x) := openStudio (fun _ => s.pull R) (fun _ => h₁)
  let b : Studio (single r (R.φ x)) := openStudio (fun _ => s) (fun _ => h₂)
  let l : Link (single r x) (single r (R.φ x)) := ⟨R,(),(),r,x,fun _ e => e, R.mapsTo_φ r x⟩
  have e := l.linked (a := a) (b := b) g rfl l.center
  exact ⟨h', Motion.sound R g, Motion.fabric R g h.loc _, e.1, e.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums
