module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Aim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BWidthPrice

/-!
# Constructing the ray plan

This solves the kernel aiming problem (`AimTheory`).

Bringing together the lens prescription and the fiscal constraints,
we now work uniformly in the spectator and spacetime variables.

* Goal in sky coordinates, divided by squared speed (regularized).
* Neumann solution feeding into the sampling construction.
* Equivariance of prescriptions.
* Determining the charges we can use.
* Computing the response and verifying its accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open ZoomCalc Set
open Tuning (Scale)
open scoped Matrix

variable [Zoom]

/-! ## Regularity toolkit -/

section
variable {A B R S : Type}
  [AddCommGroup A] [Prices A] [PriceGroup A] [Arcs A] [Reps A R]
  [Prices B] [Arcs B] [Reps B S]
  {w p : ℝ} {U : Set A} {f : A → B}

structure Trail (w : ℝ) (U : Set A) (x : K → A) : Prop where
  arc : Arc x
  mem : MapsTo x delta U
  moves : MapsTo x delta (disc w (x 0))

def trails (w : ℝ) (U : Set A) : Trials A where
  set := U
  run := Trail w U
  stays h := h.mem

omit [Reps A R] in
theorem trails_const : Lens.Constant (trails w U) :=
  fun _ hx => ⟨.const _,fun _ _ => hx,fun _ _ => mem_disc_self⟩

omit [PriceGroup A] in
theorem Budget.steady (h : Budget w p U f) : Steady (trails w U) p f :=
  ⟨fun hx => h.value hx, fun hx => h.hol (hx.mem zero_mem_delta) hx.arc hx.moves, h.lifts⟩

theorem Steady.budget (h : Steady (trails w U) p f) (hw : Avg.Wide w U) :
    Budget w p U f := by
  refine ⟨⟨h.lifts,?_⟩,fun _ hx => h.price hx⟩
  intro a ha x arc mem
  exact h.arc ⟨arc,fun _ ht => hw a ha (mem ht),
    fun _ ht => (mem_disc.mp (mem ht)).sub_trans
      (mem_disc.mp (mem zero_mem_delta)).sub_symm⟩

omit [PriceGroup A] in
theorem steady_univ (h : UniformZ w f) (hp : ∀ x, Price p (f x)) :
    Steady (trails w univ) p f :=
  ⟨fun _ => hp _,fun hx => h.hol _ hx.arc hx.moves,h.lifts⟩

theorem Steady.whole (h : Steady (trails w univ) p f) :
    Budget w p univ f :=
  h.budget fun _ _ => subset_univ _

omit [PriceGroup A] in
theorem Budget.uniform (h : Budget w p univ f) : UniformZ w f :=
  ⟨h.lifts,fun _ => h.hol trivial⟩

end

theorem root_arc [ElemTheory] {p : ℝ} {f : K → K}
    (hf : Arc f) (hl : Low p (f 0)) (hd : ∀ t ∈ delta, High p (f t - f 0)) :
    Arc (fun t => K.sqrt |f t|) := by
  rcases hl.ne_zero.lt_or_gt with h|h
  · have g := hf.neg.sqrt hl.neg fun t ht => by
      rw [neg_sub_neg]; exact (hd t ht).price.sub_symm
    refine g.congr fun t ht => congrArg _ (abs_of_neg ?_).symm
    have a := (hd t ht).abs_lt hl
    rw [abs_of_neg h,abs_lt] at a
    linarith only [a.2]
  · refine (hf.sqrt hl (fun t ht => (hd t ht).price)).congr fun t ht =>
      congrArg _ (abs_of_pos ?_).symm
    have a := (hd t ht).abs_lt hl
    rw [abs_of_pos h, abs_lt] at a
    linarith only [a.1]

variable {ρ : Type}

theorem Demand.halo_wide (D : Demand ρ) : Avg.Wide D.w D.halo :=
  fun _ ⟨z,hz,n⟩ _ hy => ⟨z,(mem_disc.mp hz).sub_trans (mem_disc.mp hy).sub_symm,n⟩

theorem Demand.halo_mem {D : Demand ρ} {x} (h : D.η x ≠ 0) : x ∈ D.halo :=
  ⟨x,mem_disc_self,h⟩

/-- Extend a halo budget, multiplying by a suitable cutoff. -/
theorem cutoff {D : Demand ρ} {f g : Base ρ → K} {p q : ℝ}
    (hf : Budget D.w p univ f) (hm : ∀ x, f x ≠ 0 → D.η x ≠ 0)
    (hg : Budget D.w q D.halo g) :
    Budget D.w (p+q) univ (fun x => f x * g x) := by
  refine ⟨⟨lifts_mul hf.lifts hg.lifts (fun x _ h => Demand.halo_mem (hm x h)) hg.price,?_⟩,?_⟩
  · intro x _
    by_cases hx : x ∈ D.halo
    · exact (hf.hol trivial).mul (hg.hol hx)
    · refine (Hol.const 0).congr fun z hz => ?_
      have : f z = 0 := by_contradiction fun h => hx ⟨z,hz,hm z h⟩
      rw [this,zero_mul]
  · intro x _
    rcases eq_or_ne (f x) 0 with h|h
    · rw [h,zero_mul]; exact .zero
    exact (hf.value trivial).mul (hg.value (Demand.halo_mem (hm _ h)))

variable [Request] [Design] [Forecast]
variable {y : Year} {j : Year.Rank}

/-- Coarse budget on the Jacobian. -/
theorem InBounds.jacobian [ArcTheory] [TransferTheory] [FilterTheory] [Finite ρ]
    {B : Backdrop ρ} (h : InBounds y j B) :
    Budget (fee y j) (-fee y j) univ B.jac := by
  have eq x i k : B.jac x i k = difZ B.map x (0,Pi.single k 1) i :=
    congrFun (dif_freeze ..) _
  refine ⟨⟨LiftsOn.matrix (fun i k => ?_),fun x _ => ?_⟩,fun x _ => h.jac x⟩
  · simp only [eq]
    have joint := h.map.lifts.difZ_local (fun x _ => ⟨subset_univ _,h.map.hol x⟩)
    exact (joint.comp (.pair .id (.const _)) (fun _ _ => ⟨trivial,trivial⟩)).apply i
  · intro x' arc maps i k
    change Arc (fun t => B.jac (x' t) i k)
    simp only [eq]
    exact ((h.map.hol x).hol_difZ_const (.disc ..) _ arc maps).apply i

theorem Eligible.less {ℓ : ℝ} {D : Demand ρ} (h : Eligible y j ℓ D) : D.a < ℓ := by
  have step : 0 < y.step := div_pos y.pos (Nat.cast_pos.mpr (y.menu.pos (by decide)))
  linarith only [step,h.gap.1]

/-! ## The palette -/

structure Palette (ρ : Type) where
  y : Year
  j : Year.Rank
  s : Lens
  D : Demand ρ
  c : Scale
  ok : Eligible y j s.ell D
  scale : Scale.Good y j c
  F : Base ρ → KMat 4 4
  frame (x) : Tetrad (D.g x) (F x)
  frames : UniformZ (fee y j) F
  n : ℕ
  enough : s.ell ≤ n * (s.ell - D.a)

namespace Palette
variable (R : Palette ρ)

abbrev b := fee R.y R.j
abbrev z := gain R.y R.j
abbrev mesh := R.y.aim R.j 100000
abbrev ray := RayPlan.feeRay R.y R.j

abbrev e := R.D.d - 2*R.z
abbrev pedestal := R.D.d - 3*R.z
abbrev tag := -(R.mesh+R.b)

def X (x : Base ρ) : Prism := ⟨R.D.g x,R.F x,R.D.u x,R.D.noise x⟩

def M (x) := R.c.delta • ((R.F x)⁻¹ * (R.D.jac x)ᵀ)

def denom (x P) := (Lens.speed (R.X x) P)^2 + mon (2*R.z)

def input (x P) := R.D.goal (x,(R.X x).dir P) * ((R.X x).len P)^2

def f (x P) := R.input x P * (R.denom x P)⁻¹

def v (x) := R.s.solve (R.f x) R.n

def H := mon R.pedestal

def paint (x k) := R.s.paint R.H (R.v x) (R.M x) k

def plan : RayPlan ρ where
  fabric x := (R.X x).fabric
  glow k x := R.D.η x * R.paint x k
  neutral x := (-(R.D.η x)^2) • R.s.pedestal (R.X x) R.H

abbrev coarse := trails R.b (univ : Set (Base ρ))
abbrev space := trails R.D.w R.D.halo
abbrev both := R.space.pair (Lens.angular R.D.a)

theorem good (x) : (R.X x).Good := ⟨R.frame x⟩

/-! ## Width and movement -/

theorem wb : R.b ≤ R.D.w := by widthprice [R.ok.width.1]
theorem angle : 0 ≤ R.D.a := by widthprice [R.ok.angle.1]
theorem upper : R.D.a ≤ 3*R.s.ell := by linarith only [R.ok.less,R.s.pos]

theorem finer : 3*R.s.ell < R.mesh - R.b := by widthprice [R.ok.aperture.2]

theorem space_trip : Trips R.space R.coarse (fun x => x) :=
  ⟨fun _ _ => trivial,fun hx => ⟨hx.arc,(fun _ _ => trivial),fun _ ht =>
    disc_anti R.wb (hx.moves ht)⟩, .id⟩

theorem frames_steady : Steady R.coarse 0 R.F :=
  steady_univ R.frames (fun x => (R.frame x).price)

variable {x x' : Base ρ} {P P' : KV 3}

theorem eta : Budget R.D.w (-R.b) univ R.D.η :=
  (steady_univ R.ok.launch R.ok.launch_price).whole

theorem speed_price (hx : x ∈ R.D.halo) (hp : P ∈ sphere) :
    Price (-R.b) (Lens.speed (R.X x) P) := by
  have pv : Price (-R.b) (R.X x).v :=
    (mv_price (R.ok.backdrop.healthy x).inv_price
      (R.ok.u_price x hx)).mono (zero_add _).ge
  exact (price_dot ((R.good x).sky_price hp) pv).mono (zero_add _).ge

theorem denom_low (x P) : Low (2*R.z) (R.denom x P) := by
  refine (ExactPrice.mon (2*R.z)).low.of_abs_le ?_
  rw [abs_of_pos (mon_pos _)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_abs_self _)

theorem H_val : Lens.Bright R.pedestal R.H :=
  ⟨mon_pos _, .mon _⟩

theorem point : Steady R.both 0 Prod.snd :=
  ⟨fun hx => Lens.sphere_price hx.2,fun hx => hx.2.arc,LiftsOn.id.snd⟩

section
variable [ArcTheory]

theorem g_steady : Steady R.coarse 0 (fun x => (R.D.g x)⁻¹) :=
  let g := R.ok.backdrop
  (steady_univ g.g (fun x => (g.healthy x).price)).invMat0 (fun x _ => (g.healthy x).det_low)

theorem regular : Prism.Regular R.space R.b R.X := by
  refine ⟨fun _ => R.good _,R.frames_steady.comp R.space_trip,R.g_steady.comp R.space_trip,
    ?_,?_⟩
  · exact Budget.steady ⟨⟨R.ok.u_lifts,R.ok.u_hol⟩,R.ok.u_price⟩
  · exact Budget.steady ⟨⟨R.ok.noise_lifts,R.ok.noise_hol⟩,R.ok.noise_price⟩

theorem speed_steady :
    Steady R.both (-R.b) (fun z => Lens.speed (R.X z.1) z.2) :=
  (R.regular.comp .fst).speed R.point

variable [Finite ρ]

theorem matrix_near {G : Base ρ → KMat 4 4} (h : Steady R.coarse 0 G)
    (hx : x' ∈ disc R.D.w x) : Near R.D.a (G x') (G x) :=
  ⟨h.price trivial,h.price trivial,
    (h.whole.jump (fun _ _ => subset_univ _) trivial R.wb hx).mono
      (by widthprice [R.ok.width.1,R.ok.angle.2])⟩

theorem dir_near (hx : x' ∈ disc R.D.w x) (hp : P ∈ sphere) (hp' : P' ∈ sphere)
    (n : Near R.D.a P' P) :
    Near R.D.a ((R.X x').dir P') ((R.X x).dir P) :=
  Prism.dir_near (R.good _) (R.good _) hp' hp (R.matrix_near R.frames_steady hx) n

theorem speed_diff (hx : x ∈ R.D.halo) (hd : x' ∈ disc R.D.w x) (n : Near R.D.a P' P) :
    High (3*R.z) (Lens.speed (R.X x') P' - Lens.speed (R.X x) P) :=
  Prism.speed_diff (X:=R.X x') (Y:=R.X x) (q:=-R.b)
    (R.matrix_near R.frames_steady hd) n (R.matrix_near R.g_steady hd)
    (R.ok.u_price _ (R.D.halo_wide _ hx hd))
    ((R.ok.u_drift _ hx _ hd).mono (by widthprice []))
    (by widthprice [R.ok.angle.1])

theorem denom_diff (hx : x ∈ R.D.halo) (hd : x' ∈ disc R.D.w x)
    (hp : P ∈ sphere) (hp' : P' ∈ sphere) (n : Near R.D.a P' P) :
    Price (2*R.z) (R.denom x' P' - R.denom x P) := by
  rw [denom,denom,add_sub_add_right_eq_sub,sq_sub_sq]
  exact (((R.speed_price (R.D.halo_wide _ hx hd) hp').add (R.speed_price hx hp)).mul
    (R.speed_diff hx hd n).price).mono (by widthprice [])

theorem inv_denom :
    Steady R.both (-(2*R.z)) (fun z => (R.denom z.1 z.2)⁻¹) := by
  have h := R.speed_steady.sq
  refine ⟨fun _ => (R.denom_low _ _).inv,?_,?_⟩
  · intro z hz
    refine ((h.arc hz).add (.const _)).inv_of_price_sub (fun _ ht => ?_) (R.denom_low _ _)
    exact R.denom_diff (hz.1.mem zero_mem_delta) (hz.1.moves ht)
      (hz.2.mem zero_mem_delta) (hz.2.mem ht) (hz.2.near _ ht)
  · exact (h.lifts.add (.const _)).inv (fun _ _ => (R.denom_low _ _).ne_zero)

variable [ElemTheory]

theorem goal_steady :
    Steady R.both R.D.d (fun z => R.D.goal (z.1,(R.X z.1).dir z.2)) := by
  have hd := (R.regular.comp .fst).dir R.point (fun _ h => h.2)
  have mem (z : Base ρ × KV 3) (h : z ∈ R.both.set) :=
    (R.good z.1).dir_mem h.2
  refine ⟨fun h => R.ok.goal_price _ _ (mem _ h),?_,?_⟩
  · intro z hz
    have h₀ := R.both.stays hz zero_mem_delta
    refine R.ok.goal_hol (z 0).1 _ (mem _ h₀) (hz.1.arc.pair (hd.arc hz)) (fun _ ht => ?_)
    have h := R.both.stays hz ht
    exact ⟨hz.1.moves ht,
      (R.dir_near (hz.1.moves ht) h₀.2 h.2 (hz.2.near _ ht)).high,mem _ h⟩
  · exact R.ok.goal_lifts.comp (LiftsOn.id.fst.pair hd.lifts) (fun _ h => ⟨trivial,mem _ h⟩)

theorem input_steady : Lens.Family R.space R.D.a R.D.d R.input :=
  (R.goal_steady.mul ((R.regular.comp .fst).len R.point (fun _ h => h.2)).sq).mono
    (by rw [mul_zero,add_zero])

theorem f_steady : Lens.Family R.space R.D.a R.e R.f :=
  R.input_steady.mul R.inv_denom

end

/-! ## Changes of axes -/

section
variable {m : KMat 4 4} {r : KMat 3 3}

theorem block_eq (h : R.D.Rotated x x' m r) : m = block r := by
  have e (p : K4) : m *ᵥ p = block r *ᵥ p := by
    rw [← ktx_ksp p,h.block,block_ktx]
  exact Matrix.ext_of_mulVec_single (fun _ => e _)

variable (h : R.D.Rotated x x' (block r) r)
include h

theorem turn : (R.X x).Turn (R.X x') r :=
  ⟨R.good _,R.good _,h.ortho_sp,h.g,h.u,h.noise⟩

theorem neutral_turn :
    R.plan.neutral x' = block r * R.plan.neutral x * (block r)ᵀ := by
  simp only [plan]
  rw [h.launch,Lens.pedestal_turn (R.turn h),mul_smul_comm,smul_mul_assoc]

theorem turn_axes :
    ∃ A, Ortho A ∧ R.M x' = block A * R.M x ∧
      ∀ P ∈ sphere, R.f x' (A *ᵥ P) = R.f x P := by
  have rot := R.turn h
  obtain ⟨A,o,eq⟩ := rot.axes
  refine ⟨A,o,?_,fun P hp => ?_⟩
  · have ef : R.F x' * block A = block r * R.F x := by
      have em (p : K4) :
          (R.F x' * block A) *ᵥ p = (block r * R.F x) *ᵥ p := by
        rw [← ktx_ksp p,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,block_ktx]
        exact eq _ _
      exact Matrix.ext_of_mulVec_single (fun _ => em _)
    have det y := isUnit_iff_ne_zero.mpr (R.frame y).det_low.ne_zero
    have ei : (R.F x')⁻¹ * block r = block A * (R.F x)⁻¹ :=
      calc
        _ = (R.F x')⁻¹ * (block r * R.F x) * (R.F x)⁻¹ := by
            rw [mul_assoc,mul_assoc,Matrix.mul_nonsing_inv _ (det _),mul_one]
        _ = _ := by
            rw [← ef,← mul_assoc (R.F x')⁻¹,Matrix.nonsing_inv_mul _ (det _),one_mul]
    rw [M,M,h.jac,Matrix.transpose_mul,Matrix.transpose_transpose,mul_smul_comm,
      ← mul_assoc, ei,mul_assoc]
  · have sky : (R.X x').sky (A *ᵥ P) = block r *ᵥ (R.X x).sky P := eq _ _
    have dir : (R.X x').dir (A *ᵥ P) = r *ᵥ (R.X x).dir P := by
      rw [Prism.dir,Prism.dir,sky,Lens.aim_rot rot.ortho]
    have len : (R.X x').len (A *ᵥ P) = (R.X x).len P := by
      rw [Prism.len,Prism.len,sky,Lens.radius,Lens.radius,Lens.zz_rot rot.ortho]
    rw [f,f,input,input,len,dir,h.goal _ ((R.good _).dir_mem hp),
      denom,denom,Lens.speed,Lens.speed,sky,rot.speed]

end

/-! ## The lattice-to-frame matrix -/

theorem carrier (x k) :
    R.D.carrier R.c x k = (R.X x).F *ᵥ R.M x *ᵥ k := by
  rw [M,Matrix.smul_mulVec,Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
    show R.F x = (R.X x).F from rfl,mv_inv (R.good x).detF]
  rfl

theorem undo (hx : x ∈ R.D.halo) :
    ∃ N : KMat 4 4, N * R.M x = 1 ∧ Price R.tag N := by
  have jac : Price (-R.b) (R.D.jac x)⁻¹ᵀ :=
    fun i j => (R.ok.jac_inv x hx).entry j i
  refine ⟨R.c.delta⁻¹ • ((R.D.jac x)⁻¹ᵀ * R.F x),?_,?_⟩
  · rw [M,smul_mul_assoc,mul_smul_comm,inv_smul_smul₀ R.scale.delta.ne_zero,mul_assoc,
      ← mul_assoc (R.F x),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (R.frame x).det_low.ne_zero), one_mul,
      ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (R.ok.jac_reg _ hx)),
      Matrix.transpose_one]
  · exact (R.scale.delta.low.inv.smul (jac.mul (R.frame x).price)).mono (by widthprice [])

theorem det_low (hx : x ∈ R.D.halo) : Low (-4*R.tag) (R.M x).det := by
  obtain ⟨N,e,p⟩ := R.undo hx
  intro h
  have bad := (detPrice p).mul_high h
  rw [← Matrix.det_mul, e, Matrix.det_one,Fintype.card_fin] at bad
  exact Lens.Bright.one.low (bad.mono (by push_cast; linarith only))

variable {k : K4}

/-- A lit pitch. -/
def Band (x : Base ρ) (k : K4) : Prop := ∃ b, R.s.Band (R.M x *ᵥ k - R.s.step b)

theorem paint_band (h : R.paint x k ≠ 0) : R.Band x k :=
  Lens.shade_band (right_ne_zero_of_mul h)

theorem glow_band (h : R.plan.glow k x ≠ 0) : x ∈ R.D.halo ∧ R.Band x k :=
  ⟨Demand.halo_mem (left_ne_zero_of_mul h),R.paint_band (right_ne_zero_of_mul h)⟩

theorem tag_price (hx : x ∈ R.D.halo) (g : R.Band x k) : Price R.tag k := by
  obtain ⟨b,h⟩ := g
  obtain ⟨N,e,p⟩ := R.undo hx
  have pk := (h.t_val b).price.ktx h.price_sp
  rw [← R.s.step_eq,sub_add_cancel] at pk
  have := mv_price p pk
  rwa [Matrix.mulVec_mulVec,e,Matrix.one_mulVec,add_zero] at this

theorem on_band (x k b) :
    R.D.carrier R.c x k = R.s.carrier (R.X x) b (R.M x *ᵥ k - R.s.step b) := by
  rw [R.carrier,Lens.carrier,sub_add_cancel]

theorem lit (g : R.Band x k) :
    (R.D.scene R.c x.1).Lit R.s.ell x.2 k := by
  obtain ⟨b,h⟩ := g
  have mass : Lens.Bright (2*R.s.ell)
      (-form (R.X x).g⁻¹ (R.D.carrier R.c x k) (R.D.carrier R.c x k)) := by
    rw [R.on_band x k b,Lens.carrier_mass (R.good x),neg_neg]
    exact h.mass b
  refine ⟨?_,neg_pos.mp mass.pos,?_⟩
  · change ExactPrice 0 (R.D.carrier R.c x k)
    rw [R.on_band x k b]
    exact Lens.carrier_value (R.good x) h b
  · have := mass.exactVal.neg
    rw [neg_neg] at this
    exact this

def factor (x P) := ((R.X x).len P)⁻¹

theorem covers [Silo.Warden.LowTheory] (x) {Q} (hp : Q ∈ sphere) :
    ∃ P ∈ sphere, (R.X x).dir P = Q ∧ R.D.ray x Q = R.factor x P • (R.X x).sky P :=
  (R.good x).covers hp

theorem factor_val (x) (hp : P ∈ sphere) : ExactPrice 0 (R.factor x P) := by
  simpa only [neg_zero,factor] using ((R.good x).len_val hp).exactVal.inv

theorem clear [Silo.Warden.LowTheory] (g : R.Band x k) {Q} (hq : Q ∈ sphere) :
    Low R.ray (form (R.D.g x)⁻¹ (R.D.ray x Q) (R.D.carrier R.c x k)) := by
  obtain ⟨b,h⟩ := g
  obtain ⟨P,hp,-,e⟩ := R.covers x hq
  rw [e,R.on_band x k b,form_smul, show R.D.g x = (R.X x).g from rfl,
    Lens.carrier_form (R.good x)]
  exact ((R.factor_val x hp).low.mul (h.d_low hp b).neg).mono
    (by widthprice [R.ok.aperture.2])

theorem fades (n : R.D.η x = 0) (k) : R.plan.glow k x = 0 := by
  simp only [plan,n,zero_mul]

theorem neutral_fades (n : R.D.η x = 0) : R.plan.neutral x = 0 := by
  simp [plan,n]

/-! ## Comparing sky and goal -/

def ampl (x P) := (R.D.η x)^2 * (R.factor x P)^2
def returnVal (x P) := R.s.reply (R.X x) P R.H (R.v x)
def offset (x P) :=
  form (R.s.pedestal (R.X x) R.H) ((R.X x).sky P) ((R.X x).sky P)

variable {p : K4}
variable (ep : p = R.factor x P • (R.X x).sky P)

theorem ampl_price (hp : P ∈ sphere) : Price (-2*R.b) (R.ampl x P) :=
  (((R.ok.launch_price x).pow 2).mul ((R.factor_val x hp).price.pow 2)).mono
    (by widthprice [])

theorem ampl_goal (hp : P ∈ sphere) :
    R.ampl x P * R.input x P = R.D.goal (x,(R.X x).dir P) := by
  rw [ampl,input,factor]
  rcases eq_or_ne (R.D.goal (x,(R.X x).dir P)) 0 with e|e
  · rw [e,zero_mul,mul_zero]
  rw [R.ok.needs _ _ ((R.good x).dir_mem hp) e]
  have ne := ((R.good x).len_val hp).pos.ne'
  field_simp

section
include ep

theorem speed_low (hp : P ∈ sphere) (lo : Low R.b (R.D.speed x p)) :
    Low R.b (Lens.speed (R.X x) P) := by
  intro h
  refine lo ?_
  rw [ep]
  change High _ ((R.X x).U _)
  rw [Prism.u_smul]
  exact ((R.factor_val x hp).price.mul_high h).mono (zero_add _).ge

theorem mix :
    R.plan.mix R.D R.c x p k =
      R.ampl x P * (2 * R.paint x k ^ 2 * Lens.sounding (R.X x) P (R.M x) k) := by
  rw [ep,RayPlan.mix,R.carrier,RayPlan.light,RayPlan.light,kernel_smul,kernel_smul]
  change 2 * (R.D.η x * R.paint x k)^2 * (_ + (R.X x).noise * _) = _
  rw [mul_left_comm (R.X x).noise, ← mul_add]
  change _ * (_ * Lens.sounding (R.X x) P (R.M x) k) = _
  rw [ampl]
  ring

theorem neutral_value :
    quad (R.plan.neutral x) p = -(R.ampl x P * R.offset x P) := by
  change form (_ • _) p p = _
  rw [ep,form_on_smul,form_smul,form_smul',ampl,offset]
  ring

end

theorem regularization (hp : P ∈ sphere) (lo : Low R.b (Lens.speed (R.X x) P)) :
    Price (R.D.d + 2*R.z - 2*R.b) ((Lens.speed (R.X x) P)^2 * R.f x P - R.input x P) := by
  have ld : Low (2*R.b) (R.denom x P) := by
    rw [denom]
    have s := lo.pow 2
    push_cast at s
    exact s.add ((Price.mon _).high (by widthprice []))
  have pv : Price R.D.d (R.input x P) :=
    ((R.ok.goal_price x _ ((R.good x).dir_mem hp)).mul
      (((R.good x).len_val hp).price.pow _)).mono (by widthprice [])
  convert! ((pv.mul (.mon (2*R.z))).div ld).neg using 1
  rw [f]
  have ne := ld.ne_zero
  field_simp
  rw [denom]
  ring

/-! ## Mesh regularity -/

variable [ArcTheory] [Finite ρ]

section
variable [TransferTheory] [FilterTheory]

theorem mesh_steady : Steady R.coarse (R.mesh-R.b) R.M :=
  let inv := R.frames_steady.invMat0 (fun x _ => (R.frame x).det_low)
  (Steady.const R.scale.delta.price).smul (inv.mul0 R.ok.backdrop.jacobian.steady.transpose)

theorem det_steady : Steady R.coarse 0 (fun x => (R.M x).det) :=
  (R.mesh_steady.mono (by widthprice [])).det0

theorem mesh_diff (hx : x' ∈ disc R.D.w x) (pk : Price R.tag k) :
    High (3*R.s.ell) (R.M x' *ᵥ k - R.M x *ᵥ k) := by
  have h := R.mesh_steady.whole.jump (fun _ _ => subset_univ _) trivial R.wb hx
  rw [← Matrix.sub_mulVec]
  apply high_pi_iff.mpr; intro i
  exact (high_dot (high_pi_iff.mpr (fun j => h.entry i j)) pk).mono
    (by widthprice [R.ok.width.1,R.ok.aperture.2])

theorem band_near (hx : x' ∈ disc R.D.w x) (h : R.plan.glow k x' ≠ 0) : R.Band x k := by
  obtain ⟨hh,b,g⟩ := R.glow_band h
  refine ⟨b,g.near ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact (R.mesh_diff hx (R.tag_price hh ⟨b,g⟩)).sub_symm

theorem jac_factor [ElemTheory] :
    Steady R.space 0 (fun x => K.sqrt |(R.M x).det|) := by
  have h := R.det_steady.comp R.space_trip
  refine ⟨fun hx => (h.price hx).abs.sqrt.mono (zero_div _).ge,?_,h.lifts.abs.sqrt⟩
  intro x hx
  refine root_arc (h.arc hx) (R.det_low (hx.mem zero_mem_delta)) fun t ht => ?_
  exact (R.det_steady.whole.jump (fun _ _ => subset_univ _) trivial R.wb (hx.moves ht)).mono
    (by widthprice [R.ok.width.1])

end

/-! ## Neutral budget -/

variable [ElemTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]

omit [Finite ρ] in
theorem neutral_budget :
    Budget R.D.w (R.D.d - cost R.y R.j) univ R.plan.neutral := by
  have f := R.eta.steady.sq.neg.whole
  have ped := Lens.pedestal_steady (s:=R.s) R.regular (by widthprice []) R.H_val.price
  refine Steady.whole (Steady.matrix (fun i j => ?_))
  refine ((cutoff f ?_ ((ped.entry i j).budget R.D.halo_wide)).steady.mono ?_)
  · intro x
    contrapose!
    intro he; simp [he]
  · widthprice [R.ok.aperture.2]

/-! ## Neumann solution -/

variable [Pack.LinChangeTheory]

theorem v_steady : Lens.Family R.space R.D.a R.e R.v :=
  Lens.Family.solve_steady _ trails_const R.angle R.ok.less.le R.f_steady _

theorem v_at (hx : x ∈ R.D.halo) :
    Lens.Angular R.D.a R.e (R.v x) :=
  R.v_steady.at_point trails_const hx

theorem full (hx : x ∈ R.D.halo) : Lens.Full R.pedestal R.H (R.v x) :=
  ⟨R.H_val,fun _ hp => ((R.v_at hx).price hp).high (by widthprice [])⟩

theorem invariant {r : KMat 3 3} (h : R.D.Rotated x x' (block r) r) :
    R.plan.glow k x' = R.plan.glow k x := by
  by_cases n : R.D.η x' = 0
  · rw [R.fades n,R.fades (h.launch.symm.trans n)]
  obtain ⟨A,o,m,f⟩ := R.turn_axes h
  have v : ∀ P ∈ sphere, R.v x' (A *ᵥ P) = R.v x P :=
    Lens.Family.solve_rotate _ trails_const R.angle R.ok.less.le R.f_steady o
      (Demand.halo_mem n) f _
  simp only [plan,paint,h.launch,m,Lens.paint_rot o v]

/-! ## Error -/

theorem residual (hx : x ∈ R.D.halo) (hp : P ∈ sphere) :
    Price (R.e + R.s.ell) (R.s.T (R.v x) P - R.f x P) :=
  ((Lens.Family.residual_steady R.s trails_const R.angle R.f_steady R.n).price
    (x:=(x,P)) ⟨hx,hp⟩).sub_symm.mono (by linarith only [R.enough])

theorem modulation (hx : x ∈ R.D.halo) (hp : P ∈ sphere)
    (lo : Low R.b (Lens.speed (R.X x) P)) :
    Price (R.D.d + 2*R.z - 2*R.b)
      (R.returnVal x P - R.offset x P - R.input x P) := by
  apply Price.sub_trans (b:=(Lens.speed (R.X x) P)^2 * R.f x P) _ (R.regularization hp lo)
  refine Price.sub_trans (b:=(Lens.speed (R.X x) P)^2 * R.s.T (R.v x) P) ?_ ?_
  · have v := R.v_at hx
    exact (Lens.price_reply (R.good x) hp lo.ne_zero
      (R.regular.v.price hx) v.lifts (fun _ h => v.price h)).mono
        (by widthprice [R.ok.aperture.1])
  · rw [← mul_sub]
    exact (((R.speed_price hx hp).pow 2).mul (R.residual hx hp)).mono
      (by widthprice [R.ok.aperture.1])

theorem error (hx : x ∈ R.D.halo) (hp : P ∈ sphere)
    (lo : Low R.b (Lens.speed (R.X x) P)) :
    Price (R.D.d + R.z)
      (-(R.ampl x P * R.offset x P) + R.ampl x P * R.returnVal x P -
        R.D.goal (x,(R.X x).dir P)) := by
  rw [← R.ampl_goal hp, neg_add_eq_sub, ← mul_sub, ← mul_sub]
  exact ((R.ampl_price hp).mul (R.modulation hx hp lo)).mono (by widthprice [])

variable [TransferTheory] [FilterTheory]

include ep in
theorem computation (hx : x ∈ R.D.halo) (hp : P ∈ sphere)
    (lo : Low R.b (Lens.speed (R.X x) P)) :
    Lens.Computes (R.plan.mix R.D R.c x p) (R.ampl x P * R.returnVal x P) := by
  rw [show R.plan.mix R.D R.c x p = (fun k => R.ampl x P *
    (2 * R.paint x k ^ 2 * Lens.sounding (R.X x) P (R.M x) k)) from funext fun _ => R.mix ep]
  exact (Lens.sample_reply (R.good x) hp lo.ne_zero R.upper (R.v_at hx)
    (R.det_low hx).ne_zero (R.mesh_steady.price trivial) R.finer (R.full hx)).mul _

theorem aim [Silo.Warden.LowTheory] (x) {Q} (hq : Q ∈ sphere) (ep : p = R.D.ray x Q)
    (lo : Low R.b (R.D.speed x p)) :
    IntegrableZ (R.plan.mix R.D R.c x p) gridZ ∧
    Price (R.D.d + R.z)
      (quad (R.plan.neutral x) p + R.plan.beam R.D R.c x p - R.D.goal (x,Q)) := by
  by_cases n : R.D.η x = 0
  · have g : R.D.goal (x,Q) = 0 := by
      by_contra h
      exact zero_ne_one (n.symm.trans (R.ok.needs _ _ hq h))
    have m : R.plan.mix R.D R.c x p = (fun _ => 0) := by
      funext k; rw [RayPlan.mix,R.fades n]; ring
    rw [g,R.neutral_fades n,RayPlan.beam,m,integralZ_zero,add_zero,sub_zero,quad]
    exact ⟨IntegrableZ.zero _,by simp⟩
  have hx := Demand.halo_mem n
  obtain ⟨P,hp,rfl,e⟩ := R.covers x hq
  have sky := ep.trans e
  have l := R.speed_low sky hp lo
  obtain ⟨integ,val⟩ := R.computation sky hx hp l
  rw [RayPlan.beam,val,R.neutral_value sky]
  exact ⟨integ,R.error hx hp l⟩

/-! ## Amplitude regularity -/

theorem paint_price (hx : x ∈ R.D.halo) :
    Price (R.pedestal/2 - 9*R.s.ell) (R.paint x k) :=
  ((R.s.normer_price.mul (R.jac_factor.price hx)).mul
    (Lens.shade_price (R.full hx) _)).mono (by linarith only)

theorem paint_lifts :
    LiftsOn (fun z => R.paint z.2 z.1) (over R.D.halo) := by
  refine ((LiftsOn.const _).mul
    (R.jac_factor.lifts.comp LiftsOn.id.snd (fun _ hx => hx))).mul ?_
  refine Lens.lift_shade (fun z h => R.full (x:=z.2) h) ?_ ?_
  · exact R.v_steady.lifts.comp (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)
      (fun _ h => ⟨h.1,h.2⟩)
  · exact (R.mesh_steady.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).mulVec LiftsOn.id.fst

theorem glow_lifts : Lifts (Function.uncurry R.plan.glow) :=
  lifts_mul (R.eta.lifts.comp LiftsOn.id.snd (fun _ _ => trivial))
    R.paint_lifts (fun _ _ h => Demand.halo_mem h) (fun _ hx => R.paint_price hx)

theorem paint_arc {x} (hx : R.space.run x) : Arc (fun t => R.paint (x t) k) := by
  by_cases pk : Price R.tag k
  · have prod : Steady R.space ((R.mesh - R.b) + R.tag) (fun y => R.M y *ᵥ k) :=
      (R.mesh_steady.comp R.space_trip).mulVec (.const pk)
    refine ((Arc.const _).mul (R.jac_factor.arc hx)).mul
      (Lens.arc_shade R.upper (fun _ ht => R.full (hx.mem ht)) ?_ (prod.arc hx) ?_)
    · exact fun P hp => R.v_steady.arc (x:=fun t => (x t,P t)) ⟨hx,hp⟩
    · exact fun _ ht => R.mesh_diff (hx.moves ht) pk
  · refine (Arc.const 0).congr (fun _ ht => Eq.symm ?_)
    by_contra h
    exact pk (R.tag_price (hx.mem ht) (R.paint_band h))

theorem glow_budget (k) :
    Budget R.D.w (R.D.d/2 - R.ray) univ (R.plan.glow k) := by
  let h : Steady R.space (R.pedestal/2 - 9*R.s.ell) (fun x => R.paint x k) :=
    ⟨fun hx => R.paint_price hx,fun hx => R.paint_arc hx,
      R.paint_lifts.comp (f:=fun x => (k,x)) (.pair (.const k) .id) (fun _ hx => hx)⟩
  change Budget _ _ _ (fun x => R.D.η x * R.paint x k)
  exact (cutoff (D:=R.D) R.eta (fun _ => id) (h.budget R.D.halo_wide)).lower
    (by widthprice [R.ok.aperture.2])

/-! ## Assembling -/

theorem works [Silo.Warden.LowTheory] :
    RayPlan.Good R.y R.j R.s.ell R.D R.c R.plan where
  fabric := (R.regular.fabric.budget R.D.halo_wide).lower (by widthprice [])
  symmetric x _ := (R.good x).symmetric
  trace x _ := (R.good x).trace
  rotates x x' m r h _ := by
    obtain rfl := R.block_eq h
    exact (R.turn h).fabric
  lifts := R.glow_lifts
  width k := (R.glow_budget k).uniform
  price k _ := (R.glow_budget k).value trivial
  fades _ _ h := R.fades h _
  invariant x x' m r h _ := by
    obtain rfl := R.block_eq h
    exact R.invariant h
  small k x h := by
    obtain ⟨a,b⟩ := R.glow_band h
    exact (R.tag_price a b).mono (by widthprice [])
  lit _ _ h := R.lit (R.glow_band h).2
  clear _ _ _ hp h := by
    obtain ⟨_,hx,g⟩ := h
    exact R.clear (R.band_near hx g) hp
  symm_neutral _ := (Lens.pedestal_symm _).smul _
  width_neutral := R.neutral_budget.uniform
  price_neutral _ := R.neutral_budget.value trivial
  support_neutral _ := R.neutral_fades
  rotated_neutral x x' m r h := by
    obtain rfl := R.block_eq h
    exact R.neutral_turn h
  aim x _ _ := R.aim x

end Palette

end

section
open ZoomCalc

public theorem provideAim
    [FrameTheory] [Silo.Warden.LowTheory] [Pack.LinChangeTheory]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]
    [TransferTheory] [FilterTheory] :
    AimTheory := by
  constructor
  intro _ _ _ _ y j ρ _ ℓ D c e h
  have lp : 0 < ℓ := (y.width_pos ..).trans_le e.aperture.1
  obtain ⟨F,frame,hol,lift⟩ := FrameTheory.family
  obtain ⟨n,len⟩ := exists_nat_gt (ℓ / (ℓ - D.a))
  let g := e.backdrop
  let R : Palette ρ := {
    y := y
    j := j
    s := ⟨ℓ,lp⟩
    D := D
    c := c
    ok := e
    scale := h
    F := fun x => F (D.g x)
    frame := fun x => frame _ (g.healthy x)
    frames :=
      ⟨lift.comp g.g.lifts (fun _ _ => g.healthy _),
        fun x => hol.comp (g.g.hol x) (fun _ _ => g.healthy _)⟩
    n := n
    enough := ((div_lt_iff₀ (sub_pos.mpr e.less)).mp len).le
  }
  exact ⟨R.plan,R.works⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Tone.provideAim

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
