module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Fiscal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory

/-!
# Aiming with a lens

Three parts:

* The polarization and frame geometry.
* Computing the kernel response, in the continuum.
* Realizing the response on a lattice by sampling.
-/

/-!
# Polarization and frame geometry

At a point, a nominal metric and its tetrad. Frame columns are covectors.

We use:
* The null momentum `F(1,P)` with frame time coordinate one, P on the
  sphere. Its spatial length is of exact price zero. The **direction**
  is obtained normalizing this spatial part.
* Conversely every future root with spatial part on the sphere is a
  positive multiple of such a null momentum.
* A rotation taking one metric into another gives, between their
  frames, a spatial orthogonal transformation again.
* Polarization tensor: viewed as a quadratic form on momenta, the
  product of two linear forms, adjusted to be trace free.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Set
open Lens (Bright)
open scoped Matrix

variable [Zoom]

section matrix
variable {n : Type} [Fintype n] {x : n → K} {M : Matrix n n K}
  {a b : ℝ}

theorem mv_price (h : Price a M) (hx : Price b x) : Price (a+b) (M *ᵥ x) :=
  fun i => price_dot (fun j => h.entry i j) hx

theorem mv_high (h : Price a M) (hx : High b x) : High (a+b) (M *ᵥ x) := by
  refine high_pi_iff.mpr fun i => ?_
  rw [Matrix.mulVec,dotProduct_comm,add_comm]
  exact high_dot hx (fun j => h.entry i j)

variable [DecidableEq n]

theorem unmv (h : M.det ≠ 0) (x) : M⁻¹ *ᵥ (M *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

theorem mv_inv (h : M.det ≠ 0) (x) : M *ᵥ (M⁻¹ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

end matrix

section form
variable {M : KMat 4 4}

theorem symmetric_inv (h : M.IsSymm) : M⁻¹.IsSymm :=
  h.inv

theorem form_change (B g : KMat 4 4) (p q : K4) :
    form g (B *ᵥ p) (B *ᵥ q) = form (Bᵀ * g * B) p q := by
  unfold form
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]

theorem form_smul (M : KMat 4 4) (c : K) (p q : K4) :
    form M (c • p) q = c * form M p q := by
  rw [form, smul_dotProduct]; rfl

theorem form_smul' (M : KMat 4 4) (p : K4) (c : K) (q : K4) :
    form M p (c • q) = c * form M p q := by
  rw [form, Matrix.mulVec_smul,dotProduct_smul]; rfl

theorem form_on_add (M N : KMat 4 4) (p q : K4) :
    form (M+N) p q = form M p q + form N p q := by
  rw [form, Matrix.add_mulVec,dotProduct_add]; rfl

theorem form_on_smul (c : K) (M : KMat 4 4) (p q : K4) :
    form (c • M) p q = c * form M p q := by
  rw [form, Matrix.smul_mulVec,dotProduct_smul]; rfl

def weave (x y : K4) : KMat 4 4 :=
  (2 : K)⁻¹ • (Matrix.vecMulVec x y + Matrix.vecMulVec y x)

theorem weave_symm (x y : K4) : (weave x y).IsSymm := by
  rw [weave, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, add_comm]

theorem weave_form (x y p q : K4) :
    form (weave x y) p q = ((p ⬝ᵥ x)*(q ⬝ᵥ y)+(p ⬝ᵥ y)*(q ⬝ᵥ x))/2 := by
  have op (a : K) (x : K4) : MulOpposite.op a • x = a • x :=
    funext fun _ => mul_comm ..
  rw [weave,form_on_smul,form_on_add]
  simp only [form,Matrix.vecMulVec_mulVec,op,dotProduct_smul,dotProduct_comm q,smul_eq_mul]
  ring

theorem weave_quad (x y p : K4) :
    form (weave x y) p p = (p ⬝ᵥ x)*(p ⬝ᵥ y) := by rw [weave_form]; ring

theorem weave_trace (h : M.IsSymm) (x y) :
    (M * weave x y).trace = form M x y := by
  rw [weave,mul_smul_comm,mul_add,Matrix.trace_smul,Matrix.trace_add,smul_eq_mul]
  simp only [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm (_ *ᵥ _)]
  rw [← form,← form,form_symm h y x]
  ring

theorem weave_rotate (B : KMat 4 4) (x y) :
    weave (B *ᵥ x) (B *ᵥ y) = B * weave x y * Bᵀ := by
  simp only [weave,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]

end form

/-- Data at a point. -/
structure Prism where
  g : KMat 4 4
  F : KMat 4 4
  u : K4
  noise : K

namespace Prism
variable (X : Prism)

def Q (p q : K4) := form X.g⁻¹ p q

/-- Map from tetrad coordinates. -/
def place (t : K) (P : KV 3) := X.F *ᵥ ktx t P
def T := X.place 1 0
def sky (P : KV 3) := X.place 1 P
def len (P : KV 3) := Lens.radius (X.sky P)
def dir (P : KV 3) := Lens.aim (X.sky P)

def n := -(X.g⁻¹ *ᵥ X.T)
def v := X.g⁻¹ *ᵥ X.u

def N (p : K4) := p ⬝ᵥ X.n
def U (p : K4) := p ⬝ᵥ X.v

def w := X.U X.T / 4

def fabric := weave X.n X.v + X.w • X.g⁻¹

structure Good : Prop where
  frame : Tetrad X.g X.F

theorem fabric_form (p q) :
    form X.fabric p q = (X.N p * X.U q + X.U p * X.N q) / 2 + X.w * X.Q p q := by
  rw [fabric,form_on_add,weave_form,form_on_smul]; rfl

theorem n_eq (p) : X.N p = -X.Q p X.T := by rw [N,n,dotProduct_neg]; rfl

theorem u_eq (p) : X.U p = X.Q p X.u := rfl

theorem u_smul (c : K) (p) : X.U (c • p) = c * X.U p := smul_dotProduct ..

theorem place_time (t) : X.place t 0 = t • X.T := by
  rw [T,place,place, ← Matrix.mulVec_smul, ← ktx_smul,smul_zero,mul_one]

variable {X} {P : KV 3}

namespace Good
variable (h : X.Good)
include h

theorem t : X.T = temp X.g := h.frame.time

theorem time_of (a : K) : X.place a 0 = a • temp X.g := by rw [place_time,h.t]

theorem detF : X.F.det ≠ 0 := h.frame.det_low.ne_zero
theorem detg : X.g.det ≠ 0 := h.frame.healthy.det_low.ne_zero
theorem symm : X.g⁻¹.IsSymm := h.frame.healthy.symm.inv

theorem switch (p q) : X.Q p q = X.Q q p := form_symm h.symm p q

theorem trace : (X.g * X.fabric).trace = 0 := by
  rw [fabric,mul_add,Matrix.trace_add,weave_trace h.frame.healthy.symm,
    mul_smul_comm,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.detg),
    Matrix.trace_smul, Matrix.trace_one,smul_eq_mul,Fintype.card_fin,w]
  rw [form_symm h.frame.healthy.symm,form,n,Matrix.mulVec_neg,mv_inv h.detg,
    dotProduct_neg,dotProduct_comm _ X.T,← U]
  push_cast; ring

theorem symmetric : X.fabric.IsSymm :=
  (weave_symm ..).add (h.symm.smul _)

theorem n_u : X.N X.u = -(4*X.w) := by
  rw [n_eq,h.switch,w,u_eq]
  ring

theorem lorentz (a b P Z) : X.Q (X.place a P) (X.place b Z) = -(a*b) + P ⬝ᵥ Z := by
  rw [Q,place,place,form_change,h.frame.ortho,form]
  rw [keta_mulVec_ktx,ktx_dotProduct,mul_neg]

theorem lapse (a P) : X.N (X.place a P) = a := by
  rw [n_eq,T,h.lorentz,dotProduct_zero,mul_one,add_zero,neg_neg]

theorem lapse_one (P) : X.N (X.sky P) = 1 := h.lapse _ _

theorem null (hp : P ∈ sphere) : X.Q (X.sky P) (X.sky P) = 0 := by
  rw [sky,h.lorentz,mul_one,show P ⬝ᵥ P = 1 from hp, neg_add_cancel]

theorem on_sky (hp : P ∈ sphere) :
    form X.fabric (X.sky P) (X.sky P) = X.U (X.sky P) := by
  rw [fabric_form,h.lapse_one,h.null hp]; ring

theorem place_price {a} (ha : Price 0 a) (hp : Price 0 P) :
    Price 0 (X.place a P) :=
  (mv_price h.frame.price (ha.ktx hp)).mono (zero_add _).ge

theorem sky_price (hp : P ∈ sphere) : Price 0 (X.sky P) :=
  h.place_price .one (Lens.sphere_price hp)

theorem lapse_root : Bright 0 (K.sqrt (-X.g⁻¹ 0 0)) :=
  Bright.sqrt ⟨neg_pos.mpr h.frame.healthy.time_neg, (show ExactPrice 0 (X.g⁻¹ 0 0) from
    ⟨h.frame.healthy.inv_price.entry 0 0,h.frame.healthy.time_low⟩).neg⟩ (zero_div _)

theorem lapse_eq (p) :
    X.N p = (K.sqrt (-X.g⁻¹ 0 0))⁻¹ * (X.g⁻¹ *ᵥ p) 0 := by
  rw [n_eq,h.switch,h.t,Q,form,dot_sp,temp,ktx_zero,ksp_ktx,
    zero_dotProduct,add_zero,neg_mul,neg_neg]

/-- Unplace any purely temporal momentum. -/
theorem untime (a) : ksp (X.F⁻¹ *ᵥ ktx a 0) = 0 := by
  let r := K.sqrt (-X.g⁻¹ 0 0)
  have eq : X.place (-a*r) 0 = ktx a 0 := by
    rw [h.time_of,temp, ← ktx_smul,smul_zero]
    change ktx (-a*r* -r⁻¹) _ = _
    rw [neg_mul,neg_mul_neg,mul_inv_cancel_right₀ (show r ≠ 0 from h.lapse_root.pos.ne')]
  rw [← eq,place,unmv h.detF,ksp_ktx]

theorem unspace (a P) :
    ksp (X.F⁻¹ *ᵥ ktx 0 (ksp (X.place a P))) = P := by
  have eq (p : K4) : ktx 0 (ksp p) = p - ktx (p 0) 0 := by
    rw [eq_sub_iff_add_eq, ← ktx_add,zero_add,add_zero,ktx_ksp]
  rw [eq,Matrix.mulVec_sub,ksp_sub,h.untime,sub_zero,place,unmv h.detF,ksp_ktx]

omit h in
theorem sphere_exact (hp : P ∈ sphere) : ExactPrice 0 P :=
  let p := Lens.sphere_price hp
  ⟨p,by
    intro hi
    have := high_dot hi p
    rw [zero_add,show P ⬝ᵥ P = 1 from hp] at this
    exact Bright.one.low this⟩

theorem radiusSq (hp : P ∈ sphere) : Bright 0 (Lens.zz (X.sky P)) := by
  have low : Low 0 (ksp (X.sky P)) := by
    intro hi
    have i := (mv_high h.frame.inv_price (High.zero.ktx hi)).ksp
    rw [zero_add,sky,h.unspace] at i
    exact (sphere_exact hp).low i
  have p := (h.sky_price hp).ksp
  refine ⟨dot_pos low.ne_zero, (price_dot p p).mono (zero_add _).ge, ?_⟩
  rintro ⟨q,hq,pd⟩
  exact low ((price_of_dot pd).high (by linarith only [hq]))

theorem len_val (hp : P ∈ sphere) : Bright 0 (X.len P) :=
  (h.radiusSq hp).sqrt (zero_div _)

theorem dir_mem (hp : P ∈ sphere) : X.dir P ∈ sphere := by
  have e : X.len P ^ 2 = ksp (X.sky P) ⬝ᵥ ksp (X.sky P) :=
    K.sq_sqrt (h.radiusSq hp).pos.le
  change (_ • _) ⬝ᵥ (_ • _) = _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul, ← mul_assoc,
    ← sq,inv_pow, ← e]
  exact inv_mul_cancel₀ (pow_ne_zero _ (h.len_val hp).pos.ne')

theorem holds {p : K4} (hp : X.Q p p = 0) (hn : X.N p = 1) :
    ∃ P ∈ sphere, X.sky P = p := by
  let t := X.F⁻¹ *ᵥ p
  have e : X.place (t 0) (ksp t) = p := by
    rw [place,ktx_ksp]; exact mv_inv h.detF p
  have ht : t 0 = 1 := (h.lapse (t 0) (ksp t)).symm.trans (e ▸ hn)
  rw [ht] at e
  refine ⟨_, ?_, e⟩
  have := h.lorentz 1 1 (ksp t) (ksp t)
  rw [e, hp, mul_one, eq_comm, neg_add_eq_zero] at this
  exact this.symm

theorem covers [Silo.Warden.LowTheory] (hp : P ∈ sphere) :
    ∃ Z ∈ sphere, X.dir Z = P ∧
      ktx (-OpticK.root X.g P) P = (X.len Z)⁻¹ • X.sky Z := by
  let p := ktx (-OpticK.root X.g P) P
  have n : 0 < X.N p := by
    rw [h.lapse_eq]
    exact mul_pos (inv_pos.mpr h.lapse_root.pos)
      (h.frame.healthy.root_transverse (sphere_exact hp).ne_zero)
  have q : form X.g⁻¹ p p = 0 := h.frame.healthy.root_quad P
  let r := (X.N p)⁻¹
  have q' : X.Q (r • p) (r • p) = 0 := by
    rw [Q,form_smul,form_smul',q,mul_zero,mul_zero]
  have n' : X.N (r • p) = 1 := by
    rw [N,smul_dotProduct]; exact inv_mul_cancel₀ n.ne'
  obtain ⟨Z,hz,e⟩ := h.holds q' n'
  have sp : ksp (X.sky Z) = r • P := by rw [e,ksp_smul]; unfold p; rw [ksp_ktx]
  have rp : 0 < r := inv_pos.mpr n
  have l : X.len Z = r := by
    rw [len,Lens.radius,Lens.zz,sp,smul_dotProduct,dotProduct_smul,
      show P ⬝ᵥ P = 1 from hp,smul_eq_mul,smul_eq_mul,mul_one,←sq,K.sqrt_sq rp.le]
  refine ⟨Z,hz,?_,?_⟩
  · change (X.len Z)⁻¹ • _ = P
    rw [sp,l,inv_smul_smul₀ rp.ne']
  · rw [l,e,inv_smul_smul₀ rp.ne']

end Good

/-! ## Orthogonal changes of coordinates -/

structure Turn (X Y : Prism) (r : KMat 3 3) : Prop where
  left : X.Good
  right : Y.Good
  ortho : Ortho r
  g : Y.g = block r * X.g * (block r)ᵀ
  u : Y.u = block r *ᵥ X.u
  noise : Y.noise = X.noise

namespace Turn
variable {Y : Prism} {r : KMat 3 3} (h : Turn X Y r)
include h

theorem inv : Y.g⁻¹ = block r * X.g⁻¹ * (block r)ᵀ := by
  have l : (block r)⁻¹ = (block r)ᵀ := Matrix.inv_eq_left_inv h.ortho.block
  rw [h.g,Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv,l,
    Matrix.transpose_transpose,mul_assoc]

theorem action (p) :
    Y.g⁻¹ *ᵥ block r *ᵥ p = block r *ᵥ X.g⁻¹ *ᵥ p := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h.inv,mul_assoc,h.ortho.block,mul_one]

theorem form (p q) : Y.Q (block r *ᵥ p) (block r *ᵥ q) = X.Q p q := by
  rw [Q,Tone.form,h.action]
  exact h.ortho.block.dot _ _

theorem temporal : Y.T = block r *ᵥ X.T := by
  have dt : ktx 1 0 = (Pi.single 0 1 : K4) := by
    ext i; cases i using Fin.cases <;> simp
  have eq := congrFun (h.action (ktx 1 0)) 0
  rw [block_ktx,Matrix.mulVec_zero,Lens.time_rot,dt,Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at eq
  rw [h.left.t,h.right.t,temp,temp,block_ktx,Matrix.mulVec_zero]
  change Y.g⁻¹ 0 0 = X.g⁻¹ 0 0 at eq
  rw [eq]

theorem n : Y.n = block r *ᵥ X.n := by
  rw [Prism.n,h.temporal,h.action, ← Matrix.mulVec_neg]; rfl

theorem v : Y.v = block r *ᵥ X.v := by rw [Prism.v,h.u,h.action]; rfl
theorem lapse (p) : Y.N (block r *ᵥ p) = X.N p := by rw [N,h.n,h.ortho.block.dot]; rfl
theorem speed (p) : Y.U (block r *ᵥ p) = X.U p := by rw [U,h.v,h.ortho.block.dot]; rfl
theorem w : Y.w = X.w := by rw [Prism.w,h.temporal,h.speed]; rfl

theorem fabric :
    Y.fabric = block r * X.fabric * (block r)ᵀ := by
  rw [Prism.fabric,Prism.fabric,h.n,h.v,h.w,h.inv,weave_rotate,mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc]

/-- The induced change between tetrads. -/
theorem axes :
    ∃ A, Ortho A ∧ ∀ t Z, Y.place t (A *ᵥ Z) = block r *ᵥ X.place t Z := by
  let M (Z : KV 3) := block r *ᵥ X.place 0 Z
  let L : KV 3 →ₗ[K] KV 3 :=
    { toFun := fun Z => ksp (Y.F⁻¹ *ᵥ M Z)
      map_add' := by
        intro P Z
        unfold M place
        rw [← ksp_add, ← Matrix.mulVec_add, ← Matrix.mulVec_add, ← Matrix.mulVec_add,
          ← ktx_add, zero_add]
      map_smul' := by
        intro a Z
        unfold M place
        rw [RingHom.id_apply, ← ksp_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
          ← Matrix.mulVec_smul, ← ktx_smul, mul_zero] }
  let A := LinearMap.toMatrix' L
  have zero Z : Y.place 0 (A *ᵥ Z) = block r *ᵥ X.place 0 Z := by
    let z := Y.F⁻¹ *ᵥ M Z
    have sp : A *ᵥ Z = ksp z := LinearMap.toMatrix'_mulVec L Z
    have e : Y.place (z 0) (A *ᵥ Z) = block r *ᵥ X.place 0 Z := by
      rw [sp,place,ktx_ksp]; exact mv_inv h.right.detF _
    have t := congrArg Y.N e
    rw [h.right.lapse,h.lapse,h.left.lapse] at t
    rwa [t] at e
  refine ⟨A,Ortho.of_dot (fun P Z => ?_),fun t Z => ?_⟩
  · have eq := h.right.lorentz 0 0 (A *ᵥ P) (A *ᵥ Z)
    rw [zero,zero,h.form,h.left.lorentz] at eq
    exact add_left_cancel eq.symm
  · have split (X : Prism) Z : X.place t Z = t • X.T + X.place 0 Z := by
      rw [← place_time,place,place,place, ← Matrix.mulVec_add, ← ktx_add, add_zero, zero_add]
    rw [split Y,split X,h.temporal,zero,Matrix.mulVec_add,Matrix.mulVec_smul]

end Turn
end Prism

/-! ## Regularity of prism families -/

variable {B R : Type} [Reps B R] {D : Trials B} {p q : ℝ}

namespace Steady

theorem mul_zero_price {f g : B → K} (hf : Steady D p f) (hg : Steady D 0 g) :
    Steady D p (fun x => f x * g x) :=
  (hf.mul hg).mono (add_zero _).ge

theorem sq {f : B → K} (hf : Steady D p f) :
    Steady D (2*p) (fun x => f x ^ 2) := by simp only [two_mul,pow_two]; exact hf.mul hf

theorem div_fixed {f : B → K} {x : K} (hf : Steady D p f) (hx : Low q x) :
    Steady D (p-q) (fun s => f s / x) := by
  simp only [sub_eq_add_neg,div_eq_mul_inv]
  exact hf.mul (.const hx.inv)

theorem div_fixed0 {f : B → K} {x : K} (hf : Steady D p f) (hx : Low 0 x) :
    Steady D p (fun s => f s / x) :=
  (hf.div_fixed hx).mono (sub_zero _).ge

theorem weave {f g : B → K4} (hf : Steady D p f) (hg : Steady D q g) :
    Steady D (p+q) (fun s => Tone.weave (f s) (g s)) :=
  (Steady.const (Bright.two.low.inv.mono neg_zero.ge)).smul0
    ((Steady.matrix fun i j => (hf.apply i).mul (hg.apply j)).add
      ((Steady.matrix fun i j => (hg.apply i).mul (hf.apply j)).mono (add_comm ..).le))

variable {n : Type} {M : B → Matrix n n K}

theorem transpose (h : Steady D p M) :
    Steady D p (fun s => (M s)ᵀ) :=
  Steady.matrix fun i j => h.entry j i

end Steady

namespace Prism

structure Regular (D : Trials B) (b : ℝ) (F : B → Prism) : Prop where
  good {x} : x ∈ D.set → (F x).Good
  place : Steady D 0 (fun x => (F x).F)
  inv : Steady D 0 (fun x => (F x).g⁻¹)
  u : Steady D (-b) (fun x => (F x).u)
  noise : Steady D (-b) (fun x => (F x).noise)

namespace Regular
variable {b : ℝ} {F : B → Prism} (h : Regular D b F)
include h

theorem comp {B' R' : Type} [Reps B' R'] {D' : Trials B'} {f : B' → B}
    (hf : Trips D' D f) : Regular D' b (fun y => F (f y)) :=
  ⟨fun hy => h.good (hf.travels hy), h.place.comp hf,h.inv.comp hf,h.u.comp hf,h.noise.comp hf⟩

theorem temporal : Steady D 0 (fun x => (F x).T) :=
  h.place.mulVec0 (.ktx .one .zero)

theorem n : Steady D 0 (fun x => (F x).n) :=
  (h.inv.mulVec0 h.temporal).neg

theorem v : Steady D (-b) (fun x => (F x).v) :=
  h.inv.mulVec0 h.u

theorem w : Steady D (-b) (fun x => (F x).w) :=
  (h.temporal.dot0 h.v).div_fixed0 Bright.four.low

theorem fabric : Steady D (-b) (fun x => (F x).fabric) :=
  ((h.n.weave h.v).mono (zero_add _).ge).add
    ((h.w.smul h.inv).mono (add_zero _).ge)

variable {P : B → KV 3}

theorem sky (hp : Steady D 0 P) : Steady D 0 (fun x => (F x).sky (P x)) :=
  h.place.mulVec0 (.ktx .one hp)

theorem speed (hp : Steady D 0 P) :
    Steady D (-b) (fun x => (F x).U ((F x).sky (P x))) :=
  (h.sky hp).dot0 h.v

variable [ElemTheory]

theorem len (hp : Steady D 0 P) (hs : MapsTo P D.set sphere) :
    Steady D 0 (fun x => (F x).len (P x)) :=
  let s := (h.sky hp).ksp
  (s.dot0 s).sqrt0 (fun _ hx => ((h.good hx).radiusSq (hs hx)).low)

theorem dir [ArcTheory] (hp : Steady D 0 P) (hs : MapsTo P D.set sphere) :
    Steady D 0 (fun x => (F x).dir (P x)) :=
  ((h.len hp hs).inv0 fun _ hx => ((h.good hx).len_val (hs hx)).low).smul0
    (h.sky hp).ksp

end Regular
end Prism

/-! ## Motion -/

theorem Near.ktx {n : ℕ} {a b : K} {P Q : KV n} (h : Near p a b) (g : Near p P Q) :
    Near p (ktx a P) (ktx b Q) := by
  apply Near.pi
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => simp only [ktx_succ]; exact g.apply i

namespace Prism
variable {X Y : Prism} {P Q : KV 3}

theorem sky_near (h : Near p X.F Y.F) (g : Near p P Q) :
    Near p (X.sky P) (Y.sky Q) :=
  h.mulVec ((Near.refl .one).ktx g)

theorem dir_near (hx : X.Good) (hy : Y.Good) (hp : P ∈ sphere) (hq : Q ∈ sphere)
    (h : Near p X.F Y.F) (g : Near p P Q) : Near p (X.dir P) (Y.dir Q) :=
  let v := (sky_near h g).sp
  let l := (v.dot v).sqrt (dot_nonneg _) (dot_nonneg _) (hy.radiusSq hq).low
  (l.inv (hx.len_val hp).low (hy.len_val hq).low).smul v

theorem speed_diff (h : Near p X.F Y.F) (g : Near p P Q)
    (i : Near p X.g⁻¹ Y.g⁻¹) (pu : Price q X.u)
    {a : ℝ} (du : High a (X.u - Y.u)) (le : a ≤ p+q) :
    High a (X.U (X.sky P) - Y.U (Y.sky Q)) := by
  -- Switch dot order through transpose
  have t : Near p X.g⁻¹ᵀ Y.g⁻¹ᵀ :=
    ⟨fun m n => i.left.entry n m,fun m n => i.right.entry n m,
      high_matrix_iff.mpr fun m n => i.high.entry n m⟩
  have e := t.mulVec (sky_near h g)
  simp only [U,v,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
  refine High.sub_trans (b:=(Y.g⁻¹ᵀ *ᵥ Y.sky Q) ⬝ᵥ X.u) ?_ ?_
  · rw [← sub_dotProduct]; exact (high_dot e.high pu).mono le
  · rw [← dotProduct_sub, dotProduct_comm]; exact (high_dot du e.right).mono (add_zero _).ge

end Prism

end

/-!
# Response of the aiming kernel

At a point. A lens (pair of shells of carriers), prism data
(including a tetrad and polarization; see Polar), and a function v
on the sphere.

The powers will be proportional to H+v and H-v at the two speeds,
meaning we use v to modulate around a positive pedestal H.

* At the pedestal, the mean response (including tile response) is
  a mere quadratic, because transverse terms vanish by isotropy.
* In the modulation term, the difference of kernels appears. To
  leading order this gives `U² L` in tetrad coordinates (with U a
  linear form), i.e., after averaging and dividing by mass the
  response gives `U² T(v)`. There's an error but our angular moment
  bound means it gains nearly ℓ in price.
-/

section
open ZoomCalc Set
open scoped Matrix

variable [Zoom]

theorem kernel_smul (G A : KMat 4 4) (p k) (c : K) :
    kernel G A (c • p) k = c^2 * kernel G A p k := by
  simp only [kernel,form_smul,form_smul']
  rcases eq_or_ne c 0 with rfl|hn
  · simp
  rcases eq_or_ne (form G p k) 0 with e|e
  · simp [e]
  field_simp

namespace Lens

def balance (b : Bool) (H v : K) : K :=
  if b then H-v else H+v

variable (s : Lens) (X : Prism)

/-- The carrier covector at k. -/
def carrier (b : Bool) (k : K4) := X.F *ᵥ (k + s.step b)

/-- The complete kernel, tested at sky P, including tile. -/
def echo (b : Bool) (P : KV 3) (k : K4) :=
  kernel X.g⁻¹ X.fabric (X.sky P) (s.carrier X b k) +
    X.noise * kernel X.g⁻¹ X.fabric (X.sky P) X.u

def speed (P : KV 3) := X.U (X.sky P)

/-- Transverse speed component. -/
def across (P : KV 3) (k : K4) := X.U (X.place 0 (tau P k))

def pitch := (1 + X.noise) * X.w

def floorCoeff := -(X.noise * X.U X.u) / 4

def center (P : KV 3) :=
  pitch X * speed X P + floorCoeff X

/-- The matrix giving the mean echo on the nominal cone. -/
def ped (b : Bool) :=
  s.level b • weave X.v X.v +
    s.total • (pitch X • weave X.n X.v + floorCoeff X • weave X.n X.n)

/-- The residual when differencing the echoes for the two speeds. -/
def rest (P : KV 3) (k : K4) :=
  s.R P k * speed X P * (across X P k - s.d false P k * speed X P) / 2

/-- The response with the two power densities, after dividing by mass. -/
def reply (P : KV 3) (H : K) (v : KV 3 → K) :=
  (s.mean (fun k => balance false H (v (aim k)) * s.echo X false P k) +
   s.mean (fun k => balance true H (v (aim k)) * s.echo X true P k)) / s.mass

theorem carrier_eq (b k) :
    s.carrier X b k = X.place (s.t b k) (ksp k) := by
  rw [carrier,s.step_eq]; rfl

variable {s X} {P : KV 3} {k : K4}

theorem carrier_add (b) :
    s.carrier X b k = y P k • X.sky P + s.d b P k • X.T + X.place 0 (tau P k) := by
  rw [s.carrier_eq, ← Prism.place_time]
  simp only [Prism.sky,Prism.place, ← Matrix.mulVec_smul, ← Matrix.mulVec_add,
    ← ktx_smul, ← ktx_add, mul_one, add_zero, d, add_sub_cancel, tau]

theorem carrier_split (b) :
    X.U (s.carrier X b k) =
      y P k * speed X P + s.d b P k * (4 * X.w) + across X P k := by
  rw [carrier_add (P:=P),Prism.U,add_dotProduct,add_dotProduct,
    smul_dotProduct,smul_dotProduct]
  have : 4 * X.w = X.U X.T := by rw [Prism.w]; ring
  rw [this]
  rfl

section
variable (h : X.Good)
include h

theorem carrier_form (b) : form X.g⁻¹ (X.sky P) (s.carrier X b k) = -s.d b P k := by
  rw [← Prism.Q,Prism.sky,s.carrier_eq,h.lorentz,one_mul,d,neg_sub,y,
    sub_eq_neg_add]

theorem carrier_mass (b) :
    form X.g⁻¹ (s.carrier X b k) (s.carrier X b k) = -(s.t b k ^ 2 - zz k) := by
  rw [← Prism.Q,s.carrier_eq,h.lorentz,sq,neg_sub,sub_eq_neg_add,zz]

theorem carrier_value (hk : s.Band k) (b) :
    ExactPrice 0 (s.carrier X b k) := by
  rw [s.carrier_eq]
  refine ⟨h.place_price (hk.t_val b).price hk.price_sp, fun hi => (hk.t_val b).low ?_⟩
  have := mv_high h.frame.inv_price hi
  rw [zero_add,Prism.place,unmv h.detF] at this
  exact this.apply 0

theorem tile_value (hp : P ∈ sphere) (hu : speed X P ≠ 0) :
    kernel X.g⁻¹ X.fabric (X.sky P) X.u =
      X.w * speed X P - X.U X.u / 4 := by
  unfold speed at *
  rw [kernel,h.on_sky hp,X.fabric_form,h.n_u,h.lapse_one,
    ← X.u_eq, ← Prism.Q, ← X.u_eq, ← Prism.Q, ← X.u_eq]
  field_simp; ring

theorem echo_value (hp : P ∈ sphere) (hu : speed X P ≠ 0)
    (hk : s.Band k) (b) :
    s.echo X b P k =
      (speed X P)^2 * s.S b P k + center X P +
        (speed X P / 2) * (across X P k * s.i b P k) := by
  have hd := (hk.d_pos hp b).ne'
  have ey : y P k = s.t b k - s.d b P k := (sub_sub_cancel ..).symm
  have en : X.N (s.carrier X b k) = s.t b k := by rw [s.carrier_eq,h.lapse]
  rw [echo,tile_value h hp hu,kernel,h.on_sky hp,X.fabric_form,en,h.lapse_one,
    Prism.Q,carrier_form h,carrier_mass h,carrier_split (P:=P),
    S,tt_eq hp,i,ey,center,pitch,floorCoeff,← speed]
  field_simp
  ring

theorem ped_value (b P) :
    form (s.ped X b) (X.sky P) (X.sky P) =
      (speed X P)^2 * s.level b + center X P * s.total := by
  simp only [ped,form_on_add,form_on_smul,weave_quad]
  rw [← Prism.N,h.lapse_one,← Prism.U,← speed,center]
  ring

end

theorem S_diff (hp : P ∈ sphere) (hk : s.Band k) :
    s.S false P k - s.S true P k =
      s.L P k - s.R P k * s.d false P k / 2 := by
  have h := (hk.d_pos hp true).ne'
  have h' := (hk.d_pos hp false).ne'
  rw [d_gap] at h
  simp only [S,L,R,i,d_gap,s.time_gap]
  field_simp; ring

theorem i_diff (hp : P ∈ sphere) (hk : s.Band k) :
    s.i false P k - s.i true P k = s.R P k := by
  have h := (hk.d_pos hp true).ne'
  have h' := (hk.d_pos hp false).ne'
  rw [d_gap] at h
  simp only [R,i,d_gap]
  field_simp; ring

theorem echo_diff (h : X.Good) (hp : P ∈ sphere) (hu : speed X P ≠ 0)
    (hk : s.Band k) :
    s.echo X false P k - s.echo X true P k =
      (speed X P)^2 * s.L P k + s.rest X P k := by
  rw [echo_value h hp hu hk, echo_value h hp hu hk, rest, add_sub_add_comm,
    add_sub_add_right_eq_sub,← mul_sub,← mul_sub,← mul_sub,S_diff hp hk,i_diff hp hk]
  ring

/-! ## Prices and regularity on the band -/

theorem price_rest (h : X.Good) {a q : ℝ} (pv : Price a X.v)
    (e : Resolution s P k q) :
    Price (2*a + 2*s.ell - 3*q) (s.rest X P k) := by
  have ps : Price a (speed X P) :=
    (price_dot (h.sky_price e.hp) pv).mono (zero_add _).ge
  have pa : Price (q+a) (across X P k) :=
    price_dot ((mv_price h.frame.price (.ktx .zero e.price_tau)).mono (zero_add _).ge) pv
  have pt := pa.sub ((e.dval.price.mul ps).mono (by linarith only [e.nonneg]))
  exact (((e.R_val.price.mul ps).mul pt).div Bright.two.low).mono (by linarith only)

theorem lift_across (hp : P ∈ sphere) :
    LiftsOn (across X P) s.shell := by
  refine lifts_dot ((LiftsOn.const X.F).mulVec ?_) (.const X.v)
  apply LiftsOn.pi
  intro j
  cases j using Fin.cases with
  | zero => exact .const _
  | succ j => simp only [ktx_succ]; exact (s.read hp).ltau.apply j

theorem lift_rest (hp : P ∈ sphere) :
    LiftsOn (s.rest X P) s.shell := by
  change LiftsOn (fun k => s.rest X P k) _
  simp only [rest,div_eq_mul_inv]
  exact (((s.read hp).lR.mul (.const _)).mul
    ((lift_across hp).sub (((s.read hp).ld _).mul (.const _)))).mul (.const _)

theorem lift_echo (h : X.Good) (hp : P ∈ sphere) (hu : speed X P ≠ 0) (b) :
    LiftsOn (s.echo X b P) s.shell :=
  ((((LiftsOn.const _).mul ((s.read hp).lS _)).add (.const _)).add
    ((LiftsOn.const _).mul ((lift_across hp).mul ((s.read hp).li _)))).congr
      fun _ hk => (echo_value h hp hu hk b).symm

theorem Curve.aS [ArcTheory] {P : K → KV 3} {k : K → K4}
    (h : s.Curve P k) (b) : Arc (fun t => s.S b (P t) (k t)) := by
  simp only [S,div_eq_mul_inv]
  exact ((((h.atime _).mul (h.ai _)).mul (.const _)).sub (.const _)).add
    (((arc_dot h.atau h.atau).mul ((h.ai _).pow _)).mul (.const _))

theorem arc_echo [ArcTheory] {k : K → K4}
    (h : X.Good) (hp : P ∈ sphere) (hu : speed X P ≠ 0)
    (a : Arc k) (m : MapsTo k delta s.shell)
    (n : ∀ t ∈ delta, High (3*s.ell) (k t - k 0)) (b) :
    Arc (fun t => s.echo X b P (k t)) := by
  have c : s.Curve (fun _ => P) k :=
    ⟨fun _ _ => hp,m,.const _,a,(fun _ _ => by rw [sub_self]; exact .zero),n⟩
  have d : Arc (fun t => across X P (k t)) :=
    arc_dot (((Arc.const _).ktx c.atau).linear (Matrix.toLin' X.F)) (.const X.v)
  exact ((((Arc.const _).mul (c.aS _)).add (.const _)).add
    ((Arc.const _).mul (d.mul (c.ai _)))).congr
      fun _ ht => (echo_value h hp hu (m ht) b).symm

theorem across_flip (hp : P ∈ sphere) :
    across X P (block (axis P) *ᵥ k) = -across X P k := by
  have eq : ktx 0 (-tau P k) = -ktx 0 (tau P k) := by
    ext j
    cases j using Fin.cases <;> simp
  rw [across,transverse hp,Prism.U,Prism.place,eq,Matrix.mulVec_neg,neg_dotProduct]
  rfl

/-! ## Means -/

theorem mean_const (s : Lens) (x : K) :
    s.mean (fun _ => x) = x * s.total := by
  rw [total, ← meter_mul]; simp only [mul_one]

section
variable [IntegrationTheory] [GenericTheory] [Pack.LinChangeTheory]

theorem mean_echo (h : X.Good) (hp : P ∈ sphere) (hu : speed X P ≠ 0) (b) :
    s.mean (s.echo X b P) = form (s.ped X b) (X.sky P) (X.sky P) := by
  have z : s.mean (fun k => across X P k * s.i b P k) = 0 := by
    refine odd (axis_ortho P) ((lift_across hp).mul ((s.read hp).li _)) fun k _ => ?_
    have e := s.i_rot (axis_ortho P) b P k
    rw [axial hp] at e
    rw [across_flip hp, e, neg_mul]

  rw [ped_value h,mean,s.scanner.congr (fun _ hk => echo_value h hp hu hk b),
    meter_add,meter_add,meter_mul,meter_mul,
    ← mean,s.mean_S _ hp, ← mean,s.mean_const, ← mean,z,mul_zero,add_zero]

/-- Pedestal tensor. -/
def pedestal (s : Lens) (X : Prism) (H : K) :=
  (H / s.mass) • (s.ped X false + s.ped X true)

variable {v : KV 3 → K} {H : K}

theorem reply_eq (h : X.Good) (hp : P ∈ sphere) (hu : speed X P ≠ 0) :
    s.reply X P H v - form (s.pedestal X H) (X.sky P) (X.sky P) -
      (speed X P)^2 * s.T v P =
    s.mean (fun k => v (aim k) * s.rest X P k) / s.mass := by
  have e (k) (hk : k ∈ s.shell) :
      balance false H (v (aim k)) * s.echo X false P k +
        balance true H (v (aim k)) * s.echo X true P k =
      H * (s.echo X false P k + s.echo X true P k) +
        (speed X P)^2 * (v (aim k) * s.L P k) + v (aim k) * s.rest X P k := by
    simp only [balance,Bool.false_eq_true,↓reduceIte]
    linear_combination v (aim k) * echo_diff h hp hu hk

  rw [pedestal,form_on_smul,form_on_add,← mean_echo h hp hu,← mean_echo h hp hu,reply,T]
  simp only [mean]
  rw [← meter_add,s.scanner.congr e,meter_add,meter_add,meter_mul,meter_mul,meter_add]
  ring

theorem price_reply [ElemTheory] [ArcTheory] (h : X.Good)
    (hp : P ∈ sphere) (hu : speed X P ≠ 0) {p a : ℝ} (px : Price a X.v)
    (hl : LiftsOn v sphere) (pv : ∀ P ∈ sphere, Price p (v P)) :
    Price (p + 2*a + s.ell)
      (s.reply X P H v - form (s.pedestal X H) (X.sky P) (X.sky P) -
        (speed X P)^2 * s.T v P) := by
  rw [reply_eq h hp hu]
  refine (s.moment_bound hp ((s.aim_lift hl).mul (lift_rest hp)) ?_).quotient
  intro k q e
  exact ((pv _ e.band.aim_mem).mul (price_rest h px e)).mono (by linarith only)

end

/-! ## Pedestal properties -/

theorem ped_symm (b) : (s.ped X b).IsSymm :=
  ((weave_symm ..).smul _).add
    ((((weave_symm ..).smul _).add ((weave_symm ..).smul _)).smul _)

theorem pedestal_symm (H) : (s.pedestal X H).IsSymm :=
  ((ped_symm _).add (ped_symm _)).smul _

variable {Y : Prism} {r : KMat 3 3}

theorem ped_turn (h : X.Turn Y r) (b) :
    s.ped Y b = block r * s.ped X b * (block r)ᵀ := by
  simp only [ped,h.v,h.n,pitch,floorCoeff,
    h.w,h.noise,h.u,h.speed,mul_add,mul_smul_comm,add_mul,smul_mul_assoc]
  rw [weave_rotate,weave_rotate,weave_rotate]

theorem pedestal_turn (h : X.Turn Y r) (H) :
    s.pedestal Y H = block r * s.pedestal X H * (block r)ᵀ := by
  rw [pedestal,pedestal,ped_turn h,ped_turn h,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]

variable {B M : Type} [Reps B M] {D : Trials B}
variable [GenericTheory] [IntegrationTheory]
variable {a : ℝ} {F : B → Prism}

theorem ped_steady (h : Prism.Regular D a F) (ha : 0 ≤ a) (b) :
    Steady D (-2*s.ell - 3*a) (fun x => s.ped (F x) b) := by
  have pp : Steady D (-2*a) (fun x => pitch (F x)) :=
    (((Steady.one.mono (neg_nonpos.mpr ha)).add h.noise).mul h.w).mono (by linarith only)
  have pf : Steady D (-3*a) (fun x => floorCoeff (F x)) :=
    ((h.noise.mul (h.u.dot h.v)).neg.div_fixed0 Bright.four.low).mono (by linarith only)
  apply Steady.add
  · exact ((Steady.const (s.level_price b)).smul (h.v.weave h.v)).mono (by linarith only [ha])
  · apply (Steady.const s.total_price).smul0
    exact ((pp.smul (h.n.weave h.v)).mono (by linarith only [s.pos])).add
      ((pf.smul (h.n.weave h.n)).mono (by linarith only [s.pos]))

theorem pedestal_steady [ElemTheory] [FourierTheory] (h : Prism.Regular D a F) (ha : 0 ≤ a)
    {p : ℝ} {H : K} (hp : Price p H) :
    Steady D (p - 20*s.ell - 3*a) (fun x => s.pedestal (F x) H) :=
  ((Steady.const (hp.div s.mass_low)).smul
    ((ped_steady h ha _).add (ped_steady h ha _))).mono (by linarith only)

end Lens

end

/-!
# Sampling the two speeds on a lattice

Still in tetrad coordinates. We can only use carriers at images
of lattice points by a given linear map M. We give the amplitude,
whose squared value (times two) is the desired power. Since M gives
a very fine mesh relative to all widths, the kernel sum represents
the desired integral exactly in K.

Note our convention: clear the factor of two in the amplitude;
include the matrix Jacobian there too. The launch cutoff isn't
included at this stage.
-/

namespace Lens
open ZoomCalc Set
open scoped Matrix

variable [Zoom] (s : Lens)

/-- Amplitude on one band, with constant factor omitted. -/
def tint (H : K) (v : KV 3 → K) (b : Bool) (k : K4) :=
  s.mask k * K.sqrt (balance b H (v (aim k)))

/-- Amplitude covering both bands. -/
def shade (H : K) (v : KV 3 → K) (k : K4) :=
  s.tint H v false (k - s.step false) + s.tint H v true (k - s.step true)

/-- Constant normalization. -/
def normer := K.sqrt (1 / (2*s.mass))

/-- Full amplitude for a label j. -/
def paint (H : K) (v : KV 3 → K) (M : KMat 4 4) (j : K4) :=
  s.normer * K.sqrt |M.det| * s.shade H v (M *ᵥ j)

/-- Pedestal dominates the modulation. -/
structure Full (p : ℝ) (H : K) (v : KV 3 → K) : Prop where
  bright : Bright p H
  high : ∀ P ∈ sphere, High p (v P)

variable {s} {H : K} {p a q : ℝ} {v : KV 3 → K} {P : KV 3} {k : K4}

theorem Full.side (h : Full p H v) (hp : P ∈ sphere) (b) :
    Bright p (balance b H (v P)) := by
  apply h.bright.move
  cases b
  · change High p (H + v P - H)
    rw [add_sub_cancel_left]
    exact h.high P hp
  · change High p (H - v P - H)
    rw [sub_eq_add_neg H,add_sub_cancel_left]
    exact (h.high P hp).neg

theorem tint_sq (h : Full p H v) (b k) :
    s.tint H v b k ^ 2 = s.weight k * balance b H (v (aim k)) := by
  rw [tint,mul_pow,weight]
  by_cases e : s.mask k = 0
  · rw [e]; simp
  rw [K.sq_sqrt (h.side (s.support e).aim_mem b).pos.le]

theorem tint_band {b} (h : s.tint H v b k ≠ 0) : s.Band k :=
  s.support (left_ne_zero_of_mul h)

theorem tint_price (h : Full p H v) (b k) :
    Price (p/2) (s.tint H v b k) := by
  rw [tint]
  by_cases e : s.mask k = 0
  · rw [e,zero_mul]; exact .zero
  exact ((s.price_mask k).mul (h.side (s.support e).aim_mem b).price.sqrt).mono
    (zero_add _).ge

theorem shade_sq :
    s.shade H v k ^ 2 = s.tint H v false (k - s.step false) ^ 2 +
      s.tint H v true (k - s.step true) ^ 2 := by
  rw [shade]
  by_cases h : s.tint H v false (k - s.step false) = 0
  · rw [h]; ring
  by_cases g : s.tint H v true (k - s.step true) = 0
  · rw [g]; ring
  exact ((tint_band h).disjoint (tint_band g) (by rw [sub_add_cancel,sub_add_cancel])).elim

theorem shade_price (h : Full p H v) (k) : Price (p/2) (s.shade H v k) :=
  (tint_price h ..).add (tint_price h ..)

theorem shade_band (h : s.shade H v k ≠ 0) : ∃ b, s.Band (k - s.step b) := by
  rw [shade] at h
  by_cases e : s.tint H v false (k - s.step false) = 0
  · rw [e,zero_add] at h
    exact ⟨_,tint_band h⟩
  exact ⟨_,tint_band e⟩

theorem normer_price [GenericTheory] [IntegrationTheory] [ElemTheory] [FourierTheory] :
    Price (-9*s.ell) s.normer :=
  ((Price.one.div (Bright.two.low.mul s.mass_low)).sqrt).mono (by linarith only)

/-! ## Equivariance -/

theorem step_rot (A : KMat 3 3) (b) : block A *ᵥ s.step b = s.step b := by
  rw [step,block_ktx,Matrix.mulVec_zero]

theorem shade_rot {v' : KV 3 → K} {A : KMat 3 3} (h : Ortho A)
    (e : ∀ P ∈ sphere, v (A *ᵥ P) = v' P) :
    s.shade H v (block A *ᵥ k) = s.shade H v' k := by
  have same b (k) : s.tint H v b (block A *ᵥ k) = s.tint H v' b k := by
    rw [tint,tint,s.mask_rot h,aim_rot h]
    by_cases he : s.mask k = 0
    · rw [he,zero_mul,zero_mul]
    rw [e _ (s.support he).aim_mem]
  rw [shade,shade, ← same, ← same]
  rw [Matrix.mulVec_sub,Matrix.mulVec_sub,step_rot,step_rot]

theorem paint_rot {v' : KV 3 → K} {A : KMat 3 3} (h : Ortho A)
    (e : ∀ P ∈ sphere, v (A *ᵥ P) = v' P) (M j) :
    s.paint H v (block A * M) j = s.paint H v' M j := by
  rw [paint,paint, ← Matrix.mulVec_mulVec,shade_rot h e,Matrix.det_mul,
    abs_mul,h.block.abs_det,one_mul]

/-! ## Regularity -/

section lifts
variable {B R : Type} [Reps B R] {D : Set B}

theorem lift_balance {f : B → K} (hf : LiftsOn f D) (b) :
    LiftsOn (fun x => balance b H (f x)) D := by
  cases b
  · exact (LiftsOn.const _).add hf
  · exact (LiftsOn.const _).sub hf

variable {v : B → KV 3 → K} {k : B → K4} {s : Lens}

theorem lift_tint (h : ∀ x ∈ D, Full p H (v x))
    (hl : LiftsOn (Function.uncurry v) (D ×ˢ sphere)) (hk : LiftsOn k D) (b) :
    LiftsOn (fun x => s.tint H (v x) b (k x)) D := by
  let V := D ∩ k ⁻¹' s.shell
  refine lifts_mul (V:=V) (p:=p/2) (s.lifts_mask.comp hk (fun _ _ => trivial)) ?_
    (fun _ hx ne => ⟨hx,s.support ne⟩) ?_
  · refine (lift_balance ?_ b).sqrt
    exact hl.comp (.pair .id (s.lifts_aim.comp (hk.mono inter_subset_left) (fun _ hx => hx.2)))
      fun _ hx => ⟨hx.1,Band.aim_mem hx.2⟩
  · exact fun _ hx => ((h _ hx.1).side (Band.aim_mem hx.2) b).price.sqrt

theorem lift_shade (h : ∀ x ∈ D, Full p H (v x))
    (hl : LiftsOn (Function.uncurry v) (D ×ˢ sphere)) (hk : LiftsOn k D) :
    LiftsOn (fun x => s.shade H (v x) (k x)) D :=
  (lift_tint h hl (hk.sub (.const _)) _).add (lift_tint h hl (hk.sub (.const _)) _)

end lifts

section arcs
variable {v : K → KV 3 → K} {k : K → K4}

theorem arc_balance {f : K → K} (a : Arc f) (b) :
    Arc (fun t => balance b H (f t)) := by
  cases b
  · exact (Arc.const _).add a
  · exact (Arc.const _).sub a

variable [ElemTheory] [ArcTheory]

theorem aim_track (ha : a ≤ 3*s.ell) (c : Arc k) (m : MapsTo k delta s.shell)
    (d : ∀ t ∈ delta, High (3*s.ell) (k t - k 0)) :
    Track a (fun t => aim (k t)) :=
  ⟨s.arc_aim c m,fun _ ht => Band.aim_mem (m ht),
    fun _ ht => (Band.near_aim (m zero_mem_delta) (d _ ht)).mono ha⟩

variable (ha : a ≤ 3*s.ell)
variable (h : ∀ t ∈ delta, Full p H (v t))
variable (av : ∀ P, Track a P → Arc (fun t => v t (P t)))
include ha h av

theorem arc_tint (c : Arc k) (d : ∀ t ∈ delta, High (3*s.ell) (k t - k 0)) (b) :
    Arc (fun t => s.tint H (v t) b (k t)) := by
  by_cases e : ∃ t ∈ delta, s.tint H (v t) b (k t) ≠ 0
  · obtain ⟨t,ht,g⟩ := e
    have m := s.enters d ht (tint_band g)
    have br x (hx : x ∈ delta) := (h x hx).side (Band.aim_mem (m hx)) b
    have ar := av _ (aim_track ha c m d)
    exact (s.arc_mask c m).mul ((arc_balance ar b).sqrt (br _ zero_mem_delta).low
      (fun _ hx => (br _ hx).price.sub (br _ zero_mem_delta).price))
  push Not at e
  exact (Arc.const _).congr (fun _ ht => (e _ ht).symm)

theorem arc_shade (c : Arc k) (d : ∀ t ∈ delta, High (3*s.ell) (k t - k 0)) :
    Arc (fun t => s.shade H (v t) (k t)) :=
  let hd b t (ht : t ∈ delta) :
      High (3*s.ell) ((k t - s.step b) - (k 0 - s.step b)) := by
    rw [sub_sub_sub_cancel_right]; exact d _ ht
  (arc_tint ha h av (c.sub (.const _)) (hd _) _).add
    (arc_tint ha h av (c.sub (.const _)) (hd _) _)

end arcs

/-! ## Exact sampling -/

/-- The lattice integral calculates a given value. -/
def Computes (f : K4 → K) (x : K) :=
  IntegrableZ f gridZ ∧ integralZ gridZ f = x

namespace Computes

variable {f g : K4 → K} {x y : K}

theorem add [GenericTheory] (h : Computes f x) (h' : Computes g y) :
    Computes (fun j => f j + g j) (x+y) :=
  ⟨h.1.add h'.1,by rw [integralZ_add,h.2,h'.2]⟩

theorem mul (h : Computes f x) (c : K) :
    Computes (fun j => c * f j) (c * x) :=
  ⟨h.1.const_smul c,by rw [← h.2, ← smul_eq_mul, ← integralZ_smul]; rfl⟩

theorem zero [GenericTheory] : Computes (fun _ => 0) 0 :=
  ⟨IntegrableZ.zero _,integralZ_zero _⟩

variable [IntegrationTheory] [FourierTheory] [Pack.LinChangeTheory]

/-- Lattice image with fine enough pitch, Jacobian included. -/
theorem pull (hi : IntegrableZ f volumeZ) (hh : ∀ k, Hol f (disc a k))
    {M : KMat 4 4} (hd : M.det ≠ 0) (hm : Price q M) (lt : a < q) (t : K4) :
    Computes (fun j => |M.det| * f (M *ᵥ j + t)) (integralZ volumeZ f) := by
  have it := translate_integrable hi t
  have ij := integ_mulVec hd it
  have hol (j) : Hol (fun j => f (M *ᵥ j + t)) (disc (a-q) j) := by
    intro F arc maps
    refine hh (M *ᵥ j + t) ((arc.linear (Matrix.toLin' M)).add (.const _)) fun z hz => ?_
    change High a ((M *ᵥ F z + t) - (M *ᵥ j + t))
    rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    exact (mv_high hm (mem_disc.mp (maps hz))).mono (by linarith only)
  have c : Computes (fun j => f (M *ᵥ j + t)) (|M.det|⁻¹ * integralZ volumeZ f) :=
    ⟨also_grid ij,by
      rw [grid_equals_volume ij hol (sub_neg.mpr lt), volume_mulVec hd it,volumeZ_translate t hi]⟩
  simpa only [mul_inv_cancel_left₀ (abs_ne_zero.mpr hd)] using c.mul |M.det|

end Computes

/-- Kernel against the carrier M j. -/
def sounding (X : Prism) (P : KV 3) (M : KMat 4 4) (j : K4) :=
  kernel X.g⁻¹ X.fabric (X.sky P) (X.F *ᵥ M *ᵥ j) +
    X.noise * kernel X.g⁻¹ X.fabric (X.sky P) X.u

theorem echo_sounding (X : Prism) (b P M j) :
    s.echo X b P (M *ᵥ j - s.step b) = sounding X P M j := by
  rw [echo,carrier,sub_add_cancel]; rfl

section

variable [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory]
variable [FourierTheory] [Pack.LinChangeTheory]
variable {X : Prism} (h : X.Good)
variable (hp : P ∈ sphere) (hu : speed X P ≠ 0)
variable (ha : a ≤ 3*s.ell) (hv : Angular a q v)
variable {M : KMat 4 4} {m : ℝ} (hd : M.det ≠ 0) (hm : Price m M) (lt : 3*s.ell < m)
variable (full : Full p H v)
include h hp hu ha hv hd hm lt full

theorem sample_side (b) :
    Computes
      (fun j => |M.det| * (s.tint H v b (M *ᵥ j - s.step b)^2 * sounding X P M j))
      (s.mean (fun k => balance b H (v (aim k)) * s.echo X b P k)) := by
  let f k := s.weight k * (balance b H (v (aim k)) * s.echo X b P k)
  have hi : IntegrableZ f volumeZ :=
    s.scanner.integ ((lift_balance (s.aim_lift hv.lifts) b).mul (lift_echo h hp hu b))
  have hol (k) : Hol f (disc (3*s.ell) k) := by
    intro F ar maps
    have d t (ht : t ∈ delta) : High (3*s.ell) (F t - F 0) :=
      (mem_disc.mp (maps ht)).sub_trans (mem_disc.mp (maps zero_mem_delta)).sub_symm
    by_cases e : ∃ t ∈ delta, f (F t) ≠ 0
    · obtain ⟨_,ht,g⟩ := e
      have band := s.enters d ht (s.scanner.mem (left_ne_zero_of_mul g))
      have av := hv.arc (aim_track ha ar band d)
      exact (s.hol_weight k ar maps).mul
        ((arc_balance av b).mul (arc_echo h hp hu ar band d b))
    push Not at e
    exact (Arc.const _).congr fun _ ht => (e _ ht).symm

  have eq (j : K4) : s.tint H v b (M *ᵥ j - s.step b)^2 * sounding X P M j =
      f (M *ᵥ j + -s.step b) := by
    rw [tint_sq full, ← echo_sounding (s:=s) X b P M j, mul_assoc,sub_eq_add_neg]
  simp only [eq]
  exact Computes.pull hi hol hd hm lt _

theorem sample_reply :
    Computes (fun j => 2 * s.paint H v M j ^ 2 * sounding X P M j)
      (s.reply X P H v) := by
  have n : s.normer^2 = 1 / (2*s.mass) :=
    K.sq_sqrt (one_div_nonneg.mpr (mul_nonneg (by norm_num) s.mass_nonneg))
  have side := sample_side h hp hu ha hv hd hm lt full
  rw [reply,div_eq_inv_mul]
  convert (Computes.add (side false) (side true)).mul s.mass⁻¹ using 1
  funext j
  rw [paint,mul_pow,mul_pow,n,shade_sq,K.sq_sqrt (abs_nonneg _),div_eq_inv_mul,
    mul_inv_rev]
  ring

end

end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
