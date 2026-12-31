module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Pilot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Belt computation of screen geometry

Here we begin showing the guarantees of a bow (ADS `tprivate`).
`ReadyPath` describes the warm geometric inputs plus the
positioning-tool law. We compute the exact screen formulas,
and compare to the flat Gram, including rate. In particular
the wavefront divergence in one direction gives the torque.

For clarity: we use ruling parameter σ (also written `s`)
in normalized belt coordinates. On the lens side there's a
factor `len` on labels, also included in our choice of
direction `p`. This makes physical `rate` directly comparable
to the dimensionless flat rate.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped KSolve ZoomCalc.KRing KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]
open Set Function ZoomCalc.BigZ DSL Stave Relay.Lens Wing

variable {ρ : Type}
local notation "V" => (ρ → K)

variable {w : ℝ} {g : Grade} {c : Setup K} {L : (ρ → K) → Load K}
variable {m : Mount K} {a U : Space K}

/-! ## Labels -/

def splice {A : Type} (u : Coord A) : Space A :=
  ![u.1 0, u.1 1, u.1 2, u.2]

def splitLabel {A : Type} (a : Space A) : Coord A :=
  ((fun i => a i.castSucc), a 3)

theorem splice_unit (i) : splice (unit i) = Pi.single i 1 := by
  refine funext (four ?_ ?_ ?_ ?_) <;> rw [Pi.single_apply] <;> rfl

theorem into_add (c : Setup K) (u v) : c.into (u+v) = c.into u + c.into v :=
  funext (four (mul_add ..) (mul_add ..) (mul_add ..) (mul_add ..))

theorem out_add (c : Setup K) (x y) : c.out (x+y) = c.out x + c.out y :=
  smul_add c.len (splitLabel x) (splitLabel y)

theorem into_y (c : Setup K) (u) : c.into u 2 = u.1 2 / c.len := by
  rw [div_eq_inv_mul]; rfl

theorem into_s (c : Setup K) (u) : c.into u 3 = u.2 / c.len := by
  rw [div_eq_inv_mul]; rfl

theorem into_t (c : Setup K) (u) : c.into u 0 = c.len⁻¹ * u.1 0 := rfl
theorem into_z (c : Setup K) (u) : c.into u 1 = c.len⁻¹ * u.1 1 := rfl

theorem set₀ (a s) : setTime a s 0 = a 0 := rfl
theorem set₁ (a s) : setTime a s 1 = a 1 := rfl
theorem set₂ (a s) : setTime a s 2 = a 2 := rfl
theorem set₃ (a s) : setTime a s 3 = s := rfl

theorem to_set {a b : Space K} {s} (h₀ : a 0 = b 0) (h₁ : a 1 = b 1)
    (h₂ : a 2 = b 2) (h₃ : a 3 = s) : a = setTime b s :=
  funext (four h₀ h₁ h₂ h₃)

theorem into_set (c : Setup K) (u) (s : K) :
    c.into (u.1,s) = setTime (c.into u) (s/c.len) :=
  to_set
    ((into_t c (u.1,s)).trans (into_t c u).symm)
    ((into_z c (u.1,s)).trans (into_z c u).symm)
    ((into_y c (u.1,s)).trans (into_y c u).symm)
    (into_s c (u.1,s))

section
variable {X : Type} [Add X] [SMul K X] {x v : X}

theorem has_splice {f : X → Coord K} {b} (hf : HasDifZ f x v b) :
    HasDifZ (fun y => splice (f y)) x v (splice b) :=
  has_vec (hf.fst.apply _) (hf.fst.apply _) (hf.fst.apply _) hf.snd

theorem has_split {f : X → Space K} {b} (hf : HasDifZ f x v b) :
    HasDifZ (fun y => splitLabel (f y)) x v (splitLabel b) :=
  HasDifZ.pair (hasDifZ_pi_iff.mpr fun i => hf.apply i.castSucc) (hf.apply 3)

theorem has_into {f : X → Coord K} {b} (hf : HasDifZ f x v b) (c : Setup K) :
    HasDifZ (fun y => c.into (f y)) x v (c.into b) :=
  (has_splice hf).const_smul _

theorem has_out {f : X → Space K} {b} (hf : HasDifZ f x v b) (c : Setup K) :
    HasDifZ (fun y => c.out (f y)) x v (c.out b) :=
  (has_split hf).const_smul _

end

/-! ## Input condition -/

structure ReadyPath (w : ℝ) (g : Grade) (c : Setup K) (L : V → Load K) : Prop
    extends WarmInput w g.ε c L where
  warm : Warm w g.ε c.mount (fun v => c.metric (L v))
  works : Charting.Works tool w g.ε c.mount (fun v => c.metric (L v))
  cut : g.ε ≤ K.real tool.cut

namespace ReadyPath
variable (h : ReadyPath w g c L)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕄" v:max => c.metric (L v)

theorem tune : Tuned w g c.mount := ⟨h.bounds.ready⟩

theorem nz : c.len ≠ 0 := h.len_pos.ne'

theorem nn : 0 ≤ w := h.tune.nonneg

theorem law : Charting.Law w g.ε c.mount (fun v => 𝕄 v) (fun v => ℱ v) :=
  h.works.law

theorem slice (v) : Charting.Slice g.ε c.mount (𝕄 v) (ℱ v) :=
  h.law.slice v

theorem ray (v) (ha : c.mount.Line a) : Ray g.ε c.mount (𝕄 v) (ℱ v).trail a :=
  (h.slice v).ray ha

theorem into_out (a) : c.into (c.out a) = a :=
  have e i := inv_mul_cancel_left₀ h.nz (a i)
  funext (four (e _) (e _) (e _) (e _))

theorem out_into (u) : c.out (c.into u) = u := by
  have e i := mul_inv_cancel_left₀ h.nz (u.1 i)
  refine Prod.ext (funext ?_) (mul_inv_cancel_left₀ h.nz u.2)
  intro i; fin_cases i
  · exact e 0
  · exact e 1
  · exact e 2

theorem hit (v μ a) : (𝕊 v).hit μ (c.out a) = c.port ((ℱ v).trail a) :=
  congrArg (c.port <| (ℱ v).trail ·) (h.into_out a)

theorem port_at (U) : HolAt c.port U := ⟨_, h.port.hol U⟩

variable [ArcTheory] [Finite ρ]

theorem trail_at (v a) : HolAt (ℱ v).trail a :=
  HolAt.comp (f := fun b => (v,b)) (g := fun z : V × Space K => (ℱ z.1).trail z.2)
    ⟨_,h.law.trail.hol (v,a)⟩ (.pair (.const v) .id)

theorem metric_at (v) (hu : mer U ≤ 3.5) : HolAt (𝕄 v) U :=
  HolAt.comp (f := fun x => (v,x)) (g := uncurry (fun v => 𝕄 v))
    ⟨_, h.warm.hol hu v⟩ (.pair (.const v) .id)

/-! ## Exact formulas -/

variable {X : Type} [Add X] [SMul K X] {x d : X} {u : X → Coord K} {b : Coord K}

theorem has_pos (v) (hu : HasDifZ u x d b) (hx : c.into (u x) = a) :
    HasDifZ (fun y => (𝕊 v).chart.pos (u y)) x d
      ((c.J ((ℱ v).trail a) * jac (ℱ v).trail a) *ᵥ splice b) := by
  have t := ((has_into hu c).comp (h.trail_at v _)).comp (h.port_at _)
  rw [hx, ← jac_vec (h.trail_at v a), ← jac_vec (h.port_at _)] at t
  rw [← Matrix.mulVec_mulVec, Setup.J, Matrix.smul_mulVec, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_smul]
  exact t

theorem core_eq (v a) :
    (𝕊 v).core (c.out a) = c.J ((ℱ v).trail a) * jac (ℱ v).trail a := by
  ext i j
  have t := h.has_pos v (.id (v := unit j)) (h.into_out a)
  rw [splice_unit,Matrix.mulVec_single_one] at t
  exact congrFun t.difZ i

theorem jac_eq (v μ a) :
    (𝕊 v).jac μ (c.out a) = c.J ((ℱ v).trail a) * jac (ℱ v).trail a := by
  ext i j
  have t := h.has_pos v (b := unit j) (HasDifZ.id (x := (μ,c.out a))
    (v := (𝕊 v).leaf (c.out a) j)).snd (h.into_out a)
  rw [splice_unit,Matrix.mulVec_single_one] at t
  exact congrFun t.difZ i

variable [ElemTheory]

omit [Finite ρ] [ArcTheory] in
theorem has_phase (hu : HasDifZ u x d b) (hx : (u x).1 2 / c.len = a 2) :
    HasDifZ (fun y => c.phase ops (u y).1) x d (c.mount.opt a ⬝ᵥ splice b) := by
  have t := has_mul_left
    (has_mul_left (has_radius (has_div_const (hu.fst.apply 2) c.len)) c.mount.speed) c.len
  rw [hx] at t
  have e : c.mount.opt a ⬝ᵥ splice b = b.1 0 - c.mount.b * b.1 1 -
      c.len * (c.mount.speed * (a 2 * (b.1 2 / c.len) / radius (a 2))) := by
    rw [dot_four]
    change 1 * b.1 0 + -c.mount.b * b.1 1 +
        -(c.mount.speed * a 2 / radius (a 2)) * b.1 2 + 0 * b.2 = _
    kring [h.nz]
  rw [e]
  exact ((hu.fst.apply 0).sub (has_mul_left (hu.fst.apply 1) _)).sub t

omit [Finite ρ] [ArcTheory] in
theorem opt (v μ a) : (𝕊 v).opt μ (c.out a) = c.mount.opt a := by
  funext i
  have t := h.has_phase (a := a) (b := unit i) (HasDifZ.id (x := (μ,c.out a))
    (v := (𝕊 v).leaf (c.out a) i)).snd (by rw [← into_y,h.into_out])
  rw [splice_unit,dotProduct_single,mul_one] at t
  exact t.difZ

end ReadyPath

theorem pull_entry (P J G : Square K) (i j) :
    ((P*J)ᵀ * G * (P*J)) i j =
      J.col i ⬝ᵥ ((Pᵀ*G*P) *ᵥ J.col j) := by
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc Jᵀ, Matrix.mul_assoc Jᵀ, Matrix.mul_assoc Jᵀ]
  rfl

theorem adapt_column (s : Shot K) (μ u) (h : s.opt μ u 0 = 1) (i) :
    (s.adapt μ u)⁻¹.col (ys i) =
      Pi.single (ys i) 1 - s.opt μ u (ys i) • (Pi.single 0 1 : Space K) := by
  let c (j : Fin 4) := if j = 0 then 0 else s.opt μ u j
  let v (j : Fin 4) := Pi.single j 1 - c j • (Pi.single 0 1 : Space K)
  have e : (s.adapt μ u)⁻¹ = Matrix.of (fun r j => v j r) := by
    apply Matrix.inv_eq_right_inv
    ext r j
    rw [Matrix.one_apply]
    change (s.adapt μ u *ᵥ (Pi.single j 1 - c j • Pi.single 0 1)) r = _
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,
        Matrix.mulVec_single_one,Matrix.mulVec_single_one]
    by_cases hr : r = 0
    · by_cases hj : j = 0 <;> simp [Shot.adapt, hr, c, hj, h]
      exact Ne.symm hj
    · simp [Shot.adapt, hr]
  rw [e]
  have hi : ys i ≠ 0 := by fin_cases i <;> decide
  change Pi.single (ys i) 1 - c (ys i) • (Pi.single 0 1 : Space K) = _
  rw [show c (ys i) = _ from ite_eq_right hi]

namespace ReadyPath
variable (h : ReadyPath w g c L)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕄" v:max => c.metric (L v)

variable [ArcTheory] [ElemTheory] [Finite ρ]

theorem dual (v μ) (ha : c.mount.Line a) : (𝕊 v).Dual μ (c.out a) := by
  intro i
  rw [h.jac_eq,h.opt,h.hit,pull_entry]
  exact (h.ray v ha).dual i

theorem screen_eq (v μ a) :
    (𝕊 v).screen μ (c.out a) = screen c.mount (𝕄 v) (ℱ v).trail a := by
  have eo : (𝕊 v).opt μ (c.out a) 0 = 1 := by rw [h.opt]; rfl
  have col i : ((jac (ℱ v).trail a) * ((𝕊 v).adapt μ (c.out a))⁻¹).col (ys i) =
      tangent c.mount (ℱ v).trail a i := by
    change (jac (ℱ v).trail a) *ᵥ ((𝕊 v).adapt μ (c.out a))⁻¹.col (ys i) = _
    rw [adapt_column _ _ _ eo, h.opt, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_single_one,Matrix.mulVec_single_one]
    rfl
  ext i j
  rw [Shot.screen,Shot.frame,h.jac_eq,h.hit,Matrix.mul_assoc (c.J _),
    Matrix.submatrix_apply,pull_entry,col,col]
  rfl

theorem formulas (v μ a) : Formulas c (L v) μ a where
  optic := h.opt ..
  position_jac := h.jac_eq ..
  core := by rw [h.core_eq,h.jac_eq]
  screen_eq := h.screen_eq ..

end ReadyPath

/-! ## Differentiating the screen -/

/-- Ruling derivative of the Gram, from metric and frame columns. -/
def drum (G D : Square K) (T E : Fin 2 → Space K) : M2 :=
  Matrix.of fun i j =>
    E i ⬝ᵥ (G *ᵥ T j) + T i ⬝ᵥ (D *ᵥ T j + G *ᵥ E j)

def turn (m : Mount K) (γ : Metric K) (x : Space K → Space K) (a : Space K) : M2 :=
  drum (γ (x a)) (difZ γ (x a) (pd 3 x a))
    (tangent m x a) (tangent m (pd 3 x) a)

omit [Zoom] in
theorem two {P : Fin 2 → Prop} (h₀ : P 0) (h₁ : P 1) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

section
variable [ElemTheory]

theorem has_opt (m : Mount K) (a) : HasDifZ m.opt a (Pi.single 3 1) 0 := by
  have v := m.has_vel a (Pi.single 3 1)
  rw [Pi.single_eq_of_ne (by decide),zero_smul] at v
  refine hasDifZ_pi_iff.mpr (four (.const _) (.const _) ?_ (.const _))
  have p := (v.apply 3).neg
  rw [Pi.zero_apply,neg_zero] at p
  exact p

variable [ArcTheory] {x : Space K → Space K} {γ : Metric K}

theorem has_tangent (m) (hx : HolAt x a) (i) :
    HasDifZ (fun b => tangent m x b i) a (Pi.single 3 1)
      (tangent m (pd 3 x) a i) := by
  have t := (has_pd (holAt_pd hx (ys i)) 3).sub
    (((has_opt m a).apply (ys i)).smul (has_pd (holAt_pd hx 0) 3))
  rw [pd_comm hx 3 (ys i), pd_comm hx 3 0, Pi.zero_apply,zero_smul,zero_add] at t
  exact t

theorem has_screen (m) (hx : HolAt x a) (hg : HolAt γ (x a)) :
    HasDifZ (screen m γ x) a (Pi.single 3 1) (turn m γ x a) := by
  apply hasDifZ_pi_iff.mpr
  intro i
  apply hasDifZ_pi_iff.mpr
  intro j
  exact (has_tangent m hx i).dotZ (((has_pd hx 3).comp hg).mulVecZ (has_tangent m hx j))

end

/-! ## Flat Gram calculation -/

namespace Mount
variable (m) [ElemTheory]

theorem pd_vel (a i) :
    pd i m.vel a = (if 2 = i then 1 else 0 : K) • m.spread (a 2) := by
  rw [pd, (m.has_vel _ _).difZ,Pi.single_apply]

theorem pd_flat (a i) :
    pd i m.flat a = launch (Pi.single i 1) +
      ((if 3 = i then 1 else 0 : K) • m.vel a + a 3 • pd i m.vel a) := by
  rw [pd_vel,pd,(m.has_flat _ _).difZ,Pi.single_apply,Pi.single_apply]

theorem dot_z (a) : tangent m m.vel a 0 = 0 := by
  rw [tangent,pd_vel,pd_vel,ite_eq_right (by decide),ite_eq_right (by decide),
    zero_smul,smul_zero,sub_self]

theorem dot_y (a) : tangent m m.vel a 1 = m.spread (a 2) := by
  rw [tangent,pd_vel,pd_vel,ite_eq_left (show 2 = ys 1 from rfl),ite_eq_right (by decide),
    one_smul,zero_smul,smul_zero,sub_zero]

theorem flat_z (a) : tangent m m.flat a 0 = ![m.b,1,0,0] := by
  rw [tangent,pd_flat,pd_flat,pd_vel,pd_vel]
  simp only [show ys 0 = 1 from rfl, ite_false, zero_smul, smul_zero, add_zero,
    show (3:Fin 4) ≠ 1 by decide, show (2:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 0 by decide]
  refine funext (four ?_ ?_ ?_ ?_)
  · show 0 - -m.b*1 = m.b; karith
  · show 1 - -m.b*0 = 1; karith
  · show 0 - -m.b*0 = 0; karith
  · show 0 - -m.b*0 = 0; karith

theorem flat_y (a) :
    tangent m m.flat a 1 = ![m.vel a 3, 0,
      a 3 * (-(a 2 / radius (a 2)) * m.dotScale a),
      1 + a 3 * (1000 / radius (a 2) * m.dotScale a)] := by
  rw [tangent,pd_flat,pd_flat,pd_vel,pd_vel,ite_eq_right (by decide),ite_eq_left (show 2 = ys 1 from rfl),
    ite_eq_right (by decide),ite_eq_right (by decide),zero_smul,one_smul,zero_smul,
    smul_zero, zero_add, add_zero, add_zero]
  refine funext (four ?_ ?_ ?_ ?_)
  · change 0 + a 3 * 0 - -(m.vel a 3) * 1 = m.vel a 3
    karith
  · change 0 + a 3 * 0 - -(m.vel a 3) * 0 = 0
    karith
  · change 0 + _ - -(m.vel a 3) * 0 = _
    rw [zero_add,mul_zero,sub_zero]
    rfl
  · change 1 + _ - -(m.vel a 3) * 0 = _
    rw [mul_zero,sub_zero]
    rfl

end Mount

theorem Tuned.flat_screen [ElemTheory] (h : Tuned w g m) (a) :
    screen m (fun _ => keta 4) m.flat a = m.gram a := by
  refine Matrix.ext (two (two ?_ ?_) (two ?_ ?_))
  · rw [screen, Matrix.of_apply,m.flat_z,eta_sq]
    change -(m.b^2) + 1^2 + 0^2 + 0^2 = m.speed^2
    karith [h.speed_sq]
  · rw [screen, Matrix.of_apply,m.flat_z,m.flat_y,eta_dot]
    change m.b * -(m.speed * a 2 / radius (a 2)) + 1 * 0 + 0 * _ + 0 * _ =
      m.speed * (-m.b * a 2 / radius (a 2))
    kring
  · rw [screen, Matrix.of_apply,m.flat_y,m.flat_z,eta_dot]
    change (m.speed * a 2 / radius (a 2)) * -m.b + 0 * 1 + _ * 0 + _ * 0 =
      m.speed * (-m.b * a 2 / radius (a 2))
    kring
  · rw [screen, Matrix.of_apply,m.flat_y,eta_sq]
    change -((m.speed * a 2 / radius (a 2))^2) + 0^2 +
      (a 3 * (-(a 2 / radius (a 2)) * m.dotScale a))^2 +
      (1 + a 3 * (1000 / radius (a 2) * m.dotScale a))^2 =
      m.proj a ^ 2 + m.scale a ^ 2
    unfold Mount.dotScale Mount.proj Mount.scale
    dsimp only
    kring +merge [h.speed_sq,radius_sq (a 2),(radius_pos (a 2)).ne']

theorem Mount.dot_screen [ElemTheory] (m : Mount K) (a) :
    drum (keta 4) 0 (tangent m m.flat a) (tangent m m.vel a) = m.dotGram a := by
  have yz := m.dot_y a
  have term :
      tangent m m.flat a 1 ⬝ᵥ (keta 4 *ᵥ tangent m m.vel a 1) = m.scale a * m.dotScale a := by
    rw [m.flat_y,yz,eta_dot]
    let y := a 2
    let r := radius y
    change _ * -(0:K) + 0 * 0 +
        (a 3 * (-(y/r) * m.dotScale a)) * (-(y/r) * m.dotScale a) +
        (1 + a 3 * (1000/r * m.dotScale a)) * (1000/r * m.dotScale a) = _
    unfold Mount.scale Mount.dotScale
    dsimp only
    kring +merge [radius_sq y,(radius_pos y).ne']
  have sym (x y : Space K) : x ⬝ᵥ (keta 4 *ᵥ y) = y ⬝ᵥ (keta 4 *ᵥ x) := by
    rw [eta_dot,eta_dot]; karith
  have off : tangent m m.flat a 0 ⬝ᵥ (keta 4 *ᵥ tangent m m.vel a 1) = 0 := by
    rw [m.flat_z,yz,eta_dot]
    change m.b * -0 + 1 * 0 + 0 * _ + 0 * _ = _
    karith
  refine Matrix.ext (two (two ?_ ?_) (two ?_ ?_))
  all_goals rw [drum, Matrix.of_apply, Matrix.zero_mulVec,zero_add]
  · rw [m.dot_z,Matrix.mulVec_zero,dotProduct_zero,zero_dotProduct,zero_add]
    rfl
  · rw [m.dot_z,zero_dotProduct,zero_add,off]
    rfl
  · rw [m.dot_z,Matrix.mulVec_zero,dotProduct_zero,add_zero,sym,off]
    rfl
  · rw [sym,term]
    change _ = 2 * m.scale a * m.dotScale a
    karith

/-! ## Error budget for the Gram -/

section
variable [GenericTheory]
open ZoomCalc.Cart (size_zero size_add_le size_smul)

theorem size_launch (x : Space K) : size (launch x) ≤ size x :=
  size_vec (abs_apply_le_size x 0) (abs_apply_le_size x 1)
    (by rw [abs_zero]; exact Cart.size_nonneg _) (abs_apply_le_size x 2)

theorem pair_close {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {x y : A} (hd : size (x-y) ≤ g.pow 100) (hy : size y ≤ 10) :
    Pair g (g.pow 100) (-1) x y := by
  have e := size_add_le (x-y) y
  rw [sub_add_cancel] at e
  refine ⟨.basic_of_size g (by karith [hd,hy,e,g.unit (by decide : 0 ≤ (100:ℤ))]),
    .basic_of_size g (by karith [hy]), ?_⟩
  rw [g.mul]
  exact hd.trans (g.mono (by decide))

namespace Tuned
variable (h : Tuned w g m)
include h

omit [GenericTheory] in
theorem opt (a i) : |m.opt a i| ≤ 1 :=
  four (P := fun j => |m.opt a j| ≤ 1) abs_one.le
    (show |-m.b| ≤ 1 by ksolve [h.pitch])
    ((abs_neg _).trans_le (h.vel_box a).2)
    (show |(0:K)| ≤ 1 by ksolve []) i

theorem pair_tangent {x y} (hp : ∀ i, Pair g (g.pow 100) (-1) (pd i x a) (pd i y a)) (i) :
    Pair g (g.pow 100) (-3) (tangent m x a i) (tangent m y a i) :=
  (hp _).minus (((Bound.unit g (h.opt _ _)).self (g.nn _)).smul (hp 0))

variable [ElemTheory]

theorem pd_vel (ha : m.Line a) (i) : size (pd i m.vel a) ≤ 1 := by
  rw [m.pd_vel]
  split
  · rw [one_smul]
    exact (h.spread (h.line_abs ha)).trans (by karith)
  · rw [zero_smul,size_zero]
    exact zero_le_one

theorem pd_flat (ha : m.Line a) (i) : size (pd i m.flat a) ≤ 10 := by
  rw [m.pd_flat]
  apply (size_add_le ..).trans
  apply (add_le_add ((size_launch _).trans_eq (size_axis _)) (size_add_le ..)).trans
  rw [size_smul,size_smul]
  have hz : |(if 3 = i then 1 else 0 : K)| ≤ 1 := by split <;> ksolve []
  ksolve [hz,h.vel_size a,ha.2,h.pd_vel ha i]

end Tuned
end

namespace ReadyPath
variable (h : ReadyPath w g c L)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕄" v:max => c.metric (L v)

theorem diam (v) (ha : c.mount.Line a) : Bow.mer ((ℱ v).trail a) ≤ 3 :=
  (h.ray v ha).bound.trans (by karith)

variable [GenericTheory]

theorem pair_metric (v) (ha : c.mount.Line a) :
    Pair g (g.pow 100) (-1) ((𝕄 v) ((ℱ v).trail a)) (keta 4) := by
  apply pair_close _ (eta_size.trans (by karith))
  apply ((h.bounds.slice v).metric ((h.diam v ha).trans (by karith))).trans
  exact (g.nat _).symm.trans_le (g.mono (by decide))

theorem vel_size (v) (ha : c.mount.Line a) : size (pd 3 (ℱ v).trail a) ≤ 2 := by
  have d := (h.ray v ha).near_vel.trans
    ((g.nat _).symm.trans_le (g.unit (by decide)))
  have e := Cart.size_add_le (pd 3 (ℱ v).trail a - c.mount.vel a) (c.mount.vel a)
  rw [sub_add_cancel] at e
  karith [d,e,h.tune.vel_size a]

theorem pair_deriv [ArcTheory] [Finite ρ] (v) (ha : c.mount.Line a) :
    Pair g (g.pow 100) (-1)
      (difZ (𝕄 v) ((ℱ v).trail a) (pd 3 (ℱ v).trail a)) 0 := by
  apply pair_close _ (Cart.size_zero.trans_le (by karith))
  rw [sub_zero]
  have hu := (h.diam v ha).trans (show (3:K) ≤ 3.5 by karith)
  apply (dif_size (h.metric_at v hu) _ ((h.bounds.slice v).deriv hu)).trans
  rw [← g.nat]
  ksolve [h.vel_size v ha,g.drop (by decide : (100:ℤ)<(5500:ℕ)),g.nn (5500:ℕ)]

variable [ElemTheory]

theorem pair_pd (v) (ha : c.mount.Line a) (i) :
    Pair g (g.pow 100) (-1) (pd i (ℱ v).trail a) (pd i c.mount.flat a) :=
  pair_close ((h.ray v ha).near_pd i |>.trans_eq (g.nat _).symm) (h.tune.pd_flat ha i)

theorem pair_pd_vel (v) (ha : c.mount.Line a) (i) :
    Pair g (g.pow 100) (-1) (pd i (pd 3 (ℱ v).trail) a) (pd i c.mount.vel a) :=
  pair_close ((h.ray v ha).near_pd_vel i |>.trans_eq (g.nat _).symm)
    ((h.tune.pd_vel ha i).trans (by karith))

variable [ArcTheory] [Finite ρ]

theorem pair_screen (v) (ha : c.mount.Line a) :
    Pair g (g.pow 100) (-11) ((𝕊 v).screen 0 (c.out a)) (c.mount.gram a) := by
  rw [h.screen_eq, ← h.tune.flat_screen]
  have t := h.tune.pair_tangent (h.pair_pd v ha)
  exact .matrix fun i j => (t i).dot ((h.pair_metric v ha).mulVec (t j))

theorem pair_turn (v) (ha : c.mount.Line a) :
    Pair g (g.pow 100) (-13)
      (turn c.mount (𝕄 v) (ℱ v).trail a) (c.mount.dotGram a) := by
  rw [← Mount.dot_screen]
  have t := h.tune.pair_tangent (h.pair_pd v ha)
  have e := h.tune.pair_tangent (h.pair_pd_vel v ha)
  have b := h.pair_metric v ha
  have d := h.pair_deriv v ha
  exact .matrix fun i j => ((e i).dot (b.mulVec (t j))).plus
    ((t i).dot ((d.mulVec (t j)).add (b.mulVec (e j))))

omit [GenericTheory] in
theorem has_turn (v) (ha : c.mount.Line a) :
    HasDifZ (fun b => (𝕊 v).screen 0 (c.out b)) a (Pi.single 3 1)
      (turn c.mount (𝕄 v) (ℱ v).trail a) := by
  simp only [h.screen_eq]
  exact has_screen _ (h.trail_at v _) (h.metric_at v ((h.diam v ha).trans (by karith)))

end ReadyPath

/-! ## Torque expressions -/

/-- Belt charge, unscaled tilt and rate from screen matrix. -/
def density (M : M2) := M 1 1 / M.det / 2

def tangentTilt (M : M2) := -(M 0 0 / M 1 1) * (M.det / M.det)

def spin (M D : M2) := (M 0 0 * D 1 1 - D 0 0 * M 1 1) / M 1 1 ^ 2

private theorem pair_single (M : M2) (i j) (k : K) :
    Wing.pair M (Matrix.single i j k) = M i j * k := by
  rw [Wing.pair,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro _ _ h; simp [h.symm]
  · intro _ _ h
    exact Finset.sum_eq_zero fun _ _ => by simp [h.symm]

theorem shot_charge (c : Setup K) (l) (u) :
    (c.shot l).charge u = density ((c.shot l).screen 0 u) := by
  rw [Shot.charge, show (c.shot l).q u.1 = Matrix.single 0 0 1 from rfl]
  generalize (c.shot l).screen 0 u = M
  rw [pair_single,mul_one,Matrix.inv_def,Matrix.adjugate_fin_two,Ring.inverse_eq_inv]
  change M.det⁻¹ * M 1 1 / 2 = M 1 1 / M.det / 2
  karith

theorem shot_tilt (c : Setup K) (l) (u) :
    (c.shot l).tilt u = c.len * tangentTilt ((c.shot l).screen 0 u) := by
  rw [Shot.tilt, show (c.shot l).q u.1 = Matrix.single 0 0 1 from rfl,
    show (c.shot l).p u.1 = Matrix.single 1 1 (-c.len) from rfl]
  generalize (c.shot l).screen 0 u = M
  rw [pair_single,pair_single,mul_one,Matrix.inv_def,Matrix.adjugate_fin_two,
    Ring.inverse_eq_inv,tangentTilt]
  change M.det⁻¹ * M 0 0 * (-c.len) / (M.det⁻¹ * M 1 1) = _
  rw [div_eq_mul_inv, mul_inv, inv_inv]
  karith

theorem has_spin {F : Space K → M2} {b : Space K} {D}
    (hF : HasDifZ F a b D) (hd : (F a).det ≠ 0) (hy : F a 1 1 ≠ 0) :
    HasDifZ (fun y => tangentTilt (F y)) a b (spin (F a) D) := by
  have e := hF.detZ
  have z := e.div e hd
  rw [mul_comm,sub_self,zero_div] at z
  have t := (((hF.apply 0).apply 0).div ((hF.apply 1).apply 1) hy).neg.mul z
  rw [mul_zero,add_zero,div_self hd,mul_one, ← neg_div, neg_sub] at t
  exact t

theorem shot_rate {l D} (hne : c.len ≠ 0)
    (h : HasDifZ (fun y => (c.shot l).screen 0 (c.out y)) a (Pi.single 3 1) D)
    (hd : ((c.shot l).screen 0 (c.out a)).det ≠ 0)
    (hy : (c.shot l).screen 0 (c.out a) 1 1 ≠ 0) :
    (c.shot l).rate (c.out a) = spin ((c.shot l).screen 0 (c.out a)) D := by
  have hz := has_mul_left (has_spin h hd hy) c.len
  have hu : HasDifZ (c.shot l).tilt (c.out a) (c.len • ((0,1) : Coord K))
      (c.len * spin ((c.shot l).screen 0 (c.out a)) D) := by
    apply hz.congr_line
    apply Filter.Eventually.of_forall
    intro t
    have e : c.out (t • (Pi.single 3 1 : Space K)) = t • c.len • ((0,1) : Coord K) := by
      rw [smul_comm]
      change c.len • splitLabel _ = _
      congr 1
      refine Prod.ext (funext ?_) rfl
      intro i; fin_cases i <;> rfl
    rw [shot_tilt, out_add, e]
  have hv := hu.dir_smul c.len⁻¹
  rw [inv_smul_smul₀ hne, smul_eq_mul, inv_mul_cancel_left₀ hne] at hv
  exact hv.difZ

theorem Mount.det_gram (m : Mount K) (a) :
    (m.gram a).det = m.speed^2 * m.scale a ^ 2 := by
  rw [Matrix.det_fin_two]
  change m.speed^2 * (m.proj a ^ 2 + m.scale a ^ 2) -
    (m.speed * m.proj a) * (m.speed * m.proj a) = _
  karith

theorem Mount.charge_gram (m : Mount K) (a) :
    density (m.gram a) = m.charge a := by
  rw [density,m.det_gram]
  change (m.proj a ^ 2 + m.scale a ^ 2) / _ / 2 = _
  rw [div_div, mul_comm _ 2, ← mul_assoc]
  rfl

theorem Mount.spin_gram (m : Mount K) (a) :
    spin (m.gram a) (m.dotGram a) = m.rate a := by
  rw [spin, show m.dotGram a 0 0 = 0 from rfl,zero_mul,sub_zero]
  rfl

/-! ## Flat calibration -/

namespace Tuned
variable (h : Tuned w g m)
include h

theorem rad (ha : m.Line a) : 1000 ≤ radius (a 2) ∧ radius (a 2) ≤ 1000.1 :=
  radius_bound ((h.line_abs ha).trans (by karith))

theorem scale (ha : m.Line a) : 0.996 ≤ m.scale a ∧ m.scale a ≤ 1.004 := by
  change 0.996 ≤ (1000 / radius (a 2)) * m.ratio a ∧
    (1000 / radius (a 2)) * m.ratio a ≤ 1.004
  ksolve [h.ratio (ha.2.trans (by karith)),h.rad ha]

theorem proj (ha : m.Line a) : |m.proj a| ≤ 0.001 := by
  unfold Mount.proj; ksolve [h.pitch,h.line_abs ha,h.rad ha]

theorem dot_scale (ha : m.Line a) :
    0.00099 ≤ m.dotScale a ∧ m.dotScale a ≤ 0.001 := by
  unfold Mount.dotScale; ksolve [h.rad ha,h.speed]

theorem det (ha : m.Line a) :
    0.98 ≤ (m.gram a).det ∧ (m.gram a).det ≤ 1.02 := by
  rw [m.det_gram]
  ksolve [h.scale ha,h.speed]

theorem xx (a) : 0.98 ≤ m.gram a 0 0 ∧ m.gram a 0 0 ≤ 1.02 := by
  change 0.98 ≤ m.speed^2 ∧ m.speed^2 ≤ 1.02
  ksolve [h.speed]

theorem yy (ha : m.Line a) : 0.98 ≤ m.gram a 1 1 ∧ m.gram a 1 1 ≤ 1.02 := by
  rw [show m.gram a 1 1 = m.proj a ^ 2 + m.scale a ^ 2 from rfl]
  ksolve [h.scale ha,h.proj ha]

theorem gram_abs (ha : m.Line a) : ∀ i j, |m.gram a i j| ≤ 2 := by
  have off : |m.speed * m.proj a| ≤ 2 := by ksolve [h.speed,h.proj ha]
  exact two (two (by ksolve [h.xx a]) off) (two off (by ksolve [h.yy ha]))

theorem rate (ha : m.Line a) : 0.0015 ≤ m.rate a ∧ m.rate a ≤ 0.0025 := by
  rw [Mount.rate, ← show m.gram a 1 1 = m.proj a ^ 2 + m.scale a ^ 2 from rfl]
  ksolve [h.yy ha,h.speed,h.scale ha,h.dot_scale ha]

end Tuned

/-! ## Actual calibration -/

section
variable [GenericTheory]

theorem Pair.close_bound {x y : K} {i}
    (h : Pair g (g.pow 100) i x y) (hi : 1 ≤ 100+i) :
    |x-y| ≤ 0.00001 :=
  h.gap.abs.trans ((g.thin hi).trans (by karith))

namespace ReadyPath
variable (h : ReadyPath w g c L)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕄" v:max => c.metric (L v)

variable [Finite ρ] [ArcTheory] [ElemTheory]

theorem screen_entry (v) (ha : c.mount.Line a) (i j) :
    |(𝕊 v).screen 0 (c.out a) i j - c.mount.gram a i j| ≤ 0.00001 :=
  ((h.pair_screen v ha).entry i j).close_bound (by decide)

theorem screen_abs (v) (ha : c.mount.Line a) (i j) : |(𝕊 v).screen 0 (c.out a) i j| ≤ 3 := by
  ksolve [h.screen_entry v ha i j,h.tune.gram_abs ha i j]

theorem screen_x (v) (ha : c.mount.Line a) :
    0.97 ≤ (𝕊 v).screen 0 (c.out a) 0 0 ∧ (𝕊 v).screen 0 (c.out a) 0 0 ≤ 1.03 := by
  ksolve [h.screen_entry v ha 0 0,h.tune.xx a]

theorem screen_y (v) (ha : c.mount.Line a) :
    0.97 ≤ (𝕊 v).screen 0 (c.out a) 1 1 ∧ (𝕊 v).screen 0 (c.out a) 1 1 ≤ 1.03 := by
  ksolve [h.screen_entry v ha 1 1,h.tune.yy ha]

theorem pair_det (v) (ha : c.mount.Line a) :
    Pair g (g.pow 100) (-24) ((𝕊 v).screen 0 (c.out a)).det (c.mount.gram a).det := by
  have p := (h.pair_screen v ha).entry
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  exact ((p ..).mul (p ..)).sub ((p ..).mul (p ..))

theorem det_screen (v) (ha : c.mount.Line a) :
    0.97 ≤ ((𝕊 v).screen 0 (c.out a)).det ∧ ((𝕊 v).screen 0 (c.out a)).det ≤ 1.03 := by
  ksolve [(h.pair_det v ha).close_bound (by decide), h.tune.det ha]

theorem charge (v) (ha : c.mount.Line a) :
    0.4 ≤ (𝕊 v).charge (c.out a) ∧ (𝕊 v).charge (c.out a) ≤ 0.6 := by
  rw [shot_charge,density]
  ksolve [h.screen_y v ha,h.det_screen v ha]

theorem tilt (v) (ha : c.mount.Line a) :
    -1 ≤ (𝕊 v).tilt (c.out a) ∧ (𝕊 v).tilt (c.out a) ≤ 1 := by
  have dn : ((𝕊 v).screen 0 (c.out a)).det ≠ 0 := by ksolve [h.det_screen v ha]
  rw [shot_tilt,tangentTilt, div_self dn,mul_one]
  ksolve [h.screen_y v ha,h.screen_x v ha,h.len_pos,h.len]

theorem pair_charge (v) (ha : c.mount.Line a) :
    Pair g (g.pow 100) (-40) ((𝕊 v).charge (c.out a)) (c.mount.charge a) := by
  rw [shot_charge, ← Mount.charge_gram]
  have q : Pair g (g.pow 100) (-1) (2:K) 2 := .basic g (g.nn _) (by ksolve [])
  exact (((h.pair_screen v ha).entry 1 1).div (h.pair_det v ha)
    (by ksolve [h.det_screen v ha]) (by ksolve [h.tune.det ha])).div q
      (by karith) (by karith)

theorem pair_rate (v) (ha : c.mount.Line a) :
    Pair g (g.pow 100) (-51) ((𝕊 v).rate (c.out a)) (c.mount.rate a) := by
  rw [shot_rate h.nz (h.has_turn v ha)
    (by ksolve [h.det_screen v ha]) (by ksolve [h.screen_y v ha]),
    ← Mount.spin_gram]
  have p := (h.pair_screen v ha).entry
  have d := (h.pair_turn v ha).entry
  exact (((p 0 0).mul (d 1 1)).sub ((d 0 0).mul (p 1 1))).div
    (p 1 1).sq (by ksolve [h.screen_y v ha]) (by ksolve [h.tune.yy ha])

theorem estimates (v) (ha : c.mount.Line a) : Estimates g.ε c (L v) a where
  dual μ := h.dual v μ ha
  det := ⟨by ksolve [h.det_screen v ha], by ksolve [h.det_screen v ha]⟩
  diagonal := ⟨by ksolve [h.screen_x v ha], by ksolve [h.screen_x v ha]⟩
  charge := h.charge v ha
  tilt := h.tilt v ha
  rate := by
    constructor <;> ksolve [(h.pair_rate v ha).close_bound (by decide),h.tune.rate ha]
  near := by rw [← g.nat]; exact ((h.pair_screen v ha).gap.weaken (by decide)).val
  near_deriv := by
    rw [pd,(h.has_turn v ha).difZ, ← g.nat]
    exact ((h.pair_turn v ha).gap.weaken (by decide)).val
  near_charge := by rw [← g.nat]; exact ((h.pair_charge v ha).gap.weaken (by decide)).abs
  near_rate := by rw [← g.nat]; exact ((h.pair_rate v ha).gap.weaken (by decide)).abs

end ReadyPath

end

/-! ## The Lens geometry tests -/

theorem inv_price_zero {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n K}
    (h : Price 0 M) (hd : Low 0 M.det) : Price 0 M⁻¹ := by
  simpa only [neg_zero,mul_zero,zero_add] using h.matrix_invZ hd

theorem price_cell {p : ℝ} {k : K} (hk : Price p k) (i j : Fin 2) :
    Price p (Matrix.single i j k) := by
  intro a b
  rw [Matrix.single_apply]
  split
  · exact hk
  · exact .zero

theorem cell_symm (k : K) (i : Fin 2) : (Matrix.single i i k).IsSymm :=
  Matrix.transpose_single ..

namespace ReadyPath
variable (h : ReadyPath w g c L)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕄" v:max => c.metric (L v)

theorem len_price : Price 0 c.len :=
  price_of_abs (by ksolve [h.len_pos,h.len])

theorem le_fee : w ≤ fee w := by unfold fee; karith [h.nn]

theorem fee_nn : 0 ≤ fee w := h.nn.trans h.le_fee

variable [Finite ρ] [ArcTheory]

theorem low_core (v) (ha : c.mount.Line a) : Low 0 ((𝕊 v).core (c.out a)).det := by
  rw [h.core_eq, Matrix.det_mul]
  simpa only [add_zero] using
    (h.det ((h.diam v ha).trans (by karith))).mul ((h.slice v).trail_low a)

theorem ratio (v) (ha : c.mount.Line a) : (𝕊 v).ratio (c.out a) = 1 := by
  rw [Shot.ratio,h.jac_eq,← h.core_eq,div_self (h.low_core v ha).ne_zero]

variable [ElemTheory]

theorem patch (v) (ha : c.mount.Line a) : (𝕊 v).Patch (fee w) (c.out a) where
  dual := Filter.Eventually.of_forall (fun μ => h.dual v μ ha)
  g _ := (h.price v _).mono (neg_nonpos.mpr h.fee_nn)
  symm _ := h.symm v _

variable [GenericTheory]

theorem center {r : Gear} (hr : r.Valid) (v) (ha : c.mount.Line a) :
    (𝕊 v).Center (fee w) r (c.out a) := by
  have e := h.estimates v ha
  have ps : Price 0 ((𝕊 v).screen 0 (c.out a)) :=
    fun i j => price_of_abs ((h.screen_abs v ha i j).trans (by karith))
  have dl := low_of_pos ((show (1:K) / 10^20 ≤ 0.9 by karith).trans e.det.1)
  have cap : -min r.η (fee w) ≤ 0 :=
    neg_nonpos.mpr (le_min hr.η_nonneg h.fee_nn)
  have pv : -fee w ≤ 0 := neg_nonpos.mpr h.fee_nn
  have ch := mem_Icc.mp e.charge
  have rt := mem_Icc.mp e.rate
  exact
    { zero := rfl
      core_low := (h.low_core v ha).mono h.fee_nn
      opt_low := by
        rw [h.opt]
        show Low (fee w) (1:K)
        exact (low_of_pos (by karith)).mono h.fee_nn
      ratio_lower := by rw [h.ratio v ha]; show 10^6 * (1/(10:K)^9) ≤ 1; karith
      ratio_upper := by rw [h.ratio v ha, mul_one]; show 10^6 * (1/(10:K)^9) ≤ 1; karith
      det_pos := lt_of_lt_of_le (by karith) e.det.1
      diagonal := lt_of_lt_of_le (by karith) e.diagonal.1
      screen := ps.mono cap
      screen_inv := (inv_price_zero ps dl).mono cap
      q := price_cell (Price.one.mono pv) 0 0
      p := price_cell (h.len_price.neg.mono pv) 1 1
      q_symm := cell_symm _ _
      p_symm := cell_symm _ _
      charge_pos := by ksolve [ch]
      charge_low := (low_of_pos (by ksolve [ch])).mono h.fee_nn
      tilt := fun _ => e.tilt
      rate_pos := by ksolve [rt]
      rate_low := (low_of_pos (by ksolve [rt])).mono h.fee_nn
      gain := price_of_abs (by unfold Shot.gain; ksolve [ch,rt])
      gain_low := (low_of_pos (by unfold Shot.gain; ksolve [ch,rt])).mono hr.cost_nonneg }

end ReadyPath

/-! ## Getting warmth and readiness

So far we have been working under warmth/path assumptions.
Here we show how the geometric inputs give them. Note in particular
that no extra chamber margin is required for composing the metric
with the port.
-/

namespace WarmInput
variable {ε : K} (h : WarmInput w ε c L)
include h

theorem reg_port : Reg w univ c.port :=
  ⟨.univ,h.port.lifts, fun _ => h.port.hol _⟩

theorem J_scale (U) : c.len • c.J U = jac c.port U :=
  smul_inv_smul₀ h.len_pos.ne' _

theorem price_jac (hu : mer U ≤ 5) : Price 0 (jac c.port U) := by
  rw [← h.J_scale]
  have p : Price 0 c.len := price_of_abs (by ksolve [h.len,h.len_pos])
  simpa only [zero_add] using p.smul (h.J hu)

variable [TransferTheory] [FilterTheory]

theorem models_J {C : Hy (Setup ℝ)} (hc : c.Renders C) (ht : Fine w C.tau) :
    Models c.J C.rawJ := by
  intro U hu U' hr
  exact (hc.len.inv h.len_pos.ne').smul <|
    show Reads (jac c.port U) _ from fun i j =>
      (h.reg_port.pd_model hc.port ht j hu hr).apply i

theorem models_metric {v} {C : Hy (Setup ℝ)} {G : Hy (Load ℝ)}
    (hc : c.Renders C) (hg : (L v).Renders G) (ht : Fine w C.tau) :
    Models (c.metric (L v)) (C.rawMetric G) := by
  intro U hu U' hr
  have j := h.models_J hc ht hu hr
  have jt : Reads (c.J U)ᵀ (C.rawJ U')ᵀ := fun i k => j k i
  exact (jt.matMul (hg.metric trivial (hc.port hu hr))).matMul j

variable [ArcTheory]

theorem reg_J : Reg w univ c.J := by
  have r : Reg w univ (jac c.port) :=
    Reg.pi (f := fun U i j => pd j c.port U i) (fun i =>
      .pi fun j => (h.reg_port.partialReg j).apply i)
  exact (Reg.const Pad.univ _).smul r

theorem lifts_metric : Lifts (fun z : V × Space K => c.metric (L z.1) z.2) := by
  have j : Lifts (fun z : V × Space K => c.J z.2) :=
    h.reg_J.lifts.comp LiftsOn.id.snd (mapsTo_univ ..)
  have jt : Lifts (fun z : V × Space K => (c.J z.2)ᵀ) :=
    ⟨fun z => (j.model z)ᵀ, fun _ hz _ hr i k => j.models hz hr k i⟩
  have p := h.port.lifts.comp (f := fun z : V × Space K => z.2) LiftsOn.id.snd
    (mapsTo_univ _ univ)
  exact (jt.matMul (h.metric.lifts.comp (LiftsOn.id.fst.pair p) (mapsTo_univ ..))).matMul j

variable [GenericTheory]

omit [TransferTheory] [FilterTheory] in
theorem stable_port (hu : mer U ≤ 3.5) : Stable w U c.port := by
  apply stable_pd (h.port.hol U)
  intro x hx i k
  have hd := tiny_size (mem_disc.mp hx) h.bounds.ready.low h.bounds.ready.pos.le
  have h5 : mer x ≤ 5 := by
    karith [mer_move x U, hd, hu, h.bounds.ready.small,h.bounds.ready.radius]
  exact h.price_jac h5 k i

theorem hol_metric (hu : mer U ≤ 3.5) (v) :
    Hol (fun z : V × Space K => c.metric (L z.1) z.2) (disc w (v,U)) := by
  have s := (Stable.id (w := w) (x := (v,U))).snd
  have p := Stable.id.fst.pair ((h.stable_port hu).comp s)
  have j := (h.reg_J.hol trivial).comp s.hol s.maps
  exact (j.transposeZ.matMulZ ((h.metric.hol _).comp p.hol p.maps)).matMulZ j

theorem warmth : Warm w ε c.mount (fun v => c.metric (L v)) where
  toWarmBounds := h.bounds
  lifts := h.lifts_metric
  hol hu := h.hol_metric hu
  symm _ v := by
    rw [Setup.metric, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      (h.symm v _).eq, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem readyPath [Finite ρ] [Pilot]
    (he : ε ≤ K.real (min tool.cut (1 / 10^30))) :
    ∃ g : Grade, g.ε = ε ∧ ReadyPath w g c L := by
  have cut := he.trans (K.real_strictMono.monotone (min_le_left ..))
  have tiny := he.trans (K.real_strictMono.monotone (min_le_right ..))
  rw [map_div₀,map_pow,map_one,map_ofNat] at tiny
  exact ⟨⟨ε,h.bounds.ready.pos,tiny⟩,rfl,h,h.warmth,tool_sound.2 h.warmth cut,cut⟩

end WarmInput

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow
