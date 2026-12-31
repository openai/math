module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI

/-!
# Grazing: polar metric on the equator and solving the tangency constraint
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KSolve

/-!
# Grazing at the equator: metric access
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

open AxK
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

variable [Zoom]
theorem spin_turn (x : K) {u} (hu : ∃ i, IntK i ∧ u = 2*K.pi*i) :
    K.cos (x+u) = K.cos x ∧ K.sin (x+u) = K.sin x := by
  have h : KC.phase u = 1 := by
    obtain ⟨i,hi,rfl⟩ := hu
    exact hi.wave_eq_one
  simp only [← KC.phase_re,← KC.phase_im,KC.phase_add,h,mul_one,and_self]
private theorem narrow {A B : KMat 4 4} {a b}
    (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b) (i j) :
    |(A * B) i j| ≤ 4 * (a*b) := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  ksolve [ha i 0, ha i 1, ha i 2, ha i 3,
    hb 0 j,hb 1 j,hb 2 j,hb 3 j]
omit [Zoom] in
theorem all_four {P : Fin 4 → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3) : ∀ i, P i := by
  intro i; fin_cases i
  exact h.1
  exact h.2.1
  exact h.2.2.1
  exact h.2.2.2

private theorem mv (A : KMat 4 4) (v : X) (i : Fin 4) :
    (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3 :=
  Fin.sum_univ_four (fun j => A i j * v j)

private theorem table (r s c a b : K) (h : s^2 + c^2 = 1) :
    let J := rows4 (vec4 1 0 0 0) (vec4 0 (-r*s) c 0)
      (vec4 0 (r*c) s 0) (vec4 0 0 0 r)
    let n := vec4 0 c s 0
    Jᵀ * (keta 4 + a • KerrK.square dt + b • KerrK.square n) * J =
      Matrix.diagonal (vec4 (-1+a) (r^2) (1+b) (r^2)) := by
  intro J n
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : X) = v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    KerrK.square, KerrK.square, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
  have w : n ⬝ᵥ (J *ᵥ v) = v 2 := by
    simp only [dotProduct,Fin.sum_univ_four,n,mv,J,rows4,Matrix.of_apply,
      vec4_0,vec4_1,vec4_2,vec4_3, zero_mul,add_zero,zero_add]
    linear_combination v 2 * h
  rw [w]
  have e : dt ⬝ᵥ (J *ᵥ v) = v 0 := by
    simp [dt,dotProduct,Fin.sum_univ_four,mv,J,rows4]
  rw [e]
  funext j
  rw [Matrix.mulVec_diagonal,mv]
  simp only [Pi.add_apply, keta, Matrix.mulVec_diagonal,Pi.smul_apply]
  simp [mv,J,rows4,dt,n]
  fin_cases j <;> simp
  · ring
  · linear_combination r ^ 2 * v 1 * h
  · linear_combination (1+b)* v 2 * h
  · ring

theorem pj (q : X) (hz : q 3 = 0) :
    polarJac q =
      rows4 (vec4 1 0 0 0)
        (vec4 0 (-q 2 * K.sin (q 1)) (K.cos (q 1)) 0)
        (vec4 0 (q 2 * K.cos (q 1)) (K.sin (q 1)) 0)
        (vec4 0 0 0 (q 2)) := by
  simp [polarJac, hz, K.sin_zero, K.cos_zero]

variable [AxK.Theory]

theorem dir {q : X} (h : q ∈ polarDom) :
    sdir (polar q) = unit (q 1) (q 3) := by
  rw [sdir,srad_polar h,polar,ksp_ktx,inv_smul_smul₀ h.1.ne']

def shadeDiag (r : K) : X :=
  let a := 2*1*r⁻¹
  vec4 (-1+a) (r^2) (1+a/(1-a)) (r^2)

theorem day_eq {q : X} (h : q ∈ polarDom) (hz : q 3 = 0) :
    chart polar (Screen.schwarz 1) q = Matrix.diagonal (shadeDiag (q 2)) := by
  simp only [chart, Screen.schwarz, jac_polar, srad_polar h, dir h, Screen.schwarzFar, pj q hz,
    hz,AxK.unit,K.sin_zero,K.cos_zero,one_mul]
  have e (x y z : K) : ktx 0 (vec3 x y z) = vec4 0 x y z := ext4 rfl rfl rfl rfl
  rw [e]
  exact table _ _ _ _ _ (K.sin_sq_add_cos_sq _)

theorem dir_unit {x : X} (h : 0 < srad x) : sdir x ⬝ᵥ sdir x = 1 := by
  have e := dr_dot_self h
  change ktx 0 (sdir x) ⬝ᵥ ktx 0 (sdir x) = 1 at e
  simp only [dotProduct] at e
  rw [Fin.sum_univ_succ] at e
  simpa only [dotProduct,ktx_zero,zero_mul,zero_add,ktx_succ] using e

variable [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Shed]

/-- Eval at physical equator. -/
def noon (p : Port) (x : X) :=
  vec4 (x 0 / p.slow) (x 1) (3 + p.s * x 2) 0

def day (p : Port) (x : X) := chart polar p.shed (noon p x)

abbrev band (p : Port) := p.pow (s 270)
abbrev Mid (p : Port) (x : X) := |x 2 - 0.24| ≤ band p

variable [Legacy] {p : Port} (g : Good p) {x : X}
include g

omit [AxK.Theory] in
theorem Good.noon_dom (hx : Mid p x) : noon p x ∈ polarDom := by
  constructor <;> skies g [hx,πtiny] unfolding noon

theorem Good.bay_disc (hx : Mid p x) :
    disc p.w (polar (noon p x)) ⊆ p.bay := by
  intro y hy
  obtain ⟨q,hq,hy⟩ := hy
  have d := g.lt' width (price_srad_sub hy) hq
  rw [srad_polar (g.noon_dom hx)] at d
  have pos : 0 < srad y := by skies g [d,hx] unfolding noon
  refine ⟨pos,?_⟩
  skies g [d,hx,g.safe.height_size _ (dir_unit pos)] unfolding noon

theorem Good.bay (hx : Mid p x) : polar (noon p x) ∈ p.bay :=
  g.bay_disc hx mem_disc_self

theorem Good.sym_day (hx : Mid p x) : (day p x).IsSymm := by
  unfold day chart Matrix.IsSymm
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    (g.safe.symm _ (g.bay hx)).eq,Matrix.mul_assoc]

theorem Good.pale (hx : Mid p x) {i} (hi : i ≠ 2) :
    |day p x 2 i| ≤ p.pow (1.9 * s 800) :=
  g.safe.equator _ (g.noon_dom hx) rfl (by skies g [hx] unfolding noon) (g.bay hx) i hi

def dim : X := vec4 (-(1/3)) 9 3 9

omit [AxK.Theory] in
private theorem noon_dim (hx : Mid p x) :
    ∀ i, |shadeDiag (noon p x 2) i - dim i| ≤ 1e-12 := by
  have h : |noon p x 2 - 3| ≤ 1e-16 := by skies g [hx] unfolding noon
  apply all_four
  unfold shadeDiag
  have e : |2 * 1 * (noon p x 2)⁻¹ - 2/3| ≤ 1e-15 := by skies g [h]
  generalize 2 * 1 * (noon p x 2)⁻¹ = a at *
  skies g [h,e] unfolding dim

omit [AxK.Theory] in
private theorem jac_dim (hx : Mid p x) :
    ∀ i j, |polarJac (noon p x) i j| ≤ 4 := by
  rw [pj _ rfl]
  have rows (a b c d : X)
      (h : ∀ j, |a j| ≤ 4) (h' : ∀ j, |b j| ≤ 4)
      (h'' : ∀ j, |c j| ≤ 4) (h''' : ∀ j, |d j| ≤ 4) :
      ∀ i j, |rows4 a b c d i j| ≤ 4 := all_four ⟨h,h',h'',h'''⟩
  apply rows <;> apply all_four <;>
    skies g [hx,K.abs_sin_le_one (x 1),K.abs_cos_le_one (x 1)] unfolding noon

theorem Good.bright [GenericTheory] (hx : Mid p x) (i j) :
    |day p x i j - Matrix.diagonal dim i j| ≤ 1e-9 := by
  have h := g.safe.close _ (g.bay hx) 0 (by decide) 0 (by rw [size_zero]; exact zero_le_one)
  rw [iterZ_zero] at h
  let A := (p.shed - Screen.schwarz 1) (polar (noon p x))
  have a (i j) : |A i j| ≤ p.pow (s 280) :=
    le_trans (abs_coord_le_size A (show Index (KMat 4 4) from ⟨i,j,()⟩)) h
  let J := polarJac (noon p x)
  have jt (i j) : |Jᵀ i j| ≤ 4 := jac_dim g hx j i
  have e : Jᵀ * A * J = day p x - Matrix.diagonal (shadeDiag (noon p x 2)) := by
    rw [← day_eq (g.noon_dom hx) rfl]
    simp only [J,A,Pi.sub_apply,day,chart,jac_polar,mul_sub,sub_mul]
  have b := narrow (narrow jt a) (jac_dim g hx) i j
  rw [e,Matrix.sub_apply,Matrix.diagonal_apply] at b
  rw [Matrix.diagonal_apply]
  split_ifs at b ⊢ <;> skies g [b,noon_dim g hx i]

section
variable {R : Type} [Field R]

def pos (t r c s : R) := vec4 t (r*c) (r*s) 0

def frame (r c s : R) :=
  rows4 (vec4 1 0 0 0) (vec4 0 (-r*s) c 0) (vec4 0 (r*c) s 0) (vec4 0 0 0 r)
end

def dayR [UIdx] (x : V 4) : Mat 4 4 :=
  let t := x 0 / Bell.slow
  let r := 3 + photonWidth * x 2
  let c := Real.cos (x 1)
  let s := Real.sin (x 1)
  let J := frame r c s
  Jᵀ * Shed.g (pos t r c s) * J

abbrev rad (p : Port) (x : X) := 3 + p.s * x 2
abbrev frm (p : Port) (x : X) := frame (rad p x) (K.cos (x 1)) (K.sin (x 1))

omit g [AlmanacTables] [Morn] [Legacy] in
theorem day_expand (p : Port) (x : X) :
    day p x = (frm p x)ᵀ * p.shed (polar (noon p x)) * frm p x := by
  simp only [day,chart,jac_polar,pj (noon p x) rfl]; rfl

omit g [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem pos_expand (p : Port) (x : X) :
    polar (noon p x) = pos (x 0 / p.slow) (rad p x) (K.cos (x 1)) (K.sin (x 1)) := by
  simp only [polar_eq,noon,vec4_0,vec4_1,vec4_2,vec4_3,K.cos_zero,K.sin_zero,
    one_mul,mul_zero]
  rfl

theorem Good.day_draw (hx : Mid p x) : DrawsAt (day p) (p.atWorld dayR) x := by
  have s := g.safe.model.drawsAt g.safe.tame ⟨_,g.bay_disc hx⟩
  have e := DrawsAt.id (a := x)
  have t := (e.apply 0).div (.const g.read_slow) g.slow_pos.ne'
  have c := (e.apply 1).cos
  have b := (e.apply 1).sin
  have r := (DrawsAt.const (.ofNat 3)).add ((DrawsAt.const g.read_spin).mul (e.apply 2))
  have a : DrawsAt (fun x => polar (noon p x))
      (p.atWorld (fun x => pos (x 0 / Bell.slow) (3 + photonWidth * x 2)
        (Real.cos (x 1)) (Real.sin (x 1)))) x := by
    simp only [pos_expand]
    exact DrawsAt.pi (all_four ⟨t,r.mul c,r.mul b,.zero⟩)
  have j : DrawsAt (frm p)
      (p.atWorld (fun x => frame (3 + photonWidth * x 2)
        (Real.cos (x 1)) (Real.sin (x 1)))) x :=
    DrawsAt.matrix (all_four
      ⟨all_four ⟨.one,.zero,.zero,.zero⟩,
       all_four ⟨.zero,r.neg.mul b,c,.zero⟩,
       all_four ⟨.zero,r.mul c,b,.zero⟩,
       all_four ⟨.zero,.zero,.zero,r⟩⟩)
  rw [funext (day_expand p)]
  exact (j.transpose.matrix_mul (s.comp (f := fun x => polar (noon p x)) a)).matrix_mul j

theorem Good.day_period (hx : Mid p x) {v} (hr : Returns p v) :
    day p (x+v) = day p x := by
  have f : frm p (x+v) = frm p x := by
    simp only [frm,rad,Pi.add_apply,spin_turn (x 1) hr.2.1,hr.2.2.1,add_zero]
  have a : polar (noon p (x+v)) = shiftT (v 0 / p.slow) (polar (noon p x)) := by
    simp only [pos_expand,Pi.add_apply,spin_turn (x 1) hr.2.1,rad,hr.2.2.1,add_zero,add_div]
    exact ext4 rfl rfl rfl rfl
  rw [day_expand,f,a,g.safe.periodic _ (g.bay hx) _ hr.1,day_expand]

private def cloud (p : Port) (x y : X) :=
  pos (x 0 / p.slow) (rad p y) (K.cos (x 1)) (K.sin (x 1))

omit [AlmanacTables] [Morn] [Shed] [Legacy] g in
private theorem cloud_slide (y : X) :
    shiftT ((y 0 - x 0)/p.slow) (rot (y 1 - x 1) (cloud p x y)) = polar (noon p y) := by
  let z := vec4 (x 0) (x 1) (y 2) (x 3)
  have a : cloud p x y = polar (noon p z) := (pos_expand _ z).symm
  rw [a,← polar_shiftZ,← polar_shiftT]
  congr 1
  refine ext4 ?_ ?_ rfl rfl
  · change x 0 / p.slow + _ = y 0 / p.slow
    ksolve []
  · exact add_sub_cancel (x 1) (y 1)

private theorem cloud_mem {y : X} (h : Breeze p x y) :
    cloud p x y ∈ disc p.w (polar (noon p x)) := by
  have r : High p.w (rad p y - rad p x) := by
    simp only [rad, add_sub_add_left_eq_sub, ← mul_sub]
    exact (g.spin_cost.price.mul_high h.radius).mono (by
      unfold Port.w width deep
      price [g.dw])
  rw [pos_expand]
  apply high_pi_iff.mpr
  refine all_four ⟨high_same (x 0 / p.slow),?_,?_,high_same 0⟩
  · change High _ (rad p y * K.cos (x 1) - rad p x * _)
    rw [← sub_mul]
    simpa using r.mul_price (Price.cos (x 1))
  · change High _ (rad p y * K.sin (x 1) - rad p x * _)
    rw [← sub_mul]
    simpa using r.mul_price (Price.sin (x 1))

theorem Good.day_wage [ElemTheory] (hx : Mid p x) :
    Hol (day p) {y | Breeze p x y} := by
  intro y a h
  have r : Arc (fun t => rad p (y t)) :=
    (Arc.const _).add ((Arc.const _).mul (a.apply 2))
  have p₀ t (ht : t ∈ delta) : Price 0 (y t 1 - y 0 1) :=
    ((h zero_mem_delta).symm.trans (h ht)).angle.price.mono (by unfold light; price [g.dw])
  have c := (a.apply 1).cos p₀
  have s := (a.apply 1).sin p₀
  have j : Arc (fun t => frm p (y t)) := by
    exact all_four ⟨av4 (.const _) (.const _) (.const _) (.const _),
      av4 (.const _) (r.neg.mul s) c (.const _), av4 (.const _) (r.mul c) s (.const _),
      av4 (.const _) (.const _) (.const _) r⟩
  have jT : Arc (fun t => (frm p (y t))ᵀ) := fun i k => j k i
  simp only [day_expand]
  refine (jT.mul ?_).mul j
  have d : Arc (fun t => cloud p x (y t)) :=
    av4 (.const _) (r.mul (.const _)) (r.mul (.const _)) (.const _)
  simp only [← cloud_slide (x := x)]
  refine g.safe.hol _ (g.bay hx)
    (g := fun t => (cloud p x (y t), y t 1 - x 1, y t 0 - x 0))
    (d.pair (((a.apply 1).sub (.const _)).pair ((a.apply 0).sub (.const _)))) ?_
  intro t ht
  refine ⟨cloud_mem g (h ht),?_,?_⟩
  · change High _ (y t 1 - x 1 - 0)
    rw [sub_zero]
    exact (h ht).angle.mono (by unfold Port.azimuth light; price [g.dw])
  · change High _ (y t 0 - x 0 - 0)
    rw [sub_zero]
    exact (h ht).time.mono (by unfold Port.delay light; price [g.dw])

theorem Good.glint_day [ElemTheory] (i j) :
    Glint p (Mid p) (fun x => day p x i j) (fun x => dayR x i j) where
  wage _ h := by intro _ ha hb; exact g.day_wage h ha hb i j
  period _ _ hx hr := by rw [g.day_period hx hr]
  draw _ hx := (g.day_draw hx).entry i j

end

/-!
# The equatorial launch correction
-/

open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

section
variable [Zoom] [Request] [Design] [Block]
variable {p : Port} {D : X → Prop}

variable [Bell] [AlmanacTables]

namespace Glint

theorem const {a : K} {b : Hy ℝ} (h : Reads a (p.atWorld b)) :
    Glint p D (fun _ => a) (fun _ => b) :=
  ⟨fun _ _ => .const _,fun _ _ _ _ => rfl,fun _ _ => .const h⟩

theorem zero : Glint p D (fun _ => 0) (fun _ => 0) := const .zero
theorem one : Glint p D (fun _ => 1) (fun _ => 1) := const .one

theorem radial : Glint p D (fun x => x 2) (fun x => x 2) :=
  ⟨fun _ _ _ a _ => a.apply 2, fun _ _ _ h => by rw [Pi.add_apply,h.2.2.1,add_zero],
    fun _ _ => DrawsAt.id.apply 2⟩

variable {f k : Invoice} {a b : Raw}

theorem subdom {C} (h : Glint p C f a) (hc : ∀ x, D x → C x) :
    Glint p D f a :=
  ⟨fun x d => h.wage x (hc x d),fun x y d => h.period x y (hc x d),
    fun x d => h.draw x (hc x d)⟩

theorem neg (h : Glint p D f a) :
    Glint p D (fun x => -f x) (fun x => -a x) where
  wage x hx _ hy hb := (h.wage x hx hy hb).neg
  period x v hx hv := by rw [h.period x v hx hv]
  draw x hx := (h.draw x hx).neg

theorem add (h : Glint p D f a) (i : Glint p D k b) :
    Glint p D (fun x => f x + k x) (fun x => a x + b x) where
  wage x hx _ hy hb := (h.wage x hx hy hb).add (i.wage x hx hy hb)
  period x v hx hv := by rw [h.period x v hx hv,i.period x v hx hv]
  draw x hx := (h.draw x hx).add (i.draw x hx)

theorem sub (h : Glint p D f a) (i : Glint p D k b) :
    Glint p D (fun x => f x - k x) (fun x => a x - b x) where
  wage x hx _ hy hb := (h.wage x hx hy hb).sub (i.wage x hx hy hb)
  period x v hx hv := by rw [h.period x v hx hv,i.period x v hx hv]
  draw x hx := (h.draw x hx).sub (i.draw x hx)

theorem mul (h : Glint p D f a) (i : Glint p D k b) :
    Glint p D (fun x => f x * k x) (fun x => a x * b x) where
  wage x hx _ hy hb := (h.wage x hx hy hb).mul (i.wage x hx hy hb)
  period x v hx hv := by rw [h.period x v hx hv,i.period x v hx hv]
  draw x hx := (h.draw x hx).mul (i.draw x hx)

theorem div [ArcTheory] (h : Glint p D f a) (i : Glint p D k b)
    (ok : ∀ x, D x → ∀ y, Breeze p x y → ExactPrice 0 (k y)) :
    Glint p D (fun x => f x / k x) (fun x => a x / b x) where
  wage x hx _ hy hb := (h.wage x hx hy hb).div (i.wage x hx hy hb)
    (fun _ ht => (ok x hx _ (hb ht)).price) (ok x hx _ (hb zero_mem_delta)).low
  period x v hx hv := by rw [h.period x v hx hv,i.period x v hx hv]
  draw x hx := (h.draw x hx).div (i.draw x hx) (ok x hx x .refl).ne_zero

theorem sqrt [ElemTheory] (h : Glint p D f a)
    (ok : ∀ x, D x → ∀ y, Breeze p x y → ExactPrice 0 (f y) ∧ 0 < f y) :
    Glint p D (fun x => K.sqrt (f x)) (fun x => √(a x)) where
  wage x hx _ hy hb :=
    (h.wage x hx hy hb).sqrt (ok x hx _ (hb zero_mem_delta)).1.low
      (fun _ ht => (ok x hx _ (hb ht)).1.price.sub (ok x hx _ (hb zero_mem_delta)).1.price)
  period x v hx hv := by rw [h.period x v hx hv]
  draw x hx := (h.draw x hx).sqrt (ok x hx x .refl).2

end Glint
end

/-! ## Solving in velocities

Cast: metric matrix, tangent rule, and the longitudinal momentum.
The rule says `v₂ = t v₀ + a v₁ + b v₃`. First solve the linear
equations; then on the resulting line solve the null condition.
-/

section
variable {R : Type} [Field R]
structure Cast (R : Type) where
  h : Fin 4 → Fin 4 → R
  t : R
  a : R
  b : R
  c : R

namespace Cast
variable (m : Cast R)

def tilt (x y z : R) := m.t*x + m.a*y + m.b*z
def vt (i) := m.h i 0 + m.h i 2 * m.t
def va (i) := m.h i 1 + m.h i 2 * m.a
def vb (i) := m.h i 3 + m.h i 2 * m.b
def dis := m.vt 1*m.va 0 - m.vt 0*m.va 1

def x (d e : R) := (e * m.va 0 - d * m.va 1)/m.dis
def y (d e : R) := (d * m.vt 1 - e * m.vt 0)/m.dis
def dir (d e z : R) :=
  vec4 (m.x d e) (m.y d e) (m.tilt (m.x d e) (m.y d e) z) z

def u := m.dir (-1) m.c 0
def v := m.dir (-m.vb 0) (-m.vb 1) 1

def row (w : Fin 4 → R) (i) := m.h i 0*w 0 + m.h i 1*w 1 + m.h i 2*w 2 + m.h i 3*w 3

-- Q(u) = -u0 + u1*c + ...

def A := -m.u 0 + m.u 1 * m.c + m.u 2 * m.row m.u 2

-- u·p_v by symmetry, omits small mixed entries

def B := m.u 2 * m.row m.v 2
def C := m.v 2 * m.row m.v 2 + m.row m.v 3
def rad := m.B*m.B - m.A*m.C
def height (root : R → R) := (root m.rad - m.B) / m.C

def solution (root : R → R) := m.u + (m.height root) • m.v
def answer (root : R → R) := m.row m.u 2 + m.height root * m.row m.v 2

open scoped Matrix
def mat : Matrix (Fin 4) (Fin 4) R := .of m.h
theorem act (w i) : (m.mat *ᵥ w) i = m.row w i :=
  Fin.sum_univ_four (fun j => m.h i j * w j)

theorem pair (d e z : R) (hd : m.dis ≠ 0) :
    (m.mat *ᵥ m.dir d e z) 0 = d + m.vb 0 * z ∧
    (m.mat *ᵥ m.dir d e z) 1 = e + m.vb 1 * z := by
  have h i : (m.mat *ᵥ m.dir d e z) i =
      m.vt i * m.x d e + m.va i * m.y d e + m.vb i * z := by
    simp only [act,row,dir,vec4_0,vec4_1,vec4_2,vec4_3,tilt,vt,va,vb]; ring
  rw [h,h]
  simp only [x,y,add_left_inj]
  constructor <;> field_simp <;> unfold dis <;> ring

theorem tangent (root : R → R) :
    let w := m.solution root
    w 2 = m.tilt (w 0) (w 1) (w 3) := by
  simp only [solution,u,v,dir,tilt,Pi.add_apply,Pi.smul_apply,
    vec4_0,vec4_1,vec4_2,vec4_3,smul_eq_mul]; ring

theorem solved (root : R → R) (h : (root m.rad)^2 = m.rad)
    (nd : m.dis ≠ 0) (nc : m.C ≠ 0) (sym : m.mat.IsSymm) :
    let w := m.solution root
    let p := m.mat *ᵥ w
    w 3 = m.height root ∧
    p 0 = -1 ∧ p 1 = m.c ∧ p 2 = m.answer root ∧
    w ⬝ᵥ p = 0 := by
  have iu : (m.mat *ᵥ m.u) 0 = -1 ∧ (m.mat *ᵥ m.u) 1 = m.c := by
    simpa [u] using m.pair (-1) m.c 0 nd
  have iv : (m.mat *ᵥ m.v) 0 = 0 ∧ (m.mat *ᵥ m.v) 1 = 0 := by
    simpa [v] using m.pair (-m.vb 0) (-m.vb 1) 1 nd
  have hu : m.u 3 = 0 := rfl
  have hv : m.v 3 = 1 := rfl
  have a : m.u ⬝ᵥ (m.mat *ᵥ m.u) = m.A := by
    simp [A,dotProduct,Fin.sum_univ_four,iu,hu,← act]
  have b : m.u ⬝ᵥ (m.mat *ᵥ m.v) = m.B := by
    simp [B,dotProduct,Fin.sum_univ_four,iv,hu,← act]
  have c : m.v ⬝ᵥ (m.mat *ᵥ m.v) = m.C := by
    simp [C,dotProduct,Fin.sum_univ_four,iv,hv,← act]
  have d : m.v ⬝ᵥ (m.mat *ᵥ m.u) = m.B := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm,
      ← Matrix.mulVec_transpose, sym.eq,b]
  simp [answer,solution,Matrix.mulVec_add,Matrix.mulVec_smul,iu,iv,hu,hv,
    ← act,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,a,b,c,d]
  unfold height
  field_simp
  unfold rad at *
  linear_combination h

end Cast
end

namespace Cast
variable [Zoom]
structure Ready (m : Cast K) (ε : K) : Prop where
  small : ε ≤ 1e-10
  clear (i j) : |m.h i j - Matrix.diagonal dim i j| ≤ 1e-9
  cross (i) : i ≠ 2 → |m.h 2 i| ≤ ε
  tt : |m.t| ≤ ε
  aa : |m.a| ≤ ε
  bb : |m.b| ≤ ε
  cc : |m.c| ≤ 2.7

abbrev Scale (x : K) := 1 ≤ x ∧ x ≤ 100
structure Works (m : Cast K) (ε : K) : Prop where
  dis : Scale m.dis
  c : Scale m.C
  rad : Scale m.rad
  ok : 0 < m.height K.sqrt
  bound : |m.answer K.sqrt| ≤ 500 * ε

variable {m : Cast K} {ε : K} (g : Ready m ε)
include g

theorem Ready.shape (i) :
    |m.vt i - Matrix.diagonal dim i 0| ≤ 1e-8 ∧
    |m.va i - Matrix.diagonal dim i 1| ≤ 1e-8 ∧
    |m.vb i - Matrix.diagonal dim i 3| ≤ 1e-8 := by
  have ci : |m.h i 2| ≤ 10 := by
    have h := g.clear i 2
    rw [Matrix.diagonal_apply] at h
    split_ifs at h with e
    · subst i
      change |m.h 2 2 - 3| ≤ _ at h
      ksolve [h]
    · ksolve [h]
  unfold vt va vb
  ksolve [ci,g.tt,g.aa,g.bb,g.small,g.clear i 0,g.clear i 1,g.clear i 3]

theorem Ready.base :
    2.99 ≤ m.dis ∧ m.dis ≤ 3.01 ∧
    2.9 ≤ m.u 0 ∧ m.u 0 ≤ 3.1 ∧ |m.u 1| ≤ 0.4 ∧
    |m.v 0| ≤ 0.001 ∧ |m.v 1| ≤ 0.001 := by
  have a := g.shape 0
  have b := g.shape 1
  simp [dim] at a b
  have d : 2.99 ≤ m.dis ∧ m.dis ≤ 3.01 := by
    unfold dis
    ksolve [a,b]
  simp only [u,v,dir,vec4_0,vec4_1,x,y]
  have dp : 0 < m.dis := by ksolve [d]
  simp only [abs_div, abs_of_pos dp, le_div_iff₀ dp, div_le_iff₀ dp]
  ksolve [a,b,d,g.cc]

theorem Ready.localize :
    |m.u 2| ≤ 6 * ε ∧ |m.v 2| ≤ 6 * ε := by
  change |m.tilt (m.u 0) (m.u 1) 0| ≤ _ ∧ |m.tilt (m.v 0) (m.v 1) 1| ≤ _
  unfold tilt
  ksolve [g.base,g.tt,g.aa,g.bb]

theorem Ready.pale :
    |m.row m.u 2| ≤ 50 * ε ∧ |m.row m.v 2| ≤ 50 * ε ∧
    |m.row m.v 3 - 9| ≤ 0.01 := by
  have t := g.clear 2 2
  have a := g.clear 3 0
  have b := g.clear 3 1
  have c := g.clear 3 2
  have d := g.clear 3 3
  simp [dim] at t a b c d
  unfold row
  rw [show m.u 3 = 0 from rfl,show m.v 3 = 1 from rfl]
  ksolve [t,a,b,c,d,g.small,g.base,g.localize,
    g.cross 0 (by decide),g.cross 1 (by decide),g.cross 3 (by decide)]

theorem Ready.works : Works m ε := by
  have abc : -5 ≤ m.A ∧ m.A ≤ -1 ∧ |m.B| ≤ 0.1 ∧ 8 ≤ m.C ∧ m.C ≤ 10 := by
    unfold A B C
    ksolve [g.base,g.small,g.localize,g.pale,g.cc]
  have r : 5 ≤ m.rad ∧ m.rad ≤ 55 := by
    unfold rad
    ksolve [abc]
  have h : 0 < m.height K.sqrt ∧ m.height K.sqrt ≤ 2 := by
    unfold height
    have cp : 0 < m.C := by ksolve [abc]
    rw [lt_div_iff₀ cp,div_le_iff₀ cp]
    ksolve [r,abc]
  constructor
  · ksolve [g.base]
  · ksolve [abc]
  · ksolve [r]
  · exact h.1
  unfold answer
  ksolve [g.pale,h]

omit g
variable [Request] [Design] [Block] [Bell] [AlmanacTables]
variable {p : Port} {D : X → Prop} [ArcTheory] [ElemTheory]

theorem glint {s : X → Cast K} {r : Hy (V 4 → Cast ℝ)}
    (row : ∀ i j, Glint p D (fun x => (s x).h i j) (fun x => (r x).h i j))
    (t : Glint p D (fun x => (s x).t) (fun x => (r x).t))
    (a : Glint p D (fun x => (s x).a) (fun x => (r x).a))
    (b : Glint p D (fun x => (s x).b) (fun x => (r x).b))
    (c : Glint p D (fun x => (s x).c) (fun x => (r x).c))
    (hw : ∀ x, D x → ∀ y, Breeze p x y → Works (s y) ε) :
    Glint p D (fun x => (s x).answer K.sqrt) (fun x => (r x).answer Real.sqrt) := by
  have vt i := (row i 0).add ((row i 2).mul t)
  have va i := (row i 1).add ((row i 2).mul a)
  have vb i := (row i 3).add ((row i 2).mul b)
  have dis : Glint p D (fun x => (s x).dis) (fun x => (r x).dis) :=
    ((vt 1).mul (va 0)).sub ((vt 0).mul (va 1))
  have unit {z} (h : Scale z) := unitPrice (x := z) (by ksolve [h])
  have ok x hx y hy := unit (hw x hx y hy).dis
  have aux {k l j : Invoice} {o n w : Raw} (hk : Glint p D k o) (hl : Glint p D l n)
      (hj : Glint p D j w) :
      ∀ i, Glint p D (fun x => (s x).dir (k x) (l x) (j x) i)
        (fun x => (r x).dir (o x) (n x) (w x) i) := by
    have x := ((hl.mul (va 0)).sub (hk.mul (va 1))).div dis ok
    have y := ((hk.mul (vt 1)).sub (hl.mul (vt 0))).div dis ok
    exact all_four ⟨x,y,((t.mul x).add (a.mul y)).add (b.mul hj),hj⟩
  have u i : Glint p D (fun x => (s x).u i) (fun x => (r x).u i) := aux Glint.one.neg c .zero i
  have v i : Glint p D (fun x => (s x).v i) (fun x => (r x).v i) := aux (vb 0).neg (vb 1).neg .one i
  have up i : Glint p D (fun x => (s x).row (s x).u i) (fun x => (r x).row (r x).u i) :=
    ((((row i 0).mul (u 0)).add ((row i 1).mul (u 1))).add
      ((row i 2).mul (u 2))).add ((row i 3).mul (u 3))
  have vp i : Glint p D (fun x => (s x).row (s x).v i) (fun x => (r x).row (r x).v i) :=
    ((((row i 0).mul (v 0)).add ((row i 1).mul (v 1))).add
      ((row i 2).mul (v 2))).add ((row i 3).mul (v 3))
  have A : Glint p D (fun x => (s x).A) (fun x => (r x).A) := ((u 0).neg.add ((u 1).mul c)).add ((u 2).mul (up 2))
  have B : Glint p D (fun x => (s x).B) (fun x => (r x).B) := (u 2).mul (vp 2)
  have C : Glint p D (fun x => (s x).C) (fun x => (r x).C) := ((v 2).mul (vp 2)).add (vp 3)
  have rad : Glint p D (fun x => (s x).rad) (fun x => (r x).rad) := (B.mul B).sub (A.mul C)
  have root := rad.sqrt (fun x hx y hy => ⟨unit (hw x hx y hy).rad,by ksolve [(hw x hx y hy).rad]⟩)
  exact (up 2).add (((root.sub B).div C (fun x hx y hy => unit (hw x hx y hy).c)).mul (vp 2))

end Cast

def flat {α : Type} [Zero α] (x : Fin 4 → α) : Fin 4 → α :=
  vec4 (x 0) (x 1) (x 2) 0

variable [Zoom] [Request] [Design] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]

def ledge (p : Port) (v : X) (x : X) :=
  difZ (L p true) (unC p true (flat x)) v
def ledgeR [UIdx] (v : V 4) (x : V 4) :=
  fderiv ℝ (LR true) (unCR true (flat x)) v

namespace Good
variable {p : Port} (g : Good p) {x : X}
include g

theorem level (hx : Mid p x) :
    Window (unC p true (flat x)) ∧ unC p true (flat x) 3 = 0 := by
  have h : Cabin 0.0005 (flat x) := by skies g [hx] unfolding flat
  rw [g.un_shift true h]
  skies g [hx,(g.freshAt true).tiny _ h] unfolding flat

theorem ledge_glint {v} {u : Hy (V 4)} (h : Reads v (p.atWorld u)) :
    Glint p (Mid p) (ledge p v) (ledgeR u) := by
  have a {x} (hx : Mid p x) : Cabin 0.0005 (flat x) := by skies g [hx] unfolding flat
  have b {x} (hx : Mid p x) : Cabin 0.0006 (unC p true (flat x)) := by
    skies g [(g.level hx).1]
  constructor
  · intro x hx y hy hb
    have c : Arc (fun t => flat (y t)) := av4 (hy.apply _) (hy.apply _) (hy.apply _) (.const _)
    have d : MapsTo (fun t => flat (y t)) delta {z | Breeze p (flat x) z} :=
      fun _ ht => ⟨(hb ht).time,(hb ht).angle,(hb ht).radius,high_same _⟩
    exact (((g.glintL true).wage _ (b hx)).hol_difZ_const (g.wide _) v)
      ((g.turnC true).hol_back g (by skies g [a hx]) c d)
      (fun _ ht => (g.turnC true).motion_back g (by skies g [a hx]) (d ht))
  · intro x w hx hw
    have e : unC p true (flat (x+w)) = unC p true (flat x) + w := by
      rw [show flat (x+w) = flat x + w from ext4 rfl rfl rfl (by
        rw [Pi.add_apply,hw.2.2.2,add_zero]; rfl)]
      exact (g.turnC true).period_back g (by skies g [a hx]) hw
    unfold ledge
    rw [e]
    have hh : (fun y => L p true (y+w)) =ᶠ[nhdsZ (unC p true (flat x))] L p true := by
      filter_upwards [g.near _] with y hy
      exact (g.glintL true).period _ _ ((g.level hx).1.grow g hy (by skies g [])) hw
    have eq := iterZ_add_const 1 (L p true) (unC p true (flat x)) w (fun _ => v)
    rw [iterZ_one,iterZ_one] at eq
    exact eq.symm.trans (difZ_congr hh v)
  · intro x hx
    have i := DrawsAt.id (a := x)
    have d : DrawsAt flat (fun [UIdx] => flat) x :=
      .pi (all_four ⟨i.apply 0,i.apply 1,i.apply 2,.zero⟩)
    have j : DrawsAt (unC p true) (p.atWorld (unCR true)) (flat x) :=
      (g.turnC true).draw_back g (u := eC) (by skies g [a hx]) (readVec .zero .zero .one .zero)
    exact ((((g.glintL true).draw _ (b hx)).difZ h).comp j).comp d

end Good

def castOf (p : Port) (x : X) : Cast K where
  h := day p x
  t := p.s * ledge p eT x * p.slow
  a := p.s * ledge p eP x
  b := p.s * ledge p eY x
  c := -K.sqrt 27 * (0.5 + p.s * x 2 * 0.00001)

def castR [UIdx] (x : V 4) : Cast ℝ where
  h := dayR x
  t := photonWidth * ledgeR eT x * Bell.slow
  a := photonWidth * ledgeR eP x
  b := photonWidth * ledgeR eY x
  c := -√27 * (0.5 + photonWidth * x 2 * 0.00001)

def yawCore (p : Port) (x : X) := (castOf p x).answer K.sqrt
def yawCoreR [UIdx] (x : V 4) := (castR x).answer Real.sqrt

abbrev Warm (p : Port) (x : X) := |x 2 - 0.24| ≤ 0.8 * band p
abbrev bleached (p : Port) := p.pow (1.78*s 800)

namespace Steady
variable [AxK.Theory] {p : Port} (h : Steady p) {x : X}
include h

theorem ready (hx : Mid p x) : (castOf p x).Ready (bleached p) := by
  let g := h.toGood
  obtain ⟨hy,hz⟩ := g.level hx
  constructor
  · skies g []
  · exact g.bright hx
  · intro i hi
    exact le_trans (g.pale hx hi) (by skies g [])
  · simp only [castOf,ledge]
    skies g [h.shineL true _ hy eT (four.mpr (by skies g [])) rfl rfl]
  · simp only [castOf,ledge]
    skies g [h.shineL true _ hy eP (four.mpr (by skies g [])) rfl rfl]
  · simp only [castOf,ledge]
    skies g [h.tilt true hy,hz]
  · simp only [castOf]
    have e : |K.sqrt 27| ≤ 5.2 := by skies g []
    skies g [hx,e]

theorem core_glint : Glint p (Warm p) (yawCore p) yawCoreR := by
  let g := h.toGood
  have ss : Glint p (Mid p) (fun _ => p.s) (fun _ => photonWidth) := .const g.read_spin
  have i : ∀ x, Warm p x → Mid p x := fun _ hx => by skies g [hx]
  refine Cast.glint (ε := bleached p) (s := castOf p) (r := castR)
    (fun a b => (g.glint_day a b).subdom i) ?_ ?_ ?_ ?_ ?_
  · have l := g.ledge_glint (v := eT) (u := eT) (readVec .one .zero .zero .zero)
    have m : Glint p (Mid p) (fun _ => p.slow) (fun _ => Bell.slow) := .const g.read_slow
    exact ((ss.mul l).mul m).subdom i
  · have l := g.ledge_glint (v := eP) (u := eP) (readVec .zero .one .zero .zero)
    exact (ss.mul l).subdom i
  · have l := g.ledge_glint (v := eY) (u := eY) (readVec .zero .zero .zero .one)
    exact (ss.mul l).subdom i
  · exact Glint.mul (.const ((Reads.ofNat 27).sqrt.neg))
      (.add (.const readDec) (((ss.subdom i).mul .radial).mul (.const readDec)))
  · intro x hx y b
    have t : p.dw * s 271 ≤ deep p := by price [g.dw]
    exact (h.ready (by skies g [hx,g.lt _ b.radius t])).works

theorem core_tiny (hx : Mid p x) :
    |yawCore p x| ≤ p.pow (1.76*s 800) :=
  (h.ready hx).works.bound.trans (by skies h.toGood [])

open scoped Matrix

/-- Tangency at the plus crossing. The velocity is in ordinary
polar coordinates, and the final clause is in the drawing. -/
theorem tangency (hx : Mid p x) (hz : x 3 = 0) :
    ∃ v : X,
      let q := day p x *ᵥ v
      v ⬝ᵥ q = 0 ∧ 0 < v 3 ∧ q 0 = -1 ∧
      q 1 = -K.sqrt 27 * (1/2 + (p.s*x 2)/10^5) ∧
      q 2 = yawCore p x ∧
      difZ (L p true) (unC p true x) (vec4 (p.slow*v 0) (v 1) 0 (v 3)) = v 2 / p.s := by
  let g := h.toGood
  let m := castOf p x
  let v := m.solution K.sqrt
  have w : m.Works (bleached p) := (h.ready hx).works
  obtain ⟨a,b,c,e,f⟩ := m.solved K.sqrt (K.sq_sqrt (by ksolve [w.rad]))
    (by ksolve [w.dis]) (by ksolve [w.c]) (g.sym_day hx)
  refine ⟨v,f,w.ok.trans_eq a.symm,b,c.trans ?_,e,?_⟩
  · simp only [m,castOf]; ring
  have t : v 2 = m.t * v 0 + m.a * v 1 + m.b * v 3 := m.tangent K.sqrt
  have fx : flat x = x := ext4 rfl rfl rfl hz.symm
  simp only [m,castOf,ledge,fx] at t
  have hy := (g.level hx).1
  rw [fx] at hy
  have l : HolAt (L p true) (unC p true x) :=
    (g.glintL true).atZ g (by skies g [hy])
  have vec : vec4 (p.slow*v 0) (v 1) 0 (v 3) =
      (p.slow*v 0) • eT + v 1 • eP + v 3 • eY := by
    apply ext4 <;> skies g []
  rw [vec,l.difZ_dir_add,l.difZ_dir_add,l.difZ_dir_smul,
    l.difZ_dir_smul,l.difZ_dir_smul,t,eq_div_iff g.spin_pos.ne']
  simp only [smul_eq_mul]; ring

end Steady

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze
