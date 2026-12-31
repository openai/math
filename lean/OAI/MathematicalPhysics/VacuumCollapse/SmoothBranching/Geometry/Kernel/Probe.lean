module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Stage

/-!
# Probes for the anisotropic kernel estimates

At a fixed pair of width parameters, we have nominal thickness d in
one distinguished direction, and b (potentially larger) transversally.
We can move on these scales. The key estimate is that evaluating the
input fields here gives negative-regularity bounds with no loss of
strength. We prove:

* a motion lemma, giving control through probe derivatives;
* a rolling lemma to pay for the long transverse displacements in
  the statistical case;
* also, at large d, an improved estimate for the source in the
  grazing case.

And we use Taylor to estimate slow chart quantities on these
probes; these will help us control curvature and drift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Bichar Ultra Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open scoped ChartNotation

open Hue ContinuousLinearMap Radial
open Function (uncurry)

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section

variable {P : Palette} {c : Hue} {n : ℕ} {a : Hy ℝ}

lemma Reg.apply {f : Hy (Ω → E → F →L[ℝ] G)} {g : Hy (Ω → E → F)}
    (hf : Reg P n c a f) (hg : Reg P n steady 1 g) :
    Reg P n c a (fun j z => f j z (g j z)) :=
  hf.bilin_right (ContinuousLinearMap.id ..) hg

lemma Reg.feed {f : Hy (Ω → E → F →L[ℝ] G)} {g : Hy (Ω → E → F)}
    (hg : Reg P n c a g) (hf : Reg P n steady 1 f) :
    Reg P n c a (fun j z => f j z (g j z)) :=
  hf.bilin_left (ContinuousLinearMap.id ..) hg

lemma Visit.nice {R : Rad P.B} {x : Hy F} {f : Hy (Ω → E → F)}
    (h : Visit P R n x f) : Nice P n f where
  cd j hx := by
    filter_upwards [h.delta.cd j hx] with _ h
    simpa only [sub_add_cancel] using h.add (contDiffAt_const (c := x))

end

lemma Stage.stay (S : Stage) {n : ℕ} : Visit S.P S.R n S.q₀ (fun j (_ : E) => S.test j) :=
  ⟨.of_color (.of_rough S.spread)⟩

/-- A window associated with this stage. -/
structure Probe (S : Stage) extends Window S.P.B S.ε

omit [NormedSpace ℝ E] in
lemma triangle {B : Budget} {x y z : Hy E} {a : Hy ℝ}
    (h : ‖x-y‖ ≲[B] a) (g : ‖y-z‖ ≲[B] a) : ‖x-z‖ ≲[B] a := by
  have p : ‖x-y + (y-z)‖ ≲[B] a := by vgrow [h,g]
  simpa only [sub_add_sub_cancel] using p

namespace Probe

variable {S : Stage}

local notation "P" => S.P
local notation "B" => S.P.B
local notation "q₀" => S.q₀
local notation "k" => S.k
local notation "ε" => S.ε
local notation "A" => S.A
local notation "τ" => S.τ
local notation "η" => S.η

abbrev Param := Q × X
abbrev Domain := Param × Offset

variable (W : Probe S) {n : ℕ} {a : Hy ℝ}

lemma b_reach : W.b ≲[B] S.R.r := W.top

lemma root_reach : Real.sqrt W.d ≲[B] S.R.r := W.root_hi

/-! ## Probe locations -/

def zoom : Hy (Q →L[ℝ] Q) :=
  (W.d • ContinuousLinearMap.fst ..).prod (Real.sqrt W.d • ContinuousLinearMap.snd ..)

def stretch : Hy (X →L[ℝ] X) :=
  ContinuousLinearMap.pi fun j => W.thick j • ContinuousLinearMap.proj j

/-- Phase probing alone. -/
def phase : Hy (Ω → Q → Q) :=
  fun j t => S.test j + W.zoom t

/-- Offset map at a phase. -/
def O : Hy (Q → Offset →L[ℝ] X) :=
  fun q => Flat.offsets (S.s.e q) W.p

/-- The whole probe, as phase and chart displacement. -/
def q : Hy (Ω → Domain → Q) := fun j z => W.phase j z.1.1

def y : Hy (Ω → Domain → X) := fun j z => W.O (W.q j z) z.2 + W.stretch z.1.2

/-- Evaluate a joint chart field on this probe. -/
def read {H : Type} (f : Hy (Q → X → H)) : Hy (Ω → Domain → H) :=
  fun j z => f (W.q j z) (W.y j z)

/-- Output in physical space. -/
def Y (i : Fin 3) : Hy (Ω → Domain → X) :=
  W.read (S.s.Y i)

lemma ds : W.d ≲[B] Real.sqrt W.d := W.db.trans W.bs

lemma zoom_reg :
    Reg P n steady (Real.sqrt W.d) (fun _ z => W.zoom z) :=
  (Reg.self.fst.scale W.d (by ugrow [W.ds])).prod
    (Reg.self.snd.scale (Real.sqrt W.d) (by ugrow []))

lemma zoom_size (v : Q) : ‖W.zoom v‖ ≲[B] Real.sqrt W.d :=
  (W.zoom_reg (n := 0)).val default (.const _)

lemma phase_visit : Visit P S.R n q₀ W.phase :=
  S.stay.add (W.zoom_reg.mono W.root_reach)

lemma q_visit : Visit P S.R n q₀ W.q :=
  W.phase_visit.fst_pre.fst_pre

lemma q_eval {f : Hy (Q → F)} (h : Slow S.R n a f q₀) (hn : 1 ≤ n) :
    Reg P n steady a (fun j z => f (W.q j z)) :=
  h.eval W.q_visit hn

lemma O_slow : Slow S.R (k+32) W.b W.O q₀ :=
  W.offsets S.e

lemma y_row (l : I) :
    Reg P (k+32) steady (W.thick l) (fun j z => W.y j z l) :=
  ((W.q_eval (W.offsets_row S.e l) (by omega)).apply Reg.self.snd).add
    ((Reg.self.fst.snd.proj l).scale (W.thick l) (by ugrow []))

lemma y_reg : Reg P (k+32) steady W.b W.y :=
  .pi fun l => (W.y_row l).mono (W.thick_max l)

lemma visit :
    Visit P S.R (k+32) S.base (fun j z => (W.q j z,W.y j z)) :=
  W.q_visit.prod (.zero (W.y_reg.mono W.b_reach))

lemma close (j : Hy Ω) {z : Hy Domain} (hz : ‖z‖ ≲[B] 1) :
    S.R.Close (W.q j z,W.y j z) S.base :=
  W.visit.close j hz

lemma eval {f : Hy (Q → X → F)} (h : Slow S.R n a (uncurry f) S.base)
    (hn : 1 ≤ n ∧ n ≤ k+32) :
    Reg P n steady a (W.read f) :=
  h.eval (W.visit.cut hn.2) hn.1

/-! ## Taylor on readout -/

section

variable {f : Hy (Q → X → F)}

lemma read_reg (h : Slow S.R n a (uncurry f) S.base) (hn : k+24 ≤ n) :
    Reg P (k+24) steady a (W.read f) :=
  W.eval (h.cut hn) (by omega)

lemma at_zero (h : Slow S.R n a (uncurry f) S.base) (hn : k+24 ≤ n) :
    Reg P (k+24) steady a (fun j z => f (W.q j z) 0) :=
  (h.cut hn).eval (W.q_visit.prod .const) (by omega)

variable [CompleteSpace F]

lemma diff_reg (h : Slow S.R n 1 (uncurry f) S.base) (hn : k+24+1 ≤ n) :
    Reg P (k+24) steady W.b (fun j z => W.read f j z - f (W.q j z) 0) := by
  have d := (h.cut hn).increment (by omega) (W.q_visit.prod .const)
    (Reg.zero.prod (W.y_reg.cut (by omega))) W.b_reach
  simpa only [read,Function.uncurry,Prod.fst_add,Prod.snd_add,add_zero,zero_add,one_mul] using d

lemma vanishes (h : Slow S.R n 1 (uncurry f) S.base) (hn : k+24+1 ≤ n)
    (he : ∀ q : Hy Q, S.R.Close q q₀ → Ev (f q 0 = 0)) :
    Reg P (k+24) steady W.b (W.read f) :=
  (W.diff_reg h hn).congr fun j z hz =>
    (he _ (W.close j hz).fst).mono fun e => by rw [e,sub_zero]

lemma taylor (h : Slow S.R n 1 (uncurry f) S.base) (hn : k+24+2 ≤ n) :
    Reg P (k+24) steady (W.b^2)
      (fun j z => W.read f j z - fderiv ℝ (f (W.q j z)) 0 (W.y j z) - f (W.q j z) 0) := by
  have d := (h.cut hn).taylor (by omega) (W.q_visit.prod .const)
    (Reg.zero.prod (W.y_reg.cut (by omega))) W.b_reach
  simp only [one_mul] at d
  refine d.congr fun j z hz => ?_
  filter_upwards [h.joint ((W.close j hz).fst.prod .rfl) (m := 1) (by omega)] with _ hh
  rw [hh.deriv_eq]
  simp only [read, Function.uncurry, Prod.fst_add, Prod.snd_add, add_zero, zero_add]

end

section

variable {i : Fin 3} (hi : S.Active i)
include hi

lemma G_diff :
    Reg P (k+24) steady (W.b^2) (fun j z => W.read (S.s.G i) j z - Flat.m) := by
  refine (W.taylor (S.G hi) (by omega)).congr fun j z hz => ?_
  have h := (W.close j hz).fst
  filter_upwards [S.G_zero hi h,S.G_normal (i := i) h] with _ g e
  rw [e,g,zero_apply,sub_zero]

lemma G_pd (l : I) :
    Reg P (k+24) steady W.b (W.read fun q => pd l (S.s.G i q)) := by
  refine W.vanishes ((S.G hi).pd l) (by omega) fun _ h => ?_
  filter_upwards [S.G_normal (i := i) h] with _ e
  rw [pd,e,zero_apply]

lemma Z_reg :
    Reg P (k+24) steady W.b (W.read (S.s.Z i)) :=
  W.vanishes (S.Z hi) (by omega) fun _ h => S.Z_zero hi h

def slope (S : Stage) (i : Fin 3) : Hy (Q → ℝ) :=
  fun q => pd Flat.v (S.s.Z i q) 0 Flat.v

lemma slope_reg :
    Reg P (k+24) steady 1 (fun j z => slope S i (W.q j z)) :=
  (W.at_zero ((S.Z hi).pd Flat.v) (by omega)).proj _

omit hi in
lemma axis_sum (v : X) : ∑ l, v l • Flat.axis l = v := by
  ext j
  simp [Flat.axis, Pi.single_apply]

omit hi in
lemma deriv_sum (f : X → F) (y v : X) :
    fderiv ℝ f y v = ∑ l, v l • pd l f y :=
  calc
    _ = fderiv ℝ f y (∑ l, v l • Flat.axis l) := by rw [axis_sum]
    _ = _ := by rw [map_sum]; simp only [map_smul]; rfl

lemma Z_line {q : Hy Q} (hq : S.R.Close q q₀) (v : Hy X) :
    Ev (fderiv ℝ (S.s.Z i q) 0 v Flat.v = slope S i q * v Flat.v) := by
  have h : Ev (∀ l ≠ Flat.v, pd l (S.s.Z i q) 0 Flat.v = 0) :=
    Filter.eventually_all.mpr fun l =>
    Filter.eventually_all.mpr fun hl => S.Z_trans hi hq hl
  filter_upwards [h] with _ h
  rw [deriv_sum,Finset.sum_apply,Finset.sum_eq_single Flat.v]
  · exact mul_comm ..
  · intro l _ hl
    rw [Pi.smul_apply,h l hl,smul_zero]
  · simp

lemma Z_profile :
    Reg P (k+24) steady (W.b^2)
      (fun j z => W.read (S.s.Z i) j z Flat.v - slope S i (W.q j z) * W.y j z Flat.v) := by
  refine ((W.taylor (S.Z hi) (by omega)).proj Flat.v).congr fun j z hz => ?_
  have h := (W.close j hz).fst
  filter_upwards [S.Z_zero hi h,Z_line hi h (W.y j z)] with _ a b
  rw [a,sub_zero,Pi.sub_apply,b]

lemma Z_row (l : I) :
    Reg P (k+24) steady (W.thick l) (fun j z => W.read (S.s.Z i) j z l) := by
  by_cases hl : l = Flat.v
  · subst l
    have m := (W.slope_reg hi).left ((W.y_row Flat.v).cut (by omega))
    refine ((((W.Z_profile hi).mono (W.sq.trans (W.thick_min _))).add m).congr ?_)
    exact fun _ _ _ => .of_forall (sub_add_cancel ..)
  · simp only [Window.thick,ite_eq_right hl]
    exact (W.Z_reg hi).proj l

end

/-! ## The y-derivatives become probe derivatives -/

section

variable [UIdx]

lemma stretch_coord (v : X) (l : I) : W.stretch v l = W.thick l * v l := rfl

lemma stretch_axis (l : I) :
    W.stretch (Flat.axis l) = W.thick l • Flat.axis l := by
  funext j
  rw [stretch_coord,Pi.smul_apply,smul_eq_mul]
  by_cases e : j = l
  · rw [e]
  · simp [Flat.axis,e]

lemma q_tan (j : Ω) (z v : Domain) :
    HasTan z v (W.q j) (W.zoom v.1.1) := by
  have h := (HasTan.const z v (S.test j)).add ((HasTan.id z v).fst.fst.clm W.zoom)
  rw [zero_add] at h
  exact h

variable {j : Ω} {z : Domain}

lemma vertical_tan (h : DifferentiableAt ℝ W.O (W.q j z)) (v : X) (w : Offset) :
    HasTan z ((0,v),w) (fun t => (W.q j t, W.y j t))
      (0,W.O (W.q j z) w + W.stretch v) := by
  have g := HasTan.id z ((0,v),w)
  have p := W.q_tan j z ((0,v),w)
  simp only [map_zero] at p
  have d := ((p.comp (.of_diff h)).clm_apply g.snd).add (g.fst.snd.clm W.stretch)
  simp only [map_zero,zero_apply,zero_add] at d
  exact p.prod d

lemma vertical_eq {f : Hy (Q → X → F)} (h : DifferentiableAt ℝ W.O (W.q j z))
    (hf : Flat.Joint 1 f (W.q j z) (W.y j z))
    (v : X) (w : Offset) :
    fderiv ℝ (W.read f j) z ((0,v),w) =
      fderiv ℝ (f (W.q j z)) (W.y j z) (W.O (W.q j z) w + W.stretch v) := by
  rw [hf.deriv_eq]
  exact ((W.vertical_tan h v w).comp (.of_diff hf.diff)).eq

end

lemma O_diff (j : Hy Ω) {z : Hy Domain} (hz : ‖z‖ ≲[B] 1) :
    Ev (DifferentiableAt ℝ W.O (W.q j z)) :=
  (W.O_slow.move (W.close j hz).fst).diff (by omega)

/-! ## Motion

Horizontal contribution to a probe derivative comes from varying
phase while holding chart displacement fixed. This contribution costs
only d. We convert it into a vertical motion, i.e. in the chart variable.
-/

section

variable (i : Fin 3)

def jointD : Hy (Q → X → Param →L[ℝ] X) :=
  fun q y => fderiv ℝ (uncurry (S.s.Y i)) (q,y)

def horiz (v : Param) : Hy (Ω → Domain → X) :=
  fun j z => jointD (S := S) i (W.q j z) (W.y j z) (W.zoom v.1,0)

def jac : Hy (Ω → Domain → X →L[ℝ] X) :=
  W.read (fun q => fderiv ℝ (S.s.Y i q))

def jacBack : Hy (Ω → Domain → X →L[ℝ] X) :=
  W.read (fun q y => (S.s.D q)⁻¹ • mulVecB (S.s.J i q y)⁻¹)

def step (v : Param) : Hy (Ω → Domain → X) :=
  fun j z => W.jacBack i j z (W.horiz i v j z) + fderiv ℝ (W.y j) z (v,0)

end

section

variable {i : Fin 3} (hi : S.Active i)
include hi

lemma nice_Y : Nice P (k+31) (W.Y i) where
  cd j hz := by
    filter_upwards [S.Y_joint hi (W.close j hz),
      (W.visit.nice.cut (show k+31 ≤ k+32 by omega)).cd j hz] with _ h g
    exact h.cd.comp (f := fun z => (W.q j z, W.y j z)) _ g

lemma jac_reg : Reg P (k+24) steady 1 (W.jac i) :=
  W.read_reg (S.jac_slow hi) (by omega)

lemma jacBack_reg : Reg P (k+24) steady 1 (W.jacBack i) := by
  unfold jacBack
  exact W.read_reg ((S.D_inv.cut (by omega)).fst_pre.scale ((S.Ji hi).map mulVecB))
    (by omega)

lemma jac_right (j : Hy Ω) {z : Hy Domain} (hz : ‖z‖ ≲[B] 1) (v : Hy X) :
    Ev (W.jac i j z (W.jacBack i j z v) = v) := by
  have h := W.close j hz
  filter_upwards [S.J_ne hi h,S.D_ne h.fst] with _ hj hd
  simp only [jac,jacBack,read]
  let m := S.s.J i (W.q j z) (W.y j z)
  let d := S.s.D (W.q j z)
  rw [(S.s.Y_tan ..).eq]
  change d • (m *ᵥ (d⁻¹ • (m⁻¹ *ᵥ v))) = v
  rw [Matrix.mulVec_smul,smul_inv_smul₀ hd,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj),Matrix.one_mulVec]

lemma jointD_zero {q : Hy Q} (hq : S.R.Close q q₀) (v : Hy Q) :
    Ev (jointD (S := S) i q 0 (v,0) = v.1) := by
  filter_upwards [S.Y_joint hi (hq.prod .rfl)] with _ h
  have g := ((HasTan.id q v).prod (.const _ _ 0)).comp
    (.of_diff (h.cut (by omega)).diff)
  simp only [Function.uncurry, Scene.Y_zero] at g
  exact g.eq.symm.trans (HasTan.id q v).fst.eq

lemma horiz_reg (v : Param) : Reg P (k+24) steady W.d (W.horiz i v) := by
  let f := @jointD S i
  have hf : Slow S.R (k+30) 1 (uncurry f) S.base := (S.Y hi).deriv'
  have dv := W.diff_reg hf (by omega)
  have dh := dv.apply_left ((Reg.const (W.zoom_size v.1)).prod Reg.zero)
  have h₀ : Reg P (k+24) steady W.d
      (fun _ (_ : Domain) => (W.zoom v.1).1) :=
    .const (show ‖W.d • v.1.1‖ ≲[B] _ by vgrow [])
  refine ((dh.mono (by ugrow [W.bs,W.d_pos])).add h₀).congr fun j z hz => ?_
  filter_upwards [jointD_zero hi (W.close j hz).fst (W.zoom v.1)] with _ e
  rw [sub_apply,e,sub_add_cancel]
  rfl

lemma step_reg (v : Param) (l : I) :
    Reg P (k+24) steady (W.thick l) (fun j z => W.step i v j z l) := by
  have h := (W.horiz_reg hi v).feed (W.jacBack_reg hi)
  refine ((h.mono (W.thick_min l)).proj l).add
    (show Reg P (k+24) steady _ (fun j z => fderiv ℝ (W.y j) z (v,0) l) from ?_)
  refine (((W.y_row l).derivative (by omega) (by omega)).apply_const (v,0)).congr
    fun j z hz => ?_
  filter_upwards [W.y_reg.diff j hz (by omega)] with _ hy
  exact ((HasTan.of_diff hy).clm (ContinuousLinearMap.proj l)).eq

lemma output_deriv (v : Param) (j : Hy Ω) {z : Hy Domain} (hz : ‖z‖ ≲[B] 1) :
    Ev (fderiv ℝ (W.Y i j) z (v,0) = W.jac i j z (W.step i v j z)) := by
  filter_upwards [S.Y_joint hi (W.close j hz),
    W.y_reg.diff j hz (by omega),
    W.jac_right hi j hz (W.horiz i v j z)] with _ h hy e
  rw [step,map_add,e]
  have g := h.cut (show 1 ≤ k+31 by omega)
  have t := ((W.q_tan j z (v,0)).prod (HasTan.of_diff hy)).comp (.of_diff g.diff)
  refine t.eq.trans ?_
  simp only [jac, read, horiz, jointD]
  rw [g.deriv_eq,← map_add,Prod.mk_add_mk,zero_add,add_zero]

lemma output_offset (j : Hy Ω) {z : Hy Domain} (hz : ‖z‖ ≲[B] 1) (w : Hy Offset) :
    Ev (fderiv ℝ (W.Y i j) z (0,w) = W.jac i j z (W.O (W.q j z) w)) := by
  filter_upwards [S.Y_joint hi (W.close j hz),W.O_diff j hz] with _ h d
  have t := W.vertical_eq (f := S.s.Y i) d (h.cut (by omega)) (0 : X) w
  rw [map_zero,add_zero] at t
  exact t

end

/-! ### Lifting a step -/

lemma lift_step (g : Hy (Ω → Domain → X))
    (h : ∀ l, Reg P (k+24) steady (W.thick l) (fun j z => g j z l)) :
    ∃ (v : Hy (Ω → Domain → X)) (w : Hy (Ω → Domain → Offset)),
      Reg P (k+24) steady 1 v ∧ Reg P (k+24) steady 1 w ∧
      ∀ (j : Hy Ω) (z : Hy Domain), ‖z‖ ≲[B] 1 →
        Ev (W.O (W.q j z) (w j z) + S.s.e (W.q j z) • v j z = g j z) := by
  let c : Hy (I → Ω → Domain → ℝ) :=
    fun l j z => (W.size l (S.s.e (W.q j z)))⁻¹ * g j z l
  have m := W.size_mellow (S.e.cut (show k+24 ≤ k+32 by omega))
  have hc (l) : Reg P (k+24) steady 1 (c l) :=
    ((W.q_eval (m l).inv.slow (by omega)).mul (h l)).mono (by ugrow [])
  refine ⟨fun j z => ∑ l, c l j z • Flat.axis l, fun j z => ∑ l, c l j z • Window.spread l,
    .sum _ (fun l j z => c l j z • Flat.axis l)
      (fun l _ => (hc l).left (.const (.const _))),
    .sum _ (fun l j z => c l j z • Window.spread l)
      (fun l _ => (hc l).left (.const (.const _))),
    fun j z hz => ?_⟩
  have t : Ev (∀ l, W.O (W.q j z) (c l j z • Window.spread l) +
      S.s.e (W.q j z) • (c l j z • Flat.axis l) = g j z l • Flat.axis l) := by
    refine Filter.eventually_all.mpr fun l => ?_
    filter_upwards [W.offset_lift l,(m l).pos (W.close j hz).fst] with _ e p
    rw [O,map_smul,smul_comm _ (c l j z),← smul_add,e,← mul_smul]
    simp only [c]
    rw [mul_right_comm, inv_mul_cancel₀ p.ne',one_mul]
  filter_upwards [t] with _ t
  rw [map_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  simp only [t,axis_sum]

lemma motion {i : Fin 3} (hi : S.Active i) :
    Motion P (k+23) ε (W.Y i) where
  nice := (W.nice_Y hi).cut (by omega)
  split v := by
    obtain ⟨u,w,hu,hw,e⟩ := W.lift_step (W.step i v) (W.step_reg hi v)
    have s : Reg P (k+24) steady 1 (fun j z => ε⁻¹ * S.s.e (W.q j z)) :=
      (W.q_eval (S.e.slow.cut (by omega)) (by omega)).scale ε⁻¹ (by ugrow [])
    refine ⟨fun j z => (ε⁻¹ * S.s.e (W.q j z)) • W.jac i j z (u j z),
      w,s.left ((W.jac_reg hi).apply hu),hw,fun j z hz => ?_⟩
    filter_upwards [W.output_deriv hi v j hz,W.output_offset hi j hz (w j z),e j z hz,S.ne]
      with _ a b e h
    rw [a,b,← e,map_add,map_smul,mul_smul,smul_inv_smul₀ h,add_comm]

lemma load_rough {i : Fin 3} (hi : S.Active i) {c : Hue} {f : Hy Met}
    (h : S.Signal c a f) :
    Negative P (k+23) 0 rough a (W.read (S.s.load i f)) :=
  evaluation_negative S.ne (W.Y i) (W.motion hi) f
    fun j _ hz => (h.jet (S.reached hi (W.close j hz))).cut (by omega)

/-! ## Short displacements

When thicknesses are no bigger than test length, the evaluation
samples at a common displacement, up to negligible errors.
-/

lemma y_spread (j j' : Hy Ω) {z : Hy Domain} (hz : ‖z‖ ≲[B] 1) :
    ‖W.y j z - W.y j' z‖ ≲[B] W.b * S.R.r := by
  simp only [y,add_sub_add_right_eq_sub,← sub_apply]
  have h := (W.close j' hz).fst
  have d := (W.close j hz).fst.trans h.symm
  vgrow [(W.O_slow.move h).lip (by omega) d, d.bound,hz]

lemma displacement {i : Fin 3} (hi : S.Active i)
    {z : Hy Domain} (hz : ‖z‖ ≲[B] 1) :
    ∃ v : Hy X, ‖v‖ ≲[B] W.b ∧ ∀ j : Hy Ω,
      ‖W.Y i j z - ((S.test j).1 + v)‖ ≲[B] S.R.r * W.b := by
  let j' : Hy Ω := default
  let w : Hy X := W.d • z.1.1.1
  have hw : ‖w‖ ≲[B] W.b := by unfold w; vgrow [hz,W.db]
  have hl := S.linearize_bound hi
  refine ⟨w + S.linearize i (W.y j' z), by vgrow [hw, W.y_reg.val j' hz, hl], ?_⟩
  intro j
  have c := W.close j hz
  have g := S.Y_gap hi (c.fst.prod .rfl) c.snd.bound_zero
  simp only [zero_add,Scene.Y_zero] at g
  simp only [← add_assoc]
  change ‖S.s.Y i _ _ - ((W.q j z).1 + _)‖ ≲[B] _
  apply triangle (g.trans (by ugrow [W.y_reg.val j hz]))
  simp only [add_sub_add_left_eq_sub,← map_sub]
  vgrow [hl,W.y_spread j j' hz]

lemma load_short {i : Fin 3} (hi : S.Active i) {c : Hue} {f : Hy Met}
    (h : S.Signal c a f) (hw : W.b ≲[B] η) :
    Negative P (k+23) 0 c a (W.read (S.s.load i f)) := by
  refine (W.load_rough hi h).recolor_point fun z hz => ?_
  obtain ⟨v,hv,d⟩ := W.displacement hi hz
  exact h.short (y := fun j => W.Y i j z) (hv.trans hw)
    fun j => by ugrow [d j,hw,S.cap,S.blur]

/-! ## Rolling -/

/-- Displacement in the probe which is infinitesimal, and which
implements (to leading order) a displacement along an averaging
segment. -/
structure Roll (W : Probe S) (i : Fin 3) (l : Hy ℝ) (v ξ : Hy X) : Prop where
  short : l ≲[B] ε ^ (0.99 : ℝ)
  bound : ‖v‖ ≲[B] 1
  small : ‖ξ‖ ≺[B] 1
  change : ‖W.stretch ξ‖ ≲[B] l
  disp : Ev (S.linearize i (W.stretch ξ) = l • v)

def tilt (ξ : X) : Param := (0,ξ)

def ride (ξ : X) (z : Domain) (t : ℝ) : Domain :=
  (z.1 + t • (0,ξ), z.2)

lemma ride_cont (ξ : X) (z : Domain) : Continuous (ride ξ z) :=
  (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const

lemma shift_Y [UIdx] (i : Fin 3) (j : Ω) (z : Domain) (t : ℝ) (ξ : X) :
    W.Y i j (ride ξ z t) =
      S.s.Y i (W.q j z) (W.y j z + t • W.stretch ξ) := by
  simp only [Y,read,ride,q,y,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,map_add,map_smul,add_assoc]

namespace Roll

variable {W} {i : Fin 3} {l : Hy ℝ} {v ξ : Hy X} (r : W.Roll i l v ξ)
  {z : Hy Domain} {t : Hy ℝ}
include r

lemma reach : l ≲[B] S.R.r :=
  r.short.trans (show _ ≲[B] ε ^ (0.1 : ℝ) by ugrow [S.pos,S.small])

lemma tilt_small : ‖tilt ξ‖ ≺[B] 1 := by
  simpa [tilt,Prod.norm_def] using r.small

lemma trace (hz : ‖z‖ ≲[B] 1) (ht : t ≲[B] 1) :
    ‖ride ξ z t‖ ≲[B] 1 := by
  change ‖(z.1 + t • tilt ξ,z.2)‖ ≲[B] 1
  vgrow [hz,ht,r.tilt_small]

lemma path {y : Hy X} (hy : S.R.Close y q₀.1) (ht : t ≲[B] 1) :
    S.R.Close (y + (t*l) • v) q₀.1 :=
  (Rad.Close.add (by vgrow [r.reach,r.bound,ht])).trans hy

variable (hi : S.Active i) {c : Hue} {f : Hy Met} (h : S.Signal c a f)

include hi in
lemma gap (j : Hy Ω) (hz : ‖z‖ ≲[B] 1) (ht : t ≲[B] 1) :
    ‖W.Y i j (ride ξ z t) - (W.Y i j z + (t*l) • v)‖ ≺[B] ε := by
  have d : ‖t • W.stretch ξ‖ ≲[B] l := by vgrow [r.change,ht]
  have g := S.Y_gap hi (W.close j hz) (d.trans r.reach)
  have e : Ev (W.Y i j (ride ξ z t) - (W.Y i j z + (t*l) • v) =
      S.s.Y i (W.q j z) (W.y j z + t • W.stretch ξ) -
        (S.s.Y i (W.q j z) (W.y j z) + S.linearize i (t • W.stretch ξ))) := by
    filter_upwards [r.disp] with _ e
    rw [shift_Y,map_smul,e,mul_smul]
    rfl
  vgrow [e,g,d,r.short,S.blur]

open MeasureTheory

include h

lemma average_bound {y : Hy X} (hy : S.R.Close y q₀.1) :
    ‖average f y v l‖ ≲[B] a := by
  simp only [average, ← band_interval]
  exact integral_bound band_compact.measure_lt_top (fun t => f (y + (t*l) • v))
    fun _ ht => h.val (r.path hy (band_bound ht))

include hi

lemma rolling_error (j : Hy Ω) (hz : ‖z‖ ≲[B] 1) :
    ‖(∫ t in band, f (W.Y i j (ride ξ z t))) -
      average f (W.Y i j z) v l‖ ≺₀[B] a := by
  let y : Hy X := W.Y i j z
  have hy : S.R.Close y q₀.1 := S.reached hi (W.close j hz)
  let F₁ : Hy (ℝ → M) := fun t => f (W.Y i j (ride ξ z t))
  let F₂ : Hy (ℝ → M) := fun t => f (y + (t*l) • v)
  have g₁ : Ev (IntegrableOn F₁ band) := by
    refine integrable_ev _ band_compact F₁ fun t ht => ?_
    filter_upwards [(W.load_rough hi h).nice.cd j (r.trace hz (band_bound ht))]
      with _ g
    exact g.continuousAt.comp (ride_cont ξ z).continuousAt
  have g₂ : Ev (IntegrableOn F₂ band) := by
    refine integrable_ev _ band_compact F₂ fun t ht => ?_
    filter_upwards [h.diff (r.path hy (band_bound ht))] with _ g
    exact g.continuousAt.comp (f := fun t => y + (t*l) • v) (by fun_prop)
  have d : ‖∫ t in band, (F₁ t - F₂ t)‖ ≺₀[B] a :=
    integral_little band_compact.measure_lt_top (fun t => F₁ t - F₂ t) fun t ht =>
      .inr (h.replace (r.path hy (band_bound ht)) (r.gap hi j hz (band_bound ht)))
  have e : Ev ((∫ t in band, F₁ t) - ∫ t in band, F₂ t = ∫ t in band, (F₁ t - F₂ t)) :=
    (g₁.and g₂).mono fun ⟨a,b⟩ => (integral_sub a b).symm
  simp only [average, ← band_interval]
  change ‖(∫ t in band, F₁ t) - ∫ t in band, F₂ t‖ ≺₀[B] a
  vgrow [d,e]

lemma upgrade {c' : Hue}
    (hc : ∀ z : Hy Domain, ‖z‖ ≲[B] 1 →
      Color P c' a (fun j => average f (W.Y i j z) v l)) :
    Negative P (k+23) 0 c' a (W.read (S.s.load i f)) := by
  refine (W.load_rough hi h).roll (.inr r.tilt_small) fun x y hx hy => ?_
  have hz : ‖(x,y)‖ ≲[B] 1 := by vgrow [hx,hy]
  change Color P c' a (fun j => ∫ t in band, f (W.Y i j (ride ξ (x,y) t)))
  exact (hc (x,y) hz).near fun j => r.rolling_error hi h j hz

end Roll

lemma axial {i : Fin 3} (hi : S.Active i) (hw : η ≺[B] W.b) :
    ∃ v ξ : Hy X, Ev (‖v‖ = 1) ∧ W.Roll i η v ξ := by
  let u := Flat.axis Flat.u
  let y : Hy X := S.linearize i u
  have n : ‖y‖ ≐[B] 1 := S.axis_size hi
  let ξ : Hy X := (η * ‖y‖⁻¹ / W.b) • u
  have e : Ev (W.stretch ξ = (η * ‖y‖⁻¹) • u) := by
    filter_upwards [W.b_pos] with _ b
    have t : W.thick Flat.u = W.b := by
      simp only [Window.thick,ite_eq_right (by decide : Flat.u ≠ Flat.v)]
    dsimp only [ξ,u]
    rw [map_smul,stretch_axis,t,← mul_smul, div_mul_cancel₀ _ b.ne']
  refine ⟨‖y‖⁻¹ • y,ξ,?_,S.cap, by vgrow [n], ?_, ?_, ?_⟩
  · filter_upwards [norm_span n] with _ hy
    simp [norm_smul,hy]
  · unfold ξ; vgrow [n,hw]
  · vgrow [n,e]
  · filter_upwards [e] with _ e
    rw [e,map_smul,mul_smul]

lemma load {i : Fin 3} (hi : S.Active i) {c : Hue} {f : Hy Met}
    (h : S.Signal c a f) :
    Negative P (k+23) 0 c a (W.read (S.s.load i f)) := by
  by_cases hw : W.b ≲[B] η
  · exact W.load_short hi h hw
  obtain ⟨v,ξ,n,r⟩ := W.axial hi (by ugrow [hw])
  refine r.upgrade hi h fun z hz => ?_
  have d (j : Hy Ω) : S.R.Close (W.Y i j z) q₀.1 :=
    S.reached hi (W.close j hz)
  refine (Color.of_steady (fun j => r.average_bound h (d j)) ?_).relax h.hue
  intro j j'
  refine .inr (h.tests.long j j' _ _ _ (d j).bound (d j').bound ?_ n)
  apply Ev.of_forall
  intro _ e
  simp only [Y,read,y,q,phase,e]

/-! ### Extra averaging in the grazing case -/

lemma any_roll {i : Fin 3} (hi : S.Active i) {v : Hy X} (hv : ‖v‖ ≲[B] 1)
    {l : Hy ℝ} (hl : l ≲[B] ε ^ (0.99 : ℝ)) (hd : l ≺[B] W.d) :
    ∃ ξ : Hy X, W.Roll i l v ξ := by
  obtain ⟨z,hz,h⟩ := S.find_direction hi hv
  let ξ : Hy X := fun j => (W.thick j)⁻¹ * (l * z j)
  have hx : Reg P 0 steady (l/W.d) (fun _ (_ : X) => ξ) := by
    refine .pi fun j => .const ?_
    dsimp only [ξ]
    have e : Ev (‖z j‖ ≤ ‖z‖) := .of_forall (norm_le_pi_norm z j)
    have h' : z j ≲[B] 1 := by vgrow [hz,e]
    vgrow [h',W.thick_min j,W.d_pos]
  have hn : Ev (∀ j, W.thick j ≠ 0) :=
    Filter.eventually_all.mpr fun j => (W.thick_pos j).mono fun h => h.ne'
  have e : Ev (W.stretch ξ = l • z) := by
    filter_upwards [hn] with _ n
    funext j
    rw [stretch_coord]
    exact mul_inv_cancel_left₀ (n j) _
  refine ⟨ξ,hl,hv,?_,by vgrow [e,hz],?_⟩
  · have hval := hx.val default (x := 0) (.const _)
    ugrow [hval,hd]
  · filter_upwards [e,h] with _ e h
    rw [e,map_smul,h]

lemma load_grazing {i : Fin 3} (hi : S.Active i)
    (g : S.Enhanced) (hd : ε ≺[B] W.d) :
    Negative P (k+23) 0 tiny (A*τ^2/ε) (W.read (S.s.load i S.s.T)) := by
  obtain ⟨v,hv,h⟩ := g.grazing.avg
  let l : Hy ℝ := ε ^ (0.99 : ℝ) * W.d ^ (0.01 : ℝ)
  have p : Ev (0 < l) := by unfold l; ugrow [S.pos,W.d_pos]
  have s : ε ≺[B] l := by unfold l; ugrow [hd,S.pos,W.d_pos]
  have t : l ≺[B] W.d := by unfold l; ugrow [hd,S.pos,W.d_pos]
  have u : l ≲[B] ε ^ (0.99 : ℝ) := by unfold l; ugrow [W.d_small,W.d_pos]
  obtain ⟨ξ,r⟩ := W.any_roll hi hv u t
  refine r.upgrade hi S.src fun z hz => .of_little fun j => ?_
  have d : ‖average S.s.T (W.Y i j z) v l‖ ≺[B] 1 :=
    h l p s u _ (S.within (S.reached hi (W.close j hz)))
  ugrow [d,g.T_weight]

/-! ## Calculus with a filtration

A loss index r means distributional loss r at any order n, up to
n + r ≤ k+23. Having chosen sufficient spare derivatives, we won't
need further order accounting for intermediate operations.

We work with fields in the chart, testing on the readout of the
probe. Ordinary y-derivatives in the chart act freely, raising loss
and costing an inverse thickness.
-/

/-! ### Derivative transfer

Even without assuming joint differentiability on the input field f,
the readout regularity suffices. Here we use the vertical right inverse
of the probe maps.
-/

def thin : Hy (X →L[ℝ] X) :=
  ContinuousLinearMap.pi fun j => (W.thick j)⁻¹ • ContinuousLinearMap.proj j

lemma thick_live : Ev (∀ l, W.thick l ≠ 0) :=
  Filter.eventually_all.mpr fun l => (W.thick_pos l).mono fun h => h.ne'

section

variable [UIdx] {j : Ω} {z : Domain} {f : Hy (Q → X → F)}

lemma thin_stretch (h : ∀ l, W.thick l ≠ 0) (v : X) :
    W.thin (W.stretch v) = v :=
  funext fun l => inv_mul_cancel_left₀ (h l) (v l)

lemma stretch_thin (h : ∀ l, W.thick l ≠ 0) (v : X) :
    W.stretch (W.thin v) = v :=
  funext fun l => mul_inv_cancel_left₀ (h l) (v l)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma right_inverse (h : ∀ l, W.thick l ≠ 0) :
    (fun v => f (W.q j z) (W.y j z + v)) =
      fun v => W.read f j (z + ((0,W.thin v),0)) := by
  simp only [read, q, y, Prod.fst_add, Prod.snd_add, add_zero, map_add, W.stretch_thin h,
    add_assoc]

lemma read_cd {n : ℕ} (h : ∀ l, W.thick l ≠ 0)
    (hf : ContDiffAt ℝ n (W.read f j) z) :
    ContDiffAt ℝ n (f (W.q j z)) (W.y j z) := by
  rw [← boost_cd (r := 1) one_ne_zero]
  unfold boost
  simp only [one_smul]
  rw [W.right_inverse h]
  refine ContDiffAt.comp (f := fun v => z + ((0,W.thin v),0)) (g := W.read f j)
    0 ?_ (by fun_prop)
  rwa [map_zero,show z + ((0,0),0) = z from add_zero z]

lemma read_pd (h : ∀ l, W.thick l ≠ 0) (hf : DifferentiableAt ℝ (W.read f j) z) (l : I) :
    (W.thick l)⁻¹ • fderiv ℝ (W.read f j) z ((0,Flat.axis l),0) =
      W.read (fun q => pd l (f q)) j z := by
  let L : X →L[ℝ] Domain := ((0 : X →L[ℝ] Q).prod W.thin).prod 0
  have t : DifferentiableAt ℝ (fun y => W.read f j (z + y)) (L 0) := by
    rwa [map_zero,differentiableAt_comp_add_left,add_zero]
  have e := congrArg (fun g => fderiv ℝ g 0 (W.stretch (Flat.axis l)))
    (W.right_inverse (f := f) (j := j) (z := z) h)
  change _ = fderiv ℝ ((fun y => W.read f j (z+y)) ∘ L) 0 _ at e
  have lt : L (W.stretch (Flat.axis l)) = ((0,Flat.axis l),0) :=
    Prod.ext (Prod.ext rfl (W.thin_stretch h _)) rfl
  rw [fderiv_comp_add_left,fderiv_comp _ t L.differentiableAt, L.fderiv,
    ContinuousLinearMap.comp_apply, lt, map_zero,fderiv_comp_add_left,add_zero,add_zero,
    stretch_axis,map_smul] at e
  rw [← e,inv_smul_smul₀ (h l)]
  rfl

end

/-- Filtered estimate on a joint field. -/
structure Fil (r : ℕ) (c : Hue) (a : Hy ℝ) (f : Hy (Q → X → F)) : Prop where
  neg_test : ∀ {n}, n+r ≤ k+23 → Negative P n r c a (W.read f)

variable {W} {r s : ℕ} {c c' : Hue} {b : Hy ℝ} {f g : Hy (Q → X → F)}

namespace Fil

lemma loss (h : W.Fil r c a f) (hr : r ≤ s) : W.Fil s c a f :=
  ⟨fun _hn => (h.neg_test (by omega)).loss hr⟩

lemma relax (h : W.Fil r c a f) (hc : c ≤ c') : W.Fil r c' a f :=
  ⟨fun hn => (h.neg_test hn).relax hc⟩

lemma mono (h : W.Fil r c a f) (hb : a ≲[B] b) : W.Fil r c b f :=
  ⟨fun hn => (h.neg_test hn).mono hb⟩

lemma small (h : W.Fil r c a f) (hb : a ≺₀[B] b) : W.Fil r c' b f :=
  ⟨fun hn => (h.neg_test hn).small hb⟩

lemma recolor_point (h : W.Fil r c a f)
    (hc : ∀ z : Hy Domain, ‖z‖ ≲[B] 1 → Color P c' a (fun j => W.read f j z)) :
    W.Fil r c' a f :=
  ⟨fun hn => (h.neg_test hn).recolor_point hc⟩

lemma active (h : r ≤ k+23 → W.Fil r c a f) : W.Fil r c a f :=
  ⟨fun hn => (h (by omega)).neg_test hn⟩

lemma congr_probe (h : W.Fil r c a f)
    (he : ∀ (j : Hy Ω) (z : Hy Domain), ‖z‖ ≲[B] 1 →
      Ev (f (W.q j z) (W.y j z) = g (W.q j z) (W.y j z))) :
    W.Fil r c a g :=
  ⟨fun hn => (h.neg_test hn).congr he⟩

lemma congr (h : W.Fil r c a f)
    (he : ∀ (q : Hy Q) (y : Hy X), S.R.Close (q,y) S.base → Ev (f q y = g q y)) :
    W.Fil r c a g :=
  h.congr_probe fun j _ hz => he _ _ (W.close j hz)

lemma cd (h : W.Fil r c a f) (hn : n+r ≤ k+23)
    (j : Hy Ω) {z : Hy Domain} (hz : ‖z‖ ≲[B] 1) :
    Ev (ContDiffAt ℝ n (f (W.q j z)) (W.y j z)) :=
  (W.thick_live.and ((h.neg_test hn).nice.cd j hz)).mono
    fun ⟨l,g⟩ => W.read_cd l g

lemma diff (h : W.Fil r c a f) (hn : 1+r ≤ k+23)
    (j : Hy Ω) {z : Hy Domain} (hz : ‖z‖ ≲[B] 1) :
    Ev (DifferentiableAt ℝ (f (W.q j z)) (W.y j z)) :=
  (h.cd hn j hz).mono fun h => h.differentiableAt (by decide)

lemma zero : W.Fil r c a (fun _ _ => (0 : F)) :=
  ⟨fun _ => Negative.zero⟩

lemma neg (h : W.Fil r c a f) : W.Fil r c a (fun q y => -f q y) :=
  ⟨fun hn => (h.neg_test hn).neg⟩

lemma add (h : W.Fil r c a f) (h' : W.Fil r c a g) :
    W.Fil r c a (fun q y => f q y + g q y) :=
  ⟨fun hn => (h.neg_test hn).add (h'.neg_test hn)⟩

lemma sub (h : W.Fil r c a f) (h' : W.Fil r c a g) :
    W.Fil r c a (fun q y => f q y - g q y) :=
  ⟨fun hn => (h.neg_test hn).sub (h'.neg_test hn)⟩

lemma sum {ι : Type} (s : Finset ι) (f : Hy (ι → Q → X → F))
    (h : ∀ i ∈ s, W.Fil r c a (f i)) :
    W.Fil r c a (fun q y => ∑ i ∈ s, f i q y) :=
  ⟨fun hn => Negative.sum s (fun i j z => f i (W.q j z) (W.y j z))
    (fun i hi => (h i hi).neg_test hn)⟩

lemma smul (h : W.Fil r c a f) {g : Hy (Q → X → ℝ)}
    (hg : Reg P (k+24) steady b (W.read g)) :
    W.Fil r c (b*a) (fun q y => g q y • f q y) :=
  ⟨fun hn => (h.neg_test hn).smul (hg.cut (by omega))⟩

lemma pd (h : W.Fil r c a f) (l : I) :
    W.Fil (r+1) c (a/W.thick l) (fun q => pd l (f q)) where
  neg_test {n} hn := by
    have g := h.neg_test (n := n+1) (by omega)
    refine ((g.dir (0,Flat.axis l)).scale (W.thick l)⁻¹ (by ugrow [])).congr fun j z hz => ?_
    filter_upwards [W.thick_live,g.nice.diff (by omega) j hz] with _ t d
      using W.read_pd t d l

lemma pd_d (h : W.Fil r c a f) (l : I) :
    W.Fil (r+1) c (a/W.d) (fun q => SmoothBranching.pd l (f q)) :=
  (h.pd l).mono (by ugrow [W.thick_min l,W.d_pos])

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma map (L : F →L[ℝ] G) (h : W.Fil r c a f) :
    W.Fil r c a (fun q y => L (f q y)) :=
  ⟨fun hn => (h.neg_test hn).map L⟩

lemma bilin (L : E →L[ℝ] F →L[ℝ] G)
    (h : W.Fil r c a f) {g : Hy (Q → X → E)}
    (hg : Reg P (k+24) steady b (W.read g)) :
    W.Fil r c (b*a) (fun q y => L (g q y) (f q y)) :=
  ⟨fun hn => (h.neg_test hn).bilin L (hg.cut (by omega))⟩

lemma left (L : E →L[ℝ] F →L[ℝ] G)
    (h : W.Fil r c a f) {g : Hy (Q → X → E)}
    (hg : Reg P (k+24) steady 1 (W.read g)) :
    W.Fil r c a (fun q y => L (g q y) (f q y)) :=
  (h.bilin L hg).mono (by ugrow [])

lemma pi {ι : Type} [Fintype ι] {f : Hy (Q → X → ι → F)}
    (h : ∀ i, W.Fil r c a (fun q y => f q y i)) :
    W.Fil r c a f :=
  ⟨fun hn => Negative.pi fun i => (h i).neg_test hn⟩

lemma jac (h : W.Fil r c a f) :
    W.Fil (r+1) c (a/W.d) (fun q => Flat.jac id (f q)) :=
  .pi fun l => h.pd_d l

lemma screen (h : W.Fil r c a f) :
    W.Fil (r+1) c (a/W.b) (fun q => Flat.jac Flat.screen (f q)) := by
  apply pi
  intro l
  have e : Flat.screen l ≠ Flat.v := by cases l <;> decide
  have d := h.pd (Flat.screen l)
  simp only [Window.thick,ite_eq_right e] at d
  exact d

end Fil

/-! ## Extra condition for grazing

A layer is a filtered field whose transverse derivative improves
to tiny, at the comparable scales, when enhancement is active.
This tracks the only tricky enhancement case.
-/

def Tight (W : Probe S) : Prop := S.Enhanced ∧ W.b ≲[B] ε

lemma Tight.d_same (h : W.Tight) : W.d ≐[B] ε :=
  ⟨W.db.trans h.2, W.lo⟩

structure Layer (W : Probe S) (r : ℕ) (c : Hue) (a : Hy ℝ) (f : Hy (Q → X → F)) : Prop where
  base : W.Fil r c a f
  sharp (tight : W.Tight) (l : I) (hl : l ≠ Flat.v) :
    W.Fil (r+1) tiny (a/W.d) (fun q => pd l (f q))

namespace Layer

lemma loss (h : W.Layer r c a f) (hr : r ≤ s) : W.Layer s c a f :=
  ⟨h.base.loss hr, fun t l hl => (h.sharp t l hl).loss (by omega)⟩

lemma relax (h : W.Layer r c a f) (hc : c ≤ c') : W.Layer r c' a f :=
  ⟨h.base.relax hc,h.sharp⟩

lemma mono (h : W.Layer r c a f) (ha : a ≲[B] b) : W.Layer r c b f :=
  ⟨h.base.mono ha, fun t l hl => (h.sharp t l hl).mono (by ugrow [ha])⟩

lemma of_tiny (h : W.Fil r c a f) (ht : W.Tight → W.Fil r tiny a f) :
    W.Layer r c a f :=
  ⟨h, fun t l _ => (ht t).pd_d l⟩

lemma zero : W.Layer r c a (fun _ _ => (0 : F)) :=
  of_tiny .zero (fun _ => .zero)

lemma add (hf : W.Layer r c a f) (hg : W.Layer r c a g) :
    W.Layer r c a (fun q y => f q y + g q y) where
  base := hf.base.add hg.base
  sharp t l hl := .active fun _ =>
    ((hf.sharp t l hl).add (hg.sharp t l hl)).congr_probe fun j _ hz =>
      ((hf.base.diff (by omega) j hz).and (hg.base.diff (by omega) j hz)).mono
        fun ⟨a,b⟩ => (pd_add a b).symm

lemma congr (h : W.Layer r c a f)
    (he : ∀ (q : Hy Q) (y : Hy X), S.R.Close (q,y) S.base → Ev (f q y = g q y)) :
    W.Layer r c a g := by
  have d (c : Hue) : W.Fil r c a (fun q y => g q y - f q y) :=
    Fil.zero.congr fun q y h => (he q y h).mono fun e => by rw [e,sub_self]
  simpa only [sub_add_cancel] using (of_tiny (d c) (fun _ => d tiny)).add h

lemma sum {ι : Type} (s : Finset ι) (f : Hy (ι → Q → X → F))
    (h : ∀ i ∈ s, W.Layer r c a (f i)) :
    W.Layer r c a (fun q y => ∑ i ∈ s, f i q y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma bilin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (h : W.Layer r c a f) {g : Hy (Q → X → E)}
    (hg : Reg P (k+24) steady b (W.read g))
    (hd : ∀ l ≠ Flat.v, ∃ u : Hy ℝ, u ≺₀[B] b/W.d ∧
      Reg P (k+24) steady u (W.read fun q => pd l (g q))) :
    W.Layer r c (b*a) (fun q y => L (g q y) (f q y)) where
  base := h.base.bilin L hg
  sharp t l hl := by
    apply Fil.active
    intro _
    obtain ⟨u,hu,d⟩ := hd l hl
    have h₁ := ((h.base.bilin L d).loss (show r ≤ r+1 by omega)).small (c' := tiny)
      (b := b*a/W.d) (by ugrow [hu])
    have h₂ := ((h.sharp t l hl).bilin L hg).mono (b := b*a/W.d) (by ugrow [])
    refine (h₁.add h₂).congr_probe fun j z hz => ?_
    filter_upwards [W.thick_live,hg.cd j hz,h.base.diff (by omega) j hz] with _ l g f
    exact (pd_bilinear L ((W.read_cd l g).differentiableAt (by simp)) f).symm

lemma slow [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (h : W.Layer r c a f) {g : Hy (Q → X → E)} {m : ℕ}
    (hg : Slow S.R (m+1) 1 (uncurry g) S.base) (hm : k+24 ≤ m) :
    W.Layer r c a (fun q y => L (g q y) (f q y)) :=
  (h.bilin L (W.read_reg hg (by omega)) fun l _ =>
    ⟨1, by ugrow [W.d_small,W.d_pos], W.read_reg (hg.pd l) hm⟩).mono (by ugrow [])

lemma feed [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : W.Layer r c a f) {g : Hy (Q → X → F →L[ℝ] G)} {m : ℕ}
    (hg : Slow S.R (m+1) 1 (uncurry g) S.base) (hm : k+24 ≤ m) :
    W.Layer r c a (fun q y => g q y (f q y)) :=
  h.slow (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hg hm

lemma enhanced (h : W.Layer r c a f) (g : S.Enhanced) (hd : W.d ≲[B] ε)
    (l : I) (hl : l ≠ Flat.v) :
    W.Fil (r+1) tiny (a/W.d) (fun q => pd l (f q)) := by
  by_cases hb : W.b ≲[B] ε
  · exact h.sharp ⟨g,hb⟩ l hl
  refine (h.base.pd l).small ?_
  simp only [Window.thick,ite_eq_right hl]
  ugrow [hd,hb,W.d_pos]

lemma pd (h : W.Layer r c a f) (j : I) :
    W.Layer (r+1) c (a/W.thick j) (fun q => pd j (f q)) where
  base := h.base.pd j
  sharp t l hl := by
    apply Fil.active
    intro _
    refine (((h.sharp t l hl).pd j).mono (by ugrow [])).congr_probe fun i z hz => ?_
    exact (h.base.cd (n := 2) (by omega) i hz).mono fun c => pd_comm c _ _

end Layer

/-! ## First layers -/

variable (W)
variable {i : Fin 3} (hi : S.Active i)
include hi

lemma load_h :
    W.Layer 0 linear (A*ε) (S.s.load i S.s.h) := by
  have h : W.Fil 0 linear (A*ε) (S.s.load i S.s.h) :=
    ⟨fun _ => (W.load hi S.osc).cut (by omega)⟩
  refine ⟨h, fun t l hl => (h.pd_d l).recolor_point fun z hz => .of_little fun j => ?_⟩
  have d := (S.load_small hi t.1 hl (W.close j hz)).1
  unfold read
  ugrow [d,t.1.h_weight,t.d_same,S.pos]

lemma load_T :
    W.Layer 0 weak (A*τ^2/ε) (S.s.load i S.s.T) := by
  have h : W.Fil 0 weak (A*τ^2/ε) (S.s.load i S.s.T) :=
    ⟨fun _ => (W.load hi S.src).cut (by omega)⟩
  refine ⟨h, fun t l hl => (h.pd_d l).recolor_point fun z hz => .of_little fun j => ?_⟩
  have d := (S.load_small hi t.1 hl (W.close j hz)).2
  unfold read
  ugrow [d,t.1.T_weight,t.d_same,S.pos]

lemma H : W.Layer 0 linear (A*ε) (S.s.H i) :=
  (W.load_h hi).feed (S.coat hi) (by omega)

lemma Z_a (l : I) :
    Reg P (k+24) steady (W.thick l)
      (W.read fun q y => S.s.Z i q y l) :=
  W.Z_row hi l

lemma Z_a_v {l : I} (hl : l ≠ Flat.v) :
    Reg P (k+24) steady W.b (W.read fun q => pd l (fun y => S.s.Z i q y Flat.v)) := by
  let L : X →L[ℝ] ℝ := ContinuousLinearMap.proj Flat.v
  have h : Slow S.R (k+30) 1 (uncurry fun q y => L (S.s.Z i q y)) S.base :=
    (S.Z hi).map L
  refine W.vanishes (h.pd l) (by omega) fun q hq => ?_
  filter_upwards [(S.Z hi).joint (hq.prod .rfl) (m := 1) (by omega),
    S.Z_trans hi hq hl] with _ g e
  exact (pd_clm_comp L (g.freeze.differentiableAt (by decide))).trans e

lemma advect_part (l : I) :
    W.Layer 1 linear (A*ε)
      (fun q y => S.s.Z i q y l • pd l (S.s.load i S.s.h q) y) := by
  have h := W.load_h hi
  have c := W.Z_a hi l
  have cancel : W.thick l * (A*ε/W.thick l) ≲[B] A*ε := by ugrow []
  by_cases hl : l = Flat.v
  · subst l
    refine ((h.pd _).bilin (ContinuousLinearMap.lsmul ℝ ℝ) c ?_).mono cancel
    intro j hj
    refine ⟨W.b,?_,W.Z_a_v hi hj⟩
    simp only [Window.thick,ite_true]
    ugrow [W.b_small,W.d_pos]
  · refine Layer.of_tiny (((h.pd l).base.smul c).mono cancel) fun t => ?_
    refine ((h.sharp t l hl).smul c).mono ?_
    ugrow [W.thick_max l,t.2,W.lo,W.d_pos]

lemma advect :
    W.Layer 1 linear (A*ε)
      (fun q y => fderiv ℝ (S.s.load i S.s.h q) y (S.s.Z i q y)) :=
  (Layer.sum Finset.univ (fun l q y => S.s.Z i q y l • pd l (S.s.load i S.s.h q) y)
    (fun l _ => W.advect_part hi l)).congr fun _ _ _ => .of_forall (deriv_sum ..).symm

lemma drift_H :
    W.Layer 1 linear (A*ε) (Flat.drift S.s.d (S.s.H i)) := by
  have a := (W.load_h hi).feed (S.drift_coat hi) (by omega)
  have b := (W.advect hi).feed (S.coat hi) (by omega)
  refine ((a.loss (by omega)).add b).congr fun _ _ h => ?_
  filter_upwards [S.drift_H hi h] with _ e using e.symm

end Probe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
