module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Response
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.FlatProof

/-!
# Quadratic flat gauges

An inversion-even, stationary flat vacuum perturbation with homogeneous
quadratic coefficients is determined up to gauge by its time-time component,
which is harmonic. Here we prove these facts and give the vector field for
the gauge change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Screen AxK
open Screen.SS hiding D Y
open scoped Matrix

open Cal EE

variable [Zoom]

local notation "I3" => Fin 3

inductive Quad : (F4) → Prop
  | pair (a b : I3) : Quad (fun x => ksp x a * ksp x b)
  | add {f g} : Quad f → Quad g → Quad (fun x => f x + g x)
  | mul {f} : Quad f → ∀ c : K, Quad (fun x => f x * c)

def bean (i : I3) : X4 := Pi.single i.succ 1
def part (f : F4) (i j : I3) : K :=
  2⁻¹ * (f (bean i + bean j) - f (bean i) - f (bean j))

lemma part_symm (f : F4) (i j : I3) : part f i j = part f j i := by
  unfold part; rw [add_comm, sub_right_comm]

lemma part_pair (a b i j : I3) :
    part (fun x => ksp x a * ksp x b) i j =
      2⁻¹ * ((if a = i then (1:K) else 0) * (if b = j then 1 else 0) +
        (if b = i then (1:K) else 0) * (if a = j then 1 else 0)) := by
  simp only [part, bean, ksp_apply, Pi.add_apply, Pi.single_apply, Fin.succ_inj]
  ring

lemma part_add (f g : F4) (i j : I3) :
    part (fun x => f x + g x) i j = part f i j + part g i j := by
  unfold part; ring

lemma part_mul (f : F4) (c : K) (i j : I3) :
    part (fun x => f x * c) i j = part f i j * c := by
  unfold part; ring

namespace Quad

variable {f g : F4}

lemma zero : Quad (fun _ => 0) := by simpa using (pair 0 0).mul 0

lemma neg (hf : Quad f) : Quad (fun x => -f x) := by simpa using hf.mul (-1)

lemma left (hf : Quad f) (c : K) : Quad (fun x => c * f x) := by
  simp only [mul_comm c]; exact hf.mul c

lemma sub (hf : Quad f) (hg : Quad g) : Quad (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma sum {α : Type} {F : X4 → α → K} {s : Finset α}
    (h : ∀ i, Quad (fun x => F x i)) : Quad (fun x => ∑ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a s h' ih => simp only [Finset.sum_insert h']; exact (h a).add ih

lemma repr (hf : Quad f) (x : X4) :
    f x = ∑ a, ∑ b, ksp x a * ksp x b * part f a b := by
  induction hf with
  | pair i j =>
    simp only [part_pair, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  | add _ _ h k => beta_reduce; rw [h, k]; simp only [part_add, mul_add, Finset.sum_add_distrib]
  | mul _ c h => beta_reduce; rw [h]; simp only [part_mul, Finset.sum_mul, mul_assoc]

lemma hom (hf : Quad f) {x y : X4} {c : K}
    (h : ksp y = c • ksp x) : f y = c^2 * f x := by
  induction hf with
  | pair => beta_reduce; rw [h]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  | add _ _ i j => beta_reduce; rw [i, j, mul_add]
  | mul _ _ i => beta_reduce; rw [i, mul_assoc]

lemma sta (hf : Quad f) (x : X4) : StationaryAt f x := by
  intro t
  simpa using hf.hom (x := x) (y := shiftT t x) (c := 1) (by simp [shiftT])

variable [Cal.ZoomTheory]

lemma smooth (hf : Quad f) (x : X4) : nice f x := by
  induction hf with
  | pair => exact (nice_proj _).mul (nice_proj _)
  | add _ _ i j => exact i.add j
  | mul _ _ i => exact i.mul (nice_const _)

lemma D_right {x : X4} (hf : nice f x) (c : K) (a : I4) :
    D a (fun y => f y * c) x = D a f x * c := by
  rw [D_mul hf (nice_const _), D_const, mul_zero, add_zero]

lemma dd (hf : Quad f) (x : X4) (i j : I3) :
    D i.succ (D j.succ f) x = 2 * part f i j := by
  induction hf with
  | pair a b =>
    rw [part_pair]
    have e := funext (fun (y : X4) => D_mul (nice_proj (x := y) a.succ) (nice_proj b.succ) j.succ)
    simp only [D_proj] at e
    simp only [ksp_apply]
    rw [e, D_add ((nice_const _).mul (nice_proj _)) ((nice_proj _).mul (nice_const _)),
      D_const_mul _ (nice_proj _), D_right (nice_proj _), D_proj, D_proj]
    simp only [Fin.succ_inj, @eq_comm _ i, @eq_comm _ j]
    ring
  | add hf hg u v =>
    rw [funext (fun y => D_add (hf.smooth y) (hg.smooth y) j.succ),
      D_add ((hf.smooth _).diff _) ((hg.smooth _).diff _), u, v, part_add, mul_add]
  | mul hf c u =>
    rw [funext (fun y => D_right (hf.smooth y) c j.succ),
      D_right ((hf.smooth _).diff _), u, part_mul, mul_assoc]

end Quad

/-- In three dimensions the Ricci contraction detects curvature. -/
lemma ric_detects (R : I3 → I3 → I3 → I3 → K)
    (first : ∀ i j k l, R i j k l = -R j i k l)
    (last : ∀ i j k l, R i j k l = -R i j l k)
    (trace : ∀ i j, ∑ a, R a i a j = 0)
    (i j k l : I3) : R i j k l = 0 := by
  have z i k l : R i i k l = 0 := by linear_combination first i i k l /2
  have w i j k : R i j k k = 0 := by linear_combination last i j k k /2
  have sym i j : R i j i j = R j i j i := by rw [first, last, neg_neg]
  have m (i j k) (a : i ≠ j) (b : k ≠ i) (c : k ≠ j) :
      R i j i j = 0 ∧ R i j i k = 0 := by
    have t : Finset.univ = ({k, i, j} : Finset I3) := by ext x; simp; omega
    have tr u v : R k u k v + (R i u i v + R j u j v) = 0 := by
      simpa [t, a, b, c] using trace u v
    constructor
    · linear_combination (tr i i + tr j j - tr k k + sym i j + sym i k + sym j k -
        z i i i - z j j j + z k k k) / 2
    · simpa only [w, z, add_zero, zero_add] using tr j k
  have n i j k : R i j i k = 0 := by
    obtain rfl|a := eq_or_ne i j
    · apply z
    obtain rfl|b := eq_or_ne k i
    · apply w
    obtain rfl|c := eq_or_ne k j
    · have : ∃ t : I3, t ≠ i ∧ t ≠ k := by
        revert i k; decide
      obtain ⟨t, p, q⟩ := this; exact (m i k t a p q).1
    · exact (m i j k a b c).2
  have cases' : i = j ∨ k = l ∨ i = k ∨ i = l ∨ j = k ∨ j = l := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl
  · apply z
  · apply w
  · apply n
  · rw [last, n, neg_zero]
  · rw [first, n, neg_zero]
  · rw [first, last, n, neg_neg]

def Quadrics (q : Ten) : Prop := ∀ i j, Quad (fun x => q x i j)

lemma part_pol (q : Ten) (i j : I4) (a b : I3) :
    part (fun x => q x i j) a b = polarize q a b i j := rfl

lemma polarize_symm (q : Ten) (a b : I3) :
    polarize q a b = polarize q b a := by
  ext i j; exact part_symm (fun x => q x i j) _ _

namespace Quadrics

variable [Cal.ZoomTheory] {q : Ten}

lemma smooth (h : Quadrics q) (x) : niceM q x :=
  fun i j => (h i j).smooth _

lemma dd (h : Quadrics q) (x) (a b : I3) (i j : I4) :
    Spot.ddm q x a.succ b.succ i j = 2 * polarize q a b i j :=
  (h i j).dd x a b

lemma dd_time (h : Quadrics q) (x) (k i j : I4) :
    Spot.ddm q x k 0 i j = 0 := by
  have e : D 0 (fun y => q y i j) = (fun _ => 0) := funext (fun y => D_zero ((h i j).sta y))
  rw [Spot.ddm_apply]; erw [e]; exact D_const _ _

lemma dd_time' (h : Quadrics q) (x) (k i j : I4) :
    Spot.ddm q x 0 k i j = 0 := by
  rw [Spot.ddm_comm (h.smooth x), h.dd_time]

lemma constant (h : Quadrics q) (x y : X4) :
    AFlat q x = AFlat q y := by
  rw [aFlat_eq, aFlat_eq]
  congr 1
  ext a b i j
  cases a using Fin.cases
  · rw [h.dd_time', h.dd_time']
  cases b using Fin.cases
  · rw [h.dd_time, h.dd_time]
  rw [h.dd, h.dd]

end Quadrics

structure VacuumPoly (q : Ten) : Prop where
  quad : Quadrics q
  symm : ∀ x, (q x).IsSymm
  even : ∀ x, EvenAt q x
  vacuum : ∀ x, AFlat q x = 0

namespace VacuumPoly

variable {q : Ten}

lemma mixed (h : VacuumPoly q) (x) (i : I3) : q x 0 i.succ = 0 := by
  have m := (h.quad 0 i.succ).hom (x := x) (y := parity x) (c := -1) (by simp [parity])
  rw [even_iff.mp (h.even x) 0 i.succ] at m
  simp only [signP, sgn_zero, sgn_succ] at m
  linear_combination - m / 2

lemma polar_symm (h : VacuumPoly q) (a b : I3) : (polarize q a b).IsSymm :=
  (((h.symm _).sub (h.symm _)).sub (h.symm _)).smul _

variable [Cal.ZoomTheory]

lemma ric (h : VacuumPoly q) (x) : hessianRic (Spot.ddm q x) = 0 := by
  rw [← eta_rev_rev (hessianRic _), ← hessianA_eq, ← aFlat_eq, h.vacuum]
  simp only [EE.rev, pair_zero, mul_zero, zero_smul, sub_zero]

lemma harmonic (h : VacuumPoly q) :
    ∑ i, polarize q i i 0 0 = 0 := by
  have e := hessianRic_apply (Spot.ddm q 0) 0 0
  rw [h.ric, Fin.sum_univ_succ] at e
  simp only [h.quad.dd_time, h.quad.dd_time', h.quad.dd, Matrix.zero_apply, sgn_succ,
    zero_add, sub_zero, mul_zero, one_mul, zero_sub, Finset.sum_neg_distrib, ← Finset.mul_sum] at e
  linear_combination e/2

omit [Cal.ZoomTheory] in
section

def c (q : Ten) (a b d i : I3) : K :=
  cubicCoeff (polarize q) a b d i.succ

lemma c_symm (h : VacuumPoly q) (a b d i : I3) : c q a b d i = c q b a d i := by
  simp only [c, cubicCoeff, ktx_succ]
  rw [add_comm, (h.polar_symm i d).apply a.succ b.succ]

lemma metric (h : VacuumPoly q) (a b d i : I3) :
    3 * c q a b d i + 3 * c q i b d a = polarize q b d a.succ i.succ := by
  simp only [c, cubicCoeff, ktx_succ]
  rw [(h.polar_symm a d).apply b.succ i.succ, (h.polar_symm i d).apply a.succ b.succ,
    (h.polar_symm b d).apply i.succ a.succ]
  ring

def bend (q : Ten) (k l u v : I3) : K :=
  12 * (c q l v u k - c q l u v k)

lemma bend_skew (h : VacuumPoly q) (k l u v : I3) :
    bend q k l u v = -bend q l k u v := by
  have e := h.metric l v u k
  rw [polarize_symm q v u] at e
  unfold bend
  linear_combination 4*e - 4*h.metric l u v k

end

lemma flat (h : VacuumPoly q) (htt : ∀ x, q x 0 0 = 0) (k l u v : I3) :
    bend q k l u v = 0 := by
  apply ric_detects _ h.bend_skew (by intros; unfold bend; ring)
  intro i j
  have z (a b : I3) : polarize q a b 0 0 = 0 := by
    rw [← part_pol]; simp [part, htt]
  have e := hessianRic_apply (Spot.ddm q 0) i.succ j.succ
  rw [h.ric, Fin.sum_univ_succ] at e
  simp only [h.quad.dd_time, h.quad.dd_time', h.quad.dd, Matrix.zero_apply, sgn_succ,
    z, zero_add, sub_zero, mul_zero, one_mul] at e
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) e.symm
  rw [bend, h.c_symm i a]
  simp only [c, cubicCoeff, ktx_succ]
  rw [polarize_symm q i a, polarize_symm q j a, polarize_symm q i j,
    (h.polar_symm a a).apply i.succ j.succ]
  ring

lemma exchange (h : VacuumPoly q) (htt : ∀ x, q x 0 0 = 0) (a b d i : I3) :
    c q a b d i = c q a d b i := by
  have e := h.flat htt i a d b
  unfold bend at e; linear_combination e/12

/-! ### Integrate to a cubic -/

def raise (f : I3 → F4) : F4 :=
  fun x => ∑ a, ksp x a * f a x

lemma smooth {f : I3 → F4} {x : X4} (hf : ∀ a, nice (f a) x) : nice (raise f) x :=
  nice_sum (f := fun y i => ksp y i * f i y) fun a => (nice_proj _).mul (hf a)

lemma diff {f : I3 → F4} {x : X4} (hf : ∀ a, nice (f a) x) (i : I3) :
    D i.succ (raise f) x = f i x + ∑ a, ksp x a * D i.succ (f a) x := by
  let F (y) (a) := y a.succ * f a y
  refine (D_sum (f := F) (fun a => (nice_proj _).mul (hf a)) _).trans ?_
  simp only [F, D_mul (nice_proj _) (hf _), D_proj, Fin.succ_inj, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ksp_apply]

def linear (q : Ten) (j a b : I3) : F4 :=
  raise fun d _ => c q a b d j

def cubicFn (q : Ten) (j : I3) : F4 :=
  raise fun a => raise (linear q j a)

lemma cubicDiff (h : VacuumPoly q) (htt : ∀ x, q x 0 0 = 0) (x) (i j : I3) :
    D i.succ (cubicFn q j) x =
      ∑ a, ∑ b, ksp x a * ksp x b * (3 * c q i a b j) := by
  have n a b : nice (linear q j a b) x := smooth fun _ => nice_const _
  rw [cubicFn, diff (fun a => smooth (n a))]
  simp only [diff (n _), linear, diff (fun _ => nice_const _), D_const, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp only [linear, raise, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h.exchange htt a b i, h.c_symm a i]
  ring

/-- The zero-electric case is pure gauge. -/
lemma integrate (h : VacuumPoly q) (htt : ∀ x, q x 0 0 = 0)
    (v : Ten) (hs : stencil v = polarize q) :
    LFlat (cubic v) = q := by
  have z : (fun x => cubic v x 0) = (fun _ => 0) := by
    funext x; simp [cubic, cubicCoeff]
  have s (i : I3) : (fun x => cubic v x i.succ) = cubicFn q i := by
    funext x
    simp only [cubic, hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      cubicFn, linear, raise, Finset.mul_sum, c, mul_assoc]
  have t (x : X4) (j : I4) : D 0 (fun y => cubic v y j) x = 0 := by
    apply D_zero; intro a
    simp [cubic, shiftT]
  ext x i j
  rw [lFlat_apply]
  cases i using Fin.cases with
  | zero =>
    rw [t, z, D_const, mul_zero, mul_zero, add_zero]
    cases j using Fin.cases
    · rw [htt]
    · rw [h.mixed]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      rw [t, z, D_const, mul_zero, mul_zero, add_zero, (h.symm x).apply 0 i.succ, h.mixed]
    | succ j =>
      rw [sgn_succ, sgn_succ, one_mul, one_mul, s, s, h.cubicDiff htt, h.cubicDiff htt]
      refine Eq.trans ?_ ((h.quad i.succ j.succ).repr x).symm
      simp only [part_pol, ← Finset.sum_add_distrib, ← mul_add, h.metric]

end VacuumPoly

/-! ## Action of axial rotations -/

open Screen.Tip Model

def around (z : K) : KMat 3 3 :=
  (rotM z).submatrix Fin.succ Fin.succ

section
variable [AxK.Theory]

lemma rot_row (z : K) (i : I3) : rotM z 0 i.succ = 0 := by
  have h := congrFun (orth_rot z).symm.fix i.succ
  unfold Matrix.mulVec at h
  rwa [dotProduct_comm, Equation.dt_dot, Matrix.transpose_apply, Equation.dt_succ] at h

lemma rot_col (z : K) (i : I3) : rotM z i.succ 0 = 0 := by
  simpa only [Matrix.transpose_apply, ← transpose_rotM] using rot_row (-z) i

lemma around_orth (z : K) : (around z)ᵀ * around z = 1 := by
  ext i j
  have h := Matrix.ext_iff.mpr (orth_rot z).orth i.succ j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ, rot_row, mul_zero, zero_add,
    Matrix.one_apply] at h
  simp only [Fin.succ_inj] at h
  rw [Matrix.one_apply]
  exact h

lemma ksp_rot (z : K) (x : X4) :
    ksp (rot z x) = around z *ᵥ ksp x := by
  ext i
  rw [ksp_apply, ← rotM_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    rot_col, zero_mul, zero_add]
  rfl

lemma action_rot (z : K) : action (around z) = rot z := by
  funext x; ext i
  rw [action, ← ksp_rot]; cases i using Fin.cases <;> rfl

lemma Quad.rotate {f : F4} (h : Quad f) (z : K) : Quad (fun x => f (rot z x)) := by
  induction h with
  | pair =>
    simp only [ksp_rot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    apply Quad.sum; intro i; apply Quad.sum; intro j
    simp only [mul_mul_mul_comm _ (ksp _ _) (around z _ _) _]
    exact (Quad.pair _ _).left _
  | add _ _ i j => exact i.add j
  | mul _ _ i => exact i.mul _

lemma Quadrics.rotate {q} (h : Quadrics q) (z : K) : Quadrics (turnTen z q) := by
  intro i j
  simp only [turnTen, Matrix.mul_apply]
  exact Quad.sum fun _ => (Quad.sum fun _ => ((h _ _).rotate z).left _).mul _

lemma top_turn [EarTheory] {w p : ℝ} {T : K} {k : ℤ} {u : Ten}
    (hu : Ear w p T k u) (ht : Tuned w p T) (z : K) :
    Set.EqOn (Ear.top T k (turnTen z u)) (turnTen z (Ear.top T k u)) punctured := by
  let L := LinearMap.mulLeftRight K ((rotM z)ᵀ, rotM z)
  have a := around_orth z
  intro x hx
  have t := ((hu.comp_action ht a).top_linear ht L hx).trans
    (congrArg L (top_action hu ht a hx))
  rw [action_rot] at t; exact t

end

lemma Quad.note [EarTheory] {f : F4} (h : Quad f) {w : ℝ} : Note w 2 f := by
  induction h with
  | pair => exact (Note.coord _).mul (Note.coord _)
  | add _ _ i j => exact i.add j
  | mul _ c i => simp only [mul_comm _ c]; exact i.const_smul _

lemma Quadrics.note [EarTheory] {q} (h : Quadrics q) {w : ℝ} : Note w 2 q :=
  Note.matrix fun i j => (h i j).note

lemma Quadrics.hom {q} (h : Quadrics q) {x y : X4} {c : K} (e : ksp y = c • ksp x) :
    q y = c^2 • q x :=
  Matrix.ext fun _ _ => (h _ _).hom e

section
variable [AxK.Theory]

lemma center {x : X4} (hx : x ∉ punctured) : ksp x = 0 := by
  have hz := le_antisymm (le_of_not_gt hx) (srad_nonneg x)
  have h := srad_sq x; rw [hz] at h
  ext i
  have : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
    constructor
    · nlinarith
    constructor <;> nlinarith
  fin_cases i
  · exact this.1
  · exact this.2.1
  · exact this.2.2

lemma sphere (x : X4) : ∃ n : KS2, ksp x = srad x • ksp (ktx 0 n.1) := by
  by_cases hx : x ∈ punctured
  · have h := dr_dot_self hx
    rw [dr, ktx_dotProduct, zero_mul, zero_add] at h
    exact ⟨⟨sdir x, h⟩, by rw [ksp_ktx]; exact (smul_inv_smul₀ (ne_of_gt hx) _).symm⟩
  · have hz := le_antisymm (le_of_not_gt hx) (srad_nonneg x)
    exact ⟨⟨Pi.single 0 1, by simp⟩, by rw [hz, zero_smul, center hx]⟩

lemma Quadrics.zero {q} (h : Quadrics q) {x : X4} (hx : x ∉ punctured) : q x = 0 := by
  rw [h.hom (x := x) (c := 0) (by rw [zero_smul, center hx])]
  simp

lemma bean_mem (i : I3) : bean i ∈ punctured := by
  by_contra h
  have e := congrFun (center h) i
  simp [bean, ksp_apply] at e

lemma beans_mem (i j : I3) : bean i + bean j ∈ punctured := by
  by_contra h
  have e := congrFun (center h) i
  by_cases m : i = j <;> norm_num [bean, ksp_apply, Pi.single_apply, m] at e

lemma polarize_congr {u v : Ten} (h : Set.EqOn u v punctured) :
    polarize u = polarize v := by
  funext i j
  change (2:K)⁻¹ • (u (bean i + bean j) - u (bean i) - u (bean j)) = _
  rw [h (beans_mem _ _), h (bean_mem _), h (bean_mem _)]
  rfl

end

lemma bean_price (i : I3) : Price 0 (bean i) := by
  intro j
  rw [bean, Pi.single_apply]
  split
  · exact .one
  · exact .zero

def Soft (p : ℝ) (q : Ten) : Prop :=
  ∀ x, Price 0 x → Price p (q x)

lemma Soft.pol {p : ℝ} {q} (h : Soft p q) (i j) : Price p (polarize q i j) :=
  ((exact_inv_num 2).price.smul (((h _ ((bean_price i).add (bean_price j))).sub
    (h _ (bean_price i))).sub (h _ (bean_price j)))).mono (zero_add p).ge

lemma Soft.rotate [AxK.Theory] {p : ℝ} {q} (h : Soft p q) (z) : Soft p (turnTen z q) :=
  fun _ hx => conj_price (price_rotM _) (h _ (price_rot z hx))

lemma Quadrics.soft [AxK.Theory] {q} (h : Quadrics q) {p}
    (hs : ∀ n : KS2, Price p (q (ktx 0 n.1))) : Soft p q := by
  intro x hx
  obtain ⟨n, e⟩ := sphere x; rw [h.hom e]
  have hr : Price 0 (srad x) := price_srad_iff.mpr fun i => hx _
  rw [sq]
  exact ((hr.mul hr).smul (hs n)).mono (by simp)

/-! ## Extract the electric coefficient -/

def snip (B : I3 → I3 → T4) : T4 :=
  Matrix.of (Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (fun j => B i j 0 0)))

def extract (u : Ten) : T4 := snip (stencil u)

def beam (q : Ten) : T4 := snip (polarize q)

def sky (S : T4) (x : X4) : K := Y S (ktx 0 (ksp x))

lemma sky_sum (S : T4) (x : X4) :
    sky S x = ∑ i, ∑ j, ksp x i * ksp x j * S i.succ j.succ := by
  simp only [sky, Model.Y, Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), ktx_zero, zero_mul,
    mul_zero, zero_add, ktx_succ, Finset.mul_sum, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma sky_quad (S) : Quad (sky S) := by
  rw [funext (sky_sum S)]
  exact Quad.sum fun _ => Quad.sum fun _ => (Quad.pair ..).mul _

lemma Quadrics.tt {q} (h : Quadrics q) (x) : q x 0 0 = sky (beam q) x := by
  rw [sky_sum]
  exact (h 0 0).repr x

lemma snip_zero (B) (i) : snip B i 0 = 0 := by cases i using Fin.cases <;> rfl

lemma Soft.beam_price {p q} (h : Soft p q) : Price p (beam q) := by
  rw [price_matrix_iff, beam]
  intro i j
  cases j using Fin.cases
  · rw [snip_zero]; exact Price.zero
  cases i using Fin.cases
  · change Price _ (0:K); exact Price.zero
  rename_i j i; exact h.pol i j 0 0

lemma VacuumPoly.beam_stf [Cal.ZoomTheory] {q} (h : VacuumPoly q) : STF (beam q) where
  symm := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> try rfl
    exact part_symm (fun x => q x 0 0) _ _
  spatial := by
    ext i; rw [Matrix.mulVec, dotProduct_comm, Equation.dt_dot]; exact snip_zero ..
  trace := by rw [Fin.sum_univ_succ, beam, snip_zero, zero_add]; exact h.harmonic

lemma STF.part {S} (h : STF S) (i j : I3) :
    part (sky S) i j = S i.succ j.succ := by
  have p (x : X4) (hx : x 0 = 0) : sky S x = Y S x := by
    have m : ktx 0 (ksp x) = x := by rw [← hx]; ext k; cases k using Fin.cases <;> rfl
    rw [sky, m]
  have z (i) : bean i 0 = 0 := by simp [bean]
  rw [Tide.part, p _ (by simp only [Pi.add_apply, z, zero_add]), p _ (z _), p _ (z _)]
  simp only [Model.Y, bean, Matrix.mulVec_add, Matrix.mulVec_single, MulOpposite.op_one,
    one_smul, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, Matrix.col_apply]
  rw [h.symm.apply i.succ j.succ]
  ring

lemma beam_eq {q : Ten} {S} (hs : STF S) (htt : ∀ x, q x 0 0 = sky S x) :
    beam q = S := by
  ext i j
  cases j using Fin.cases
  · rw [beam, snip_zero, hs.time_col]
  cases i using Fin.cases
  · rw [← hs.symm.apply 0, hs.time_col]; rfl
  rename_i j i
  change part (fun x => q x 0 0) i j = _
  rw [funext htt, hs.part]

lemma beam_rotate [AxK.Theory] {q} (h : Quadrics q) (s : STF (beam q)) (z) :
    beam (turnTen z q) = conj (rotM z) (beam q) := by
  apply beam_eq ((orth_rot z).stf s)
  intro x
  change conj _ _ 0 0 = _
  rw [(orth_rot z).tt, h.tt, sky, sky, conj_Y, rotM_mulVec]
  simp only [← action_rot, action, ksp_ktx, ktx_zero]

def beamLinear : Ten →ₗ[K] T4 where
  toFun := beam
  map_add' q r := by
    ext i j
    simp only [beam, snip, Matrix.add_apply, Matrix.of_apply]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cases_zero, Fin.cases_succ, add_zero]
    exact part_add (fun x => q x 0 0) (fun x => r x 0 0) _ _
  map_smul' c q := by
    ext i j
    simp only [beam, snip, Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply, smul_eq_mul]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cases_zero, Fin.cases_succ, mul_zero]
    simp only [polarize, Pi.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

/-! ## Quadratic heads and flatness -/

structure Head (w : ℝ) (u q : Ten) : Prop where
  nn : 0 ≤ w
  pipe : domain w u
  quad : Quadrics q
  top : Set.EqOn (Ear.top 1 2 u) q punctured

structure Hollow (w : ℝ) (u q : Ten) : Prop extends Head w u q where
  vacuum : ∀ x, AFlat q x = 0

variable {w : ℝ}

lemma tuned (hw : 0 ≤ w) : Tuned w w 1 := ⟨hw, le_rfl, le_rfl⟩

lemma domain_sub [EarTheory] {u v} (hu : domain w u) (hv : domain w v) : domain w (u-v) :=
  ⟨hu.toEar.sub hv.toEar, fun x hx => (hu.symm x hx).sub (hv.symm x hx), fun x hx => by
    rw [even_iff]
    intro i j
    simp only [Pi.sub_apply, Matrix.sub_apply, even_iff.mp (hu.even x hx),
      even_iff.mp (hv.even x hx), mul_sub]⟩

lemma domain_scale [EarTheory] {u} (hu : domain w u) (c : K) : domain w (c • u) :=
  ⟨hu.toEar.const_smul c, fun x hx => (hu.symm x hx).smul c, fun x hx => by
    rw [even_iff]
    intro i j
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, even_iff.mp (hu.even x hx)]
    rw [mul_left_comm]⟩

namespace Head

variable {u q v r : Ten}

lemma tune (h : Head w u q) : Tuned w w 1 := tuned h.nn

lemma sub [EarTheory] (h : Head w u q) (k : Head w v r) : Head w (u-v) (q-r) where
  nn := h.nn
  pipe := domain_sub h.pipe k.pipe
  quad _ _ := (h.quad _ _).sub (k.quad _ _)
  top := by
    intro x hx
    have e := (h.pipe.toEar.sub k.pipe.toEar).top_add k.pipe.toEar h.tune hx
    simp only [sub_add_cancel] at e
    rw [ h.top hx, Pi.add_apply, k.top hx] at e
    exact eq_sub_of_add_eq e.symm

lemma scale [EarTheory] (h : Head w u q) (c : K) : Head w (c • u) (c • q) where
  nn := h.nn
  pipe := domain_scale h.pipe _
  quad _ _ := (h.quad _ _).left _
  top := fun _ hx =>
    (h.pipe.toEar.top_linear h.tune (c • LinearMap.id) hx).trans
      (congrArg (c • ·) (h.top hx))

variable [AxK.Theory]

lemma pol (h : Head w u q) : stencil u = polarize q := polarize_congr h.top

lemma field (h : Head w u q) : extract u = beam q := congrArg snip h.pol

lemma rotate [EarTheory] (h : Head w u q) (z) (hr : domain w (turnTen z u)) :
    Head w (turnTen z u) (turnTen z q) where
  nn := h.nn
  pipe := hr
  quad := h.quad.rotate _
  top := by
    refine (top_turn h.pipe.toEar h.tune z).trans fun x hx => ?_
    have hx' : rot z x ∈ punctured := by change 0 < _; rw [srad_rot]; exact hx
    rw [turnTen, h.top hx']; rfl

end Head

/-- Rotation covariance of the flat operator on quadratics. -/
def Rotates : Prop :=
  ∀ {q}, VacuumPoly q → ∀ z x, AFlat (turnTen z q) x = 0

namespace Hollow

variable [EarTheory] {u q v r : Ten}

lemma sub [Cal.ZoomTheory] (h : Hollow w u q) (k : Hollow w v r) :
    Hollow w (u-v) (q-r) where
  toHead := h.toHead.sub k.toHead
  vacuum x := by rw [aFlat_sub (h.quad.smooth _) (k.quad.smooth _), h.vacuum, k.vacuum, sub_self]

lemma scale [Cal.ZoomTheory] (h : Hollow w u q) (c : K) :
    Hollow w (c • u) (c • q) where
  toHead := h.toHead.scale c
  vacuum x := by
    have m : Spot.LocalLinear AFlat := Spot.linEinstein_linear _ _
    exact (m.smul c (h.quad.smooth x)).trans (by rw [h.vacuum, smul_zero])

variable [AxK.Theory]

lemma vp (h : Hollow w u q) : VacuumPoly q where
  quad := h.quad
  symm x := by
    by_cases hx : x ∈ punctured
    · rw [← h.top hx]; exact top_symm h.pipe.toEar h.tune h.pipe.symm x hx
    rw [h.quad.zero hx]; exact Matrix.isSymm_zero
  even x := by
    have p : parity x ∈ punctured ↔ x ∈ punctured := by
      simp only [punctured, Set.mem_ofPred_eq, srad_parity]
    by_cases hx : x ∈ punctured
    · rw [EvenAt, ← h.top hx, ← h.top (p.mpr hx)]
      exact top_even h.pipe.toEar h.tune h.pipe.even x hx
    rw [EvenAt, h.quad.zero hx, h.quad.zero (p.not.mpr hx), mul_zero, zero_mul]
  vacuum := h.vacuum

lemma rotate (h : Hollow w u q) (cov : Rotates) (z) (hr : domain w (turnTen z u)) :
    Hollow w (turnTen z u) (turnTen z q) where
  toHead := h.toHead.rotate z hr
  vacuum := cov h.vp z

variable [Cal.ZoomTheory]

lemma stf (h : Hollow w u q) : STF (extract u) := h.field.symm ▸ h.vp.beam_stf

lemma field_turn (h : Hollow w u q) (z) (hr : domain w (turnTen z u)) :
    extract (turnTen z u) = conj (rotM z) (extract u) := by
  rw [(h.toHead.rotate z hr).field, h.field, beam_rotate h.quad h.vp.beam_stf]

lemma half_turn (h : Hollow w u q) (cov : Rotates) (hr : domain w (turnTen K.pi u)) :
    Hollow w (minus u) (minus q) :=
  (h.sub (h.rotate cov _ hr)).scale _

lemma field_minus (h : Hollow w u q) (hr : domain w (turnTen K.pi u)) :
    extract (minus u) = (2:K)⁻¹ • (extract u - conj (rotM K.pi) (extract u)) := by
  rw [← h.field_turn _ hr]
  have k := h.toHead.rotate _ hr
  rw [h.field, k.field]
  refine ((h.toHead.sub k).scale (2:K)⁻¹).field.trans ?_
  change beamLinear _ = _ • (beamLinear _ - beamLinear _)
  rw [map_smul, map_sub]

lemma perfect (h : Hollow w u q) (htt : ∀ x, q x 0 0 = 0) :
    Set.EqOn (Ear.top 1 2 u) (LFlat (cubic u)) punctured := by
  rw [h.vp.integrate htt u h.pol]; exact h.top

end Hollow

/-! ## Heads of the models -/

open KerrK (square)

lemma square_quad : Quadrics (fun x => square (ktx 0 (ksp x))) := by
  intro i j
  simp only [square, Matrix.vecMulVec_apply]
  cases i using Fin.cases
  · simp only [ktx_zero, zero_mul]; exact Quad.zero
  cases j using Fin.cases
  · simp only [ktx_zero, mul_zero]; exact Quad.zero
  exact Quad.pair ..

lemma sea_quad : Quadrics sea := by
  have s : Quad (fun x => ksp x ⬝ᵥ ksp x) := .sum fun i => .pair i i
  intro i j
  simp only [sea, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  exact ((s.neg.mul _).add (((s.left _).mul _).mul _)).add ((square_quad i j).left _)

lemma crest_quad (S) : Quadrics (crest S) :=
  fun _ _ => (sky_quad S).mul _

lemma crest_tt (S) (x) : crest S x 0 0 = sky S x := by simp [crest, sky]

lemma crest_soft {S} {p} (hp : Price p S) : Soft p (crest S) := by
  intro x hx
  have hs : Price p (sky S x) := by
    rw [sky_sum]
    exact Price.sum fun i _ => Price.sum fun j _ =>
      (((hx i.succ).mul (hx j.succ)).mul (hp.entry _ _)).mono (by simp)
  exact (hs.smul Price.one).mono (add_zero p).ge

section

open Infinity

variable [EarTheory] [AxK.Theory] [AFTheory] [ArcTheory] [Neck.NeckTheory]

omit [AxK.Theory] [AFTheory] [ArcTheory] [Neck.NeckTheory] in
lemma widen {u : Ten} (hu : Ear 0 0 1 2 u) (hw : 0 ≤ w) : Ear w w 1 2 u :=
  hu.mono (tuned le_rfl) (tuned hw) hw hw (by rw [div_one]; exact Price.one) le_rfl

lemma static_head (hw : 0 ≤ w) : Head w static sea where
  nn := hw
  pipe := ⟨widen static_ear hw, fun _ _ => static_symm _, fun _ _ => static_even _⟩
  quad := sea_quad
  top := static_top_of_note sea_quad.note

variable [ElemTheory]

lemma storm_head (hw : 0 ≤ w) {S} (h : STF S) : Head w (storm S) (crest S) where
  nn := hw
  pipe := ⟨widen (storm_ear S) hw, fun _ _ => storm_symm h.symm _, fun _ _ => storm_even h _⟩
  quad := crest_quad _
  top := storm_top_of_note (crest_quad S).note

variable [Cal.ZoomTheory] [EarOpsTheory] [ToolsTheory]

omit [AFTheory] [ArcTheory] [Neck.NeckTheory] [ElemTheory] in
lemma Head.leading_equation {u q} (h : Head 0 u q) (b : K)
    (he : ∀ x ∈ extAF 0, A schwarzPilot u x = b • schwarzPilot.g x) (x) :
    AFlat q x = b • keta 4 := by
  have m : Spot.LocalLinear AFlat := Spot.linEinstein_linear _ _
  rw [h.quad.constant x (bean 0)]
  have hp := schwarz_okay le_rfl
  have hm := bean_mem 0
  have t := top_A h.pipe.toEar h.tune hp hm
  refine (m.congr (h.quad.smooth _) (Filter.mem_of_superset (punct_mem hm)
    (fun _ hy => (h.top hy).symm))).trans (t.symm.trans ?_)
  have o := EarOpsTheory.ops hp le_rfl le_rfl le_rfl
  refine (o.A_ear h.pipe.toEar).1.top_eq h.tune (Note.const _) ?_ hm
  refine (o.metric.const_smul b).congr h.tune fun y hy => ?_
  simp only [Pi.sub_apply, he y hy, smul_sub]

lemma sea_equation (x) : AFlat sea x = (3:K) • keta 4 :=
  (static_head le_rfl).leading_equation _ (fun _ => static_eqn) x

lemma storm_hollow (hw : 0 ≤ w) {S} (hs : STF S) : Hollow w (storm S) (crest S) where
  toHead := storm_head hw hs
  vacuum x := by
    rw [(storm_head le_rfl hs).leading_equation 0, zero_smul]
    intro _ hy; rw [storm_eqn hs hy, zero_smul]

end

/-- Subtract the electric response. -/
def wash (u : Ten) : Ten := u - storm (extract u)

lemma turn_sub (z : K) (u v : Ten) :
    turnTen z (u - v) = turnTen z u - turnTen z v := by
  funext x; simp only [turnTen, Pi.sub_apply, mul_sub, sub_mul]

lemma minus_sub (u v : Ten) : minus (u - v) = minus u - minus v := by
  change _ • (_ - turnTen K.pi _) = _
  rw [turn_sub, sub_sub_sub_comm, smul_sub]; rfl

lemma minus_static [AxK.Theory] : minus static = 0 := by
  change _ • (_ - turnTen K.pi _) = _
  rw [rot_static, sub_self, smul_zero]

namespace Hollow

variable [EarTheory] [AxK.Theory] [Cal.ZoomTheory] {u q : Ten}

lemma wash_turn (h : Hollow w u q) (z) (hr : domain w (turnTen z u)) :
    wash (turnTen z u) = turnTen z (wash u) := by
  rw [wash, wash, h.field_turn z hr, turn_sub, rot_storm]

lemma wash_minus (h : Hollow w u q) (hr : domain w (turnTen K.pi u)) :
    wash (minus u) = minus (wash u) := by
  rw [wash, wash, h.field_minus hr, storm_smul, storm_sub, ← rot_storm, minus_sub]; rfl

variable [AFTheory] [ArcTheory] [ElemTheory] [Neck.NeckTheory] [EarOpsTheory] [ToolsTheory]

lemma hollow_wash (h : Hollow w u q) :
    Hollow w (wash u) (q - crest (extract u)) :=
  h.sub (storm_hollow h.nn h.stf)

lemma perfect_wash (h : Hollow w u q) :
    Set.EqOn (Ear.top 1 2 (wash u)) (LFlat (cubic (wash u))) punctured :=
  h.hollow_wash.perfect (by intro x; simp [crest_tt, h.quad.tt, h.field])

lemma soft_wash (h : Hollow w u q) {p} (hs : Soft p q) (i j) :
    Price p (stencil (wash u) i j) := by
  rw [h.hollow_wash.pol, h.field]
  exact Soft.pol (fun x hx => (hs x hx).sub (crest_soft hs.beam_price x hx)) i j

end Hollow

lemma Quadratic.quad {l a t} (h : Quadratic l a t) : Quadrics t := by
  obtain ⟨m, e⟩ := h.poly
  intro i j
  simp only [e, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Quad.sum fun _ => Quad.sum fun _ => (Quad.pair _ _).mul _

lemma sea_tt (x) : sea x 0 0 = -(ksp x ⬝ᵥ ksp x) := by
  simp [sea, square, Matrix.vecMulVec_apply, Equation.dt_zero]

lemma sea_minus_tt [AxK.Theory] (x) : minus sea x 0 0 = 0 := by
  have d : ksp (rot K.pi x) ⬝ᵥ ksp (rot K.pi x) = ksp x ⬝ᵥ ksp x := by
    rw [ksp_rot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, around_orth, Matrix.one_mulVec]
  change (2:K)⁻¹ * (sea x 0 0 - conj _ _ 0 0) = _
  rw [(orth_rot _).tt, sea_tt, sea_tt, d, sub_self, mul_zero]

lemma signal_stf {a : KV 3} (h : a 2 = 0) : STF (signalMatrix a) where
  symm := by
    simp only [signalMatrix, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_vecMulVec]
    rw [add_comm]
  spatial := by
    ext i; rw [Matrix.mulVec, dotProduct_comm, Equation.dt_dot]
    simp [signalMatrix, Matrix.vecMulVec_apply]
  trace := by
    rw [Fin.sum_univ_succ]
    simp [signalMatrix, Matrix.vecMulVec_apply, Finset.sum_add_distrib,
      Pi.single_apply, h]

lemma Quadratic.beam_signal [AxK.Theory] {l a t} (h : Quadratic l a t) (ha : a 2 = 0)
    (hq : Quadrics (minus (t-sea))) :
    beam (minus (t-sea)) = signalMatrix a := by
  apply beam_eq (signal_stf ha)
  intro x
  obtain ⟨n, e⟩ := sphere x
  rw [(sky_quad _).hom e, hq.hom e, minus_sub, Matrix.smul_apply, Pi.sub_apply,
    Matrix.sub_apply, sea_minus_tt, sub_zero, h.electric, sky, ksp_ktx, Equation.signal_Y]
  rfl

lemma Foggy.hollow [EarTheory] [AxK.Theory] [AFTheory] [Cal.ZoomTheory] [EarOpsTheory]
    [ToolsTheory] [Neck.NeckTheory] [ArcTheory] [ElemTheory]
    {P : Pilot} {l e err cost} {u : Ten} {a} (h : Foggy P l e err cost u a)
    (hw : 0 ≤ P.width) :
    ∃ q, Hollow P.width (u-static) q ∧ Soft l q ∧
      (Quadrics (minus q) → beam (minus q) = signalMatrix a) := by
  obtain ⟨t, k, s⟩ := h.top
  have t₀ : Head P.width u t :=
    ⟨hw, ⟨h.ear, h.symm, h.even⟩, k.quad, h.ear.top_eq (tuned hw) k.quad.note s⟩
  have b := t₀.sub (static_head hw)
  refine ⟨_, ⟨b, fun x => ?_⟩, b.quad.soft k.close, k.beam_signal h.horiz⟩
  have ht : AFlat t x = (3:K) • keta 4 := k.eqn x
  rw [aFlat_sub (k.quad.smooth _) (sea_quad.smooth _), ht, sea_equation, sub_self]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
