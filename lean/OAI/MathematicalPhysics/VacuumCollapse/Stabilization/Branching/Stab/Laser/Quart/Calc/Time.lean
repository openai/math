module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc.Inner
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc

open scoped Names

open_stabilization_methods

/-!
# Harmonics of the inner equations

Part of quartic response ([V, K5/K6]). Here we pass to time harmonics
of the equations from `Inner`. We work with their spectral content in time
only. No spatial Fourier analysis or estimates yet.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Quart SmoothBranching.Stab.Laser.Quart.Calc

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.EAlg.Palatini SmoothBranching.Stab.Laser.Columns Function
open scoped SmoothBranching.FastInstances Real ContDiff

attribute [local irreducible] sd md Sm.toFun

local notation "X" => V 4
local notation "Y" => V 3

/-! ## Harmonics on spacetime -/

namespace Sm
open SmoothBranching.Extensions
open SmoothBranching.Stab.Laser.Quart.Calc.Sm

def cut (u : Sm 4) (x : Y) (t : ℝ) := u (tx t x)

lemma continuous_cut (u : Sm 4) (x : Y) : Continuous (u.cut x) :=
  (u.smooth.comp (contDiff_id.tx contDiff_const)).continuous

def Loop (u : Sm 4) : Prop := ∀ x, Periodic (u.cut x) (2 * π)

lemma Loop.diff {u : Sm 4} (h : u.Loop) (i : Ix) :
    Loop (diffOp i u) := by
  have e (t : ℝ) (x : Y) : tx (t + 2 * π) x = tx t x + tx (2 * π) 0 := by
    rw [← tx_add, add_zero]
  have f : (fun z => u (z + tx (2 * π) 0)) = u.toFun := by
    funext z
    rw [← tx_sp z, ← e]
    exact h _ _
  intro x t
  rw [cut, cut, e, diffOp_apply, diffOp_apply, pd, pd, ← fderiv_comp_add_right, f]

lemma cut_ext {u v : Sm 4} (h : ∀ x t, u.cut x t = v.cut x t) : u = v :=
  ext fun z => by rw [← tx_sp z]; exact h _ _

lemma cut_time (u : Sm 4) (x : Y) (t : ℝ) :
    HasDerivAt (u.cut x) ((diffOp 0 u).cut x t) t := by
  unfold cut
  rw [diffOp_apply]
  exact hasDerivAt_tx_left (u.diff _)

lemma cut_space (u : Sm 4) (x : Y) (t : ℝ) (i : Fin 3) :
    (diffOp i.succ u).cut x t = pd i (fun y => u.cut y t) x := by
  rw [cut, diffOp_apply]
  exact (pd_tx_right (u.diff _) _).symm

private lemma cd (u : Sm 4) (k : ℤ) :
    ContDiff ℝ ∞ (uncurry (fun x t => oscK (-k) t * u.cut x t)) :=
  ((contDiff_oscK _).comp contDiff_snd).mul (u.smooth.comp (contDiff_snd.tx contDiff_fst))

lemma harmCd (u : Sm 4) (k : ℤ) :
    ContDiff ℝ ∞ (fun x => harm k (u.cut x)) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_circleMean (by decide) fun _ => (cd u k).contDiffAt

def pr (k : ℤ) : Sm 4 →ₗ[ℝ] Wave where
  toFun u := make (fun x => harm k (u.cut x)) (harmCd u k)
  map_add' u v := by
    refine ext fun x => ?_
    rw [Sm.add_apply, make_apply, make_apply, make_apply, ← harm_add
      (continuous_cut u x) (continuous_cut v x)]
    unfold cut
    simp only [Sm.add_apply]
  map_smul' r u := by
    refine ext fun x => ?_
    rw [RingHom.id_apply, Sm.smul_apply, make_apply, make_apply, ← harm_smul]
    unfold cut
    simp only [Sm.smul_apply]

lemma pr_apply (k : ℤ) (u : Sm 4) (x : Y) :
    pr k u x = harm k (u.cut x) :=
  make_apply ..

lemma pr_star (k : ℤ) (u : Sm 4) : pr k (star u) = star (pr (-k) u) := by
  refine ext fun x => ?_
  rw [star_apply, pr_apply, pr_apply]
  have e : (star u).cut x = fun t => star (u.cut x t) := by
    funext t; rw [cut, cut, star_apply]
  rw [e]
  exact harm_conj (u.continuous_cut x) k

lemma pr_diff (k : ℤ) {u : Sm 4} (h : u.Loop) (i : Ix) :
    pr k (diffOp i u) = md k i (pr k u) := by
  refine ext fun x => ?_
  cases i using Fin.cases with
  | zero =>
      rw [md_zero, Sm.mul_apply, konst_apply, pr_apply, pr_apply]
      exact harm_hasDerivAt (h x) (continuous_cut _ x) (cut_time u x) k
  | succ i =>
      rw [md_succ, diffOp_apply, show (pr k u).toFun = fun x => _ from funext (pr_apply k u),
        pr_apply]
      unfold harm
      rw [pd_circleMean (fun _ => (cd u k).contDiffAt.of_le (by decide))]
      refine circleMean_congr fun t => ?_
      have d : DifferentiableAt ℝ (fun y => u.cut y t) x :=
        (u.smooth.comp (contDiff_const.tx contDiff_id)).differentiable (by decide) x
      rw [pd_fun_mul (differentiableAt_const _) d, pd_const, cut_space, zero_mul, zero_add]

lemma synthCd (k : ℤ) (u : Wave) :
    ContDiff ℝ ∞ (fun z : X => oscK k (z 0) * u (sp z)) :=
  ((contDiff_oscK k).comp (contDiff_apply ℝ ℝ _)).mul (u.smooth.comp contDiff_id.sp)

def up (k : ℤ) : Wave →ₗ[ℝ] Sm 4 where
  toFun u := make _ (synthCd k u)
  map_add' u v := by
    refine ext fun z => ?_
    simp only [Sm.add_apply, make_apply, mul_add]
  map_smul' r u := by
    refine ext fun z => ?_
    simp only [Sm.smul_apply, make_apply, mul_smul_comm, RingHom.id_apply]

lemma up_cut (k : ℤ) (u : Wave) (x : Y) (t : ℝ) :
    (up k u).cut x t = oscK k t * u x := by
  refine (make_apply _ (synthCd k u) (tx t x)).trans ?_
  rw [tx_zero, sp_tx]

lemma up_diff (k : ℤ) (u : Wave) (i : Ix) :
    diffOp i (up k u) = up k (md k i u) := by
  refine cut_ext fun x t => ?_
  cases i using Fin.cases with
  | zero =>
      apply (cut_time (up k u) x t).unique
      rw [show (up k u).cut x = _ from funext (up_cut k u x),
        up_cut, md_zero, Sm.mul_apply, konst_apply, ← mul_assoc, mul_comm (oscK _ _)]
      exact (hasDerivAt_oscK k t).mul_const _
  | succ i =>
      simp only [md_succ, cut_space, up_cut, diffOp_apply]
      rw [pd_fun_mul (differentiableAt_const _) (u.diff x), pd_const, zero_mul, zero_add]

lemma pr_up (k l : ℤ) (u : Wave) :
    pr k (up l u) = if k = l then u else 0 := by
  refine ext fun x => ?_
  rw [pr_apply, show (up l u).cut x = _ from funext (up_cut l u x), harm_mul_const, harm_oscK]
  split_ifs
  · exact one_mul _
  · rw [Sm.zero_apply, zero_mul]

lemma cut_mul (u v : Sm 4) (x : Y) (t : ℝ) :
    (u * v).cut x t = u.cut x t * v.cut x t := Sm.mul_apply ..

lemma pr_mix (k l : ℤ) (u : Wave) (v : Sm 4) :
    pr k (up l u * v) = u * pr (k - l) v := by
  refine ext fun x => ?_
  rw [Sm.mul_apply, pr_apply, pr_apply, ← harm_const_mul, ← harm_modulate]
  refine harm_congr (fun _ => ?_) _
  rw [cut_mul, up_cut, mul_assoc]

lemma up_mul (k l : ℤ) (u v : Wave) :
    up k u * up l v = up (k+l) (u*v) := by
  refine cut_ext fun x t => ?_
  rw [cut_mul, up_cut, up_cut, up_cut, Sm.mul_apply, ← oscK_mul, mul_mul_mul_comm]

end Sm

def proj (k : ℤ) : Space →ₗ[ℝ] DW := varMap (Sm.pr k)
def modulate (k : ℤ) : DW →ₗ[ℝ] Space := varMap (Sm.up k)

lemma proj_part (k : ℤ) (j : Bool) (u : Space) :
    part j (proj k u) = Sm.pr k (part j u) := part_varMap ..

lemma mod_part (k : ℤ) (j : Bool) (u : DW) :
    part j (modulate k u) = Sm.up k (part j u) := part_varMap ..

attribute [local irreducible] proj modulate

def Loop (u : Space) : Prop :=
  ∀ j x t, part j u (tx (t+2*π) x) = part j u (tx t x)

lemma Loop.zero : Loop 0 := by
  intro j x t
  simp only [map_zero, Sm.zero_apply]

lemma Loop.add {u v : Space} (hu : Loop u) (hv : Loop v) : Loop (u+v) := by
  intro j x t
  rw [map_add, Sm.add_apply, Sm.add_apply, hu, hv]

lemma Loop.smul {u : Space} (hu : Loop u) (r : ℝ) : Loop (r • u) := by
  intro j x t
  rw [map_smul, Sm.smul_apply, Sm.smul_apply, hu]

lemma Loop.mul {u v : Space} (hu : Loop u) (hv : Loop v) : Loop (u*v) := by
  intro j x t
  cases j
  · rw [base_mul, Sm.mul_apply, Sm.mul_apply, hu, hv]
  · simp only [var_mul, Sm.add_apply, Sm.mul_apply]
    rw [hu, hv, hu, hv]

lemma Loop.diff {u : Space} (hu : Loop u) (i : Ix) : Loop (sd i u) := by
  intro j
  rw [part_sd]
  exact Sm.Loop.diff (hu j) i

lemma proj_star (k : ℤ) (u : Space) :
    proj k (star u) = star (proj (-k) u) := by
  refine var_ext fun _ => ?_
  simp only [proj_part, part_star, Sm.pr_star]

lemma proj_diff (k : ℤ) {u : Space} (hu : Loop u) (i : Ix) :
    proj k (sd i u) = kd k i (proj k u) := by
  refine var_ext fun j => ?_
  rw [proj_part, part_sd, kd, part_varDiff, proj_part]
  exact Sm.pr_diff _ (hu j) i

lemma mod_apply (k : ℤ) (u : DW) (j : Bool) (t : ℝ) (x : Y) :
    part j (modulate k u) (tx t x) = oscK k t * part j u x := by
  rw [mod_part]
  exact Sm.up_cut ..

lemma mod_loop (k : ℤ) (u : DW) : Loop (modulate k u) := by
  intro j x t
  rw [mod_apply, mod_apply, periodic_oscK k t]

lemma mod_diff (k : ℤ) (u : DW) (i : Ix) :
    sd i (modulate k u) = modulate k (kd k i u) := by
  refine var_ext fun j => ?_
  rw [part_sd, mod_part, Sm.up_diff, mod_part, kd, part_varDiff]

lemma mod_mul (k l : ℤ) (u v : DW) :
    modulate k u * modulate l v = modulate (k+l) (u*v) := by
  apply var_ext
  rintro (_|_) <;> simp only [mod_part, base_mul, var_mul, Sm.up_mul, map_add]

lemma proj_mod (k l : ℤ) (u : DW) :
    proj k (modulate l u) = if k = l then u else 0 := by
  refine var_ext fun j => ?_
  rw [proj_part, mod_part, Sm.pr_up]
  split_ifs
  · rfl
  · exact (map_zero _).symm

lemma proj_mix (k l : ℤ) (u : DW) (v : Space) :
    proj k (modulate l u * v) = u * proj (k-l) v := by
  apply var_ext
  rintro (_|_) <;> simp only [proj_part, base_mul, var_mul, mod_part, map_add, Sm.pr_mix]

lemma space_ext {x y : Space}
    (h : ∀ j t p, part j x (tx t p) = part j y (tx t p)) : x = y :=
  var_ext fun j => Sm.cut_ext fun p t => h j t p

/-! ## Tracking with the projections -/

namespace Spectral

def lp (k : ℤ) : Tracking Space DW Unit where
  rel x f := Loop x ∧ proj k x = f ()
  zero := ⟨.zero, map_zero _⟩
  add hx hy := ⟨hx.1.add hy.1, by rw [map_add, hx.2, hy.2]⟩
  smul r _ _ hx := ⟨hx.1.smul r, by rw [map_smul, hx.2]⟩

def lm (k : ℤ) : Tracking Space DW Unit where
  rel x f := x = modulate k (f ())
  zero := (map_zero _).symm
  add hx hy := by rw [map_add, hx, hy]
  smul r _ _ hx := by rw [map_smul, hx]

lemma lp_diff (k : ℤ) : (lp k).Diff sd (fun _ => kd k) :=
  fun i _ _ h => ⟨h.1.diff i, by rw [proj_diff _ h.1, h.2]⟩

lemma lm_diff (k : ℤ) : (lm k).Diff sd (fun _ => kd k) := by
  intro i x f h
  change x = modulate k (f ()) at h
  subst x
  exact mod_diff ..

lemma mix {k l m : ℤ} (h : m-l = k) :
    (lm l).ProdRule (lp k) (lp m) := by
  intro x y f g hx hy
  change x = modulate l (f ()) at hx
  subst x
  exact ⟨(mod_loop _ _).mul hy.1, by rw [proj_mix, h, hy.2]⟩

lemma pure (k l : ℤ) : (lm k).ProdRule (lm l) (lm (k+l)) := by
  intro x y f g hx hy
  change x = modulate k (f ()) at hx
  change y = modulate l (g ()) at hy
  subst x y
  exact mod_mul ..

end Spectral

/-! ## First and second harmonic combinations -/

/-- First column, a harmonic and its conjugate. -/
def fundamental (u : DW) :=
  modulate 1 u + modulate (-1) (star u)

/-- Second column, with mean `v` and second harmonic `w`.
We need only the nonnegative harmonics explicit. -/
def Second (x : Space) (v w : DW) : Prop :=
  ∃ t, x = modulate 2 w + modulate 0 v + modulate (-2) t

lemma Second.proj_eq {x : Space} {v w : DW} (h : Second x v w) {k : ℤ} (hk : 0 ≤ k) :
    proj k x = if k = 0 then v else if k = 2 then w else 0 := by
  obtain ⟨t,rfl⟩ := h
  rw [map_add, map_add, proj_mod, proj_mod, proj_mod, ite_eq_right (by omega : k ≠ -2), add_zero]
  by_cases hz : k = 0
  · rw [ite_eq_right (by omega : k ≠ 2), ite_eq_left hz, zero_add]
  · rw [ite_eq_right hz, ite_eq_right hz, add_zero]

lemma Second.loop {x : Space} {v w : DW} (h : Second x v w) : Loop x := by
  obtain ⟨t,rfl⟩ := h
  exact .add (.add (mod_loop _ _) (mod_loop _ _)) (mod_loop _ _)

lemma Second.add {x y : Space} {v w f g : DW}
    (hx : Second x v w) (hy : Second y f g) : Second (x + y) (v+f) (w+g) := by
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  exact ⟨t+s, by rw [map_add, map_add, map_add]; abel⟩

lemma Second.zero : Second 0 0 0 := ⟨0, by simp⟩

lemma Second.smul {x : Space} {v w : DW} (h : Second x v w) (r : ℝ) :
    Second (r • x) (r • v) (r • w) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨r • t, by simp only [smul_add, map_smul]⟩

lemma Second.diff {x : Space} {v w : DW} (h : Second x v w) (i : Ix) :
    Second (sd i x) (kd 0 i v) (kd 2 i w) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨kd (-2) i t, by simp only [map_add, mod_diff]⟩

def band : Submodule ℝ Space where
  carrier := {x | Second x (proj 0 x) (proj 2 x)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact Second.zero
  add_mem' := by
    simp only [Set.mem_ofPred_eq, map_add]
    exact fun hx hy => hx.add hy
  smul_mem' := by
    simp only [Set.mem_ofPred_eq, map_smul]
    exact fun r _ hx => hx.smul r

lemma mem_band (x : Space) : x ∈ band ↔ Second x (proj 0 x) (proj 2 x) := Iff.rfl

lemma Second.mem {x : Space} {v w : DW} (h : Second x v w) : x ∈ band := by
  rw [mem_band, h.proj_eq le_rfl, h.proj_eq (k := 2) (by decide)]
  exact h

lemma band_zero {x : Space} (hx : x ∈ band) (hs : star x = x)
    (h0 : proj 0 x = 0) (h2 : proj 2 x = 0) : x = 0 := by
  rw [mem_band, h0, h2] at hx
  have h : proj (-2) x = 0 := by rw [← hs, proj_star, neg_neg, h2, star_zero]
  obtain ⟨t,e⟩ := hx
  simp only [map_zero, zero_add] at e
  rw [e, proj_mod, ite_eq_left rfl] at h
  rw [e, h, map_zero]

lemma second_prod (x y : DW) :
    Second (fundamental x * fundamental y) (x * star y + star x * y) (x*y) := by
  refine ⟨star x * star y, ?_⟩
  rw [fundamental, fundamental, add_mul, mul_add, mul_add,
    mod_mul, mod_mul, mod_mul, mod_mul, map_add, ← add_assoc, add_assoc _ (modulate (1 + -1) _)]
  rfl

lemma proj_square_mix (x : DW) (y : Space) :
    proj 1 (fundamental x * y) = x * proj 0 y + star x * proj 2 y := by
  rw [fundamental, add_mul, map_add, proj_mix, proj_mix]
  rfl

lemma fundamental_loop (x : DW) : Loop (fundamental x) :=
  .add (mod_loop _ _) (mod_loop _ _)

lemma fundamental_add (x y : DW) : fundamental (x+y) = fundamental x + fundamental y := by
  simp only [fundamental, star_add, map_add]
  rw [add_add_add_comm]

lemma fundamental_smul (x : DW) (r : ℝ) : fundamental (r • x) = r • fundamental x := by
  simp only [fundamental, star_smul, star_trivial, smul_add, map_smul]

/-! ## Second interactions -/

namespace Spectral

section

variable {R : Type} [CommRing R] [Algebra ℝ R]

lemma conn_add (a : Diff4 R) (f g : Ten R) :
    conn a (f+g) = conn a f + conn a g := by
  have e : grade a (f+g) = grade a f + grade a g :=
    funext fun (i,s) => map_add (a i) (f s) (g s)
  simp only [conn, e, cOp, lin_add, neg_add]

lemma N_left (d : Diff4 R) (f g h : Ten R) :
    N d d (f+g) h = N d d f h + N d d g h := by
  simp only [N, conn_add, mom, Palatini.bil_add_left, Palatini.bil_add_right, smul_add]
  exact add_add_add_comm ..

lemma N_square (d : Diff4 R) (f g : Ten R) :
    N d d (f+g) (f+g) =
      N d d f f + (2 : ℝ) • N d d f g + N d d g g := by
  rw [N_left, N_symm, N_left, N_symm _ _ g (f+g), N_left, N_symm _ _ g f, two_smul]
  abel

lemma Q_left (d : Diff4 R) (f g h : Ten R) :
    Q d d d (f+g) h = Q d d d f h + Q d d d g h := by
  simp only [Q, N_left, conn_add, quad, Palatini.bil_add_left, cOp, lin_add, cdiv_add]
  exact add_add_add_comm ..

lemma Q_square (d : Diff4 R) (f g : Ten R) :
    Q d d d (f+g) (f+g) =
      Q d d d f f + (2 : ℝ) • Q d d d f g + Q d d d g g := by
  rw [Q_left, Q_symm, Q_left, Q_symm _ _ _ g (f+g), Q_left, Q_symm _ _ _ g f, two_smul]
  abel

lemma cross_left (d : Diff4 R) (f g h : Ten R) (A : Conn R) :
    Calc.cross d (f+g) h A = Calc.cross d f h A + Calc.cross d g h A := by
  simp only [Calc.cross, conn_add, mom, Palatini.bil_add_left, Palatini.bil_add_right]
  exact add_add_add_comm ..

lemma source_left (d : Diff4 R) (f g h : Ten R) (A : Conn R) :
    source d d (f+g) h A = source d d f h A + source d d g h A := by
  simp only [source, cross_left, conn_add, quad, Palatini.bil_add_left, cOp, lin_add, cdiv_add,
    smul_add]
  exact add_add_add_comm ..

end

variable {I : Type}

lemma mod_arr (k : ℤ) (x : I → DW) :
    (lm k).Arr (modulate k ∘ x) (fun _ => x) :=
  fun _ => rfl

lemma mod_N (k l : ℤ) (f g : Ten DW) :
    N sd sd (modulate k ∘ f) (modulate l ∘ g) =
      modulate (k+l) ∘ N (kd k) (kd l) f g :=
  funext fun i => ((pure k l).N (lm_diff _) (lm_diff _) (mod_arr k f) (mod_arr l g)) i

lemma mod_Q (k l : ℤ) (f g : Ten DW) :
    Q sd sd sd (modulate k ∘ f) (modulate l ∘ g) =
      modulate (k+l) ∘ Q (kd k) (kd l) (kd (k+l)) f g :=
  funext fun i => ((pure k l).Q (lm_diff _) (lm_diff _) (lm_diff _)
    (mod_arr k f) (mod_arr l g)) i

lemma fundamental_eq (f : I → DW) :
    fundamental ∘ f = (modulate 1 ∘ f) + (modulate (-1) ∘ (star f)) := rfl

attribute [local irreducible] N Q

lemma fundamental_N (f : Ten DW) (i : ConnIx) :
    Second (N sd sd (fundamental ∘ f) (fundamental ∘ f) i)
      ((2 : ℝ) • Channel.mixed.N₂ f i) (Channel.same.N₂ f i) := by
  rw [fundamental_eq, N_square, mod_N, mod_N, mod_N]
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, ← map_smul]
  exact ⟨N (kd (-1)) (kd (-1)) (star f) (star f) i, rfl⟩

lemma fundamental_Q (f : Ten DW) (i : SymIx) :
    Second (Q sd sd sd (fundamental ∘ f) (fundamental ∘ f) i)
      ((2 : ℝ) • Channel.mixed.Q₂ f i) (Channel.same.Q₂ f i) := by
  rw [fundamental_eq, Q_square, mod_Q, mod_Q, mod_Q]
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, ← map_smul]
  simp only [Channel.Q₂, Channel.k, Channel.sign_same, Channel.sign_mixed, Channel.mate,
    show (1:ℤ)+1 = 2 from rfl, show (-1:ℤ) + -1 = -2 from rfl, add_neg_cancel]
  exact ⟨Q (kd (-1)) (kd (-1)) (kd (-2)) (star f) (star f) i, rfl⟩

lemma proj_N (s : Channel) (f : Ten DW) :
    (lp s.k).Arr (N sd sd (fundamental ∘ f) (fundamental ∘ f)) (fun _ => s.n₂ f) := by
  intro i
  refine ⟨(fundamental_N f i).loop, ?_⟩
  cases s
  · rw [Channel.k_same, (fundamental_N f i).proj_eq (by decide : (0:ℤ) ≤ 2),
      Channel.n₂, show Channel.same.weight = 1 from rfl, one_smul]
    rfl
  · rw [Channel.k_mixed, (fundamental_N f i).proj_eq le_rfl]
    rfl

lemma source_proj {k l m : ℤ} (he : m-l = k)
    (f : Ten DW) {h : Ten Space} {h' : Ten DW} {A : Conn Space} {A' : Conn DW}
    (hh : (lp k).Arr h (fun _ => h')) (ha : (lp k).Arr A (fun _ => A')) :
    (lp m).Arr (source sd sd (modulate l ∘ f) h A)
      (fun _ => source (kd l) (kd m) f h' A') := by
  have hf := mod_arr l f
  have cf := (lm_diff l).conn hf
  have p := mix he
  have cr := (p.bil momCoeff hf ha).add (p.symm.bil momCoeff hh cf)
  exact ((p.bil quadCoeff cf ha).smul _).add ((lp_diff m).cdiv (cr.lin invCoeff))

lemma lp_arr (k : ℤ) {x : I → Space} (hx : ∀ i, Loop (x i)) :
    (lp k).Arr x (fun _ => proj k ∘ x) :=
  fun i => ⟨hx i,rfl⟩

end Spectral

def fundMap : DW →ₗ[ℝ] Space where
  toFun := fundamental
  map_add' := fundamental_add
  map_smul' _ _ := fundamental_smul _ _

lemma fund_diff (u : DW) (i : Ix) :
    sd i (fundMap u) = fundMap (kd 1 i u) := by
  change sd i (fundamental _) = fundamental _
  rw [fundamental, fundamental, map_add, mod_diff, mod_diff, kd_starRelated rfl]

lemma sd_star (x : Space) (i : Ix) :
    sd i (star x) = star (sd i x) :=
  var_ext fun _ => by rw [part_sd, part_star, part_star, part_sd, Sm.diffOp_star]

lemma div_star (x : Ten Space) :
    hdiv sd (star x) = star (hdiv sd x) := by
  funext j
  simp only [hdiv, vdiv, Pi.star_apply, sd_star, star_sum]

lemma div_fund (f : Ten DW) (j : Ix) :
    hdiv sd (fundamental ∘ f) j = fundMap (hdiv (kd 1) f j) := by
  change hdiv sd (fundMap ∘ f) _ = _
  simp only [hdiv, vdiv, map_sum, Function.comp_apply, fund_diff]

lemma div_proj (k : ℤ) {x : Ten Space} (hx : ∀ i, Loop (x i)) (j : Ix) :
    proj k (hdiv sd x j) = hdiv (kd k) (proj k ∘ x) j :=
  ((Spectral.lp_diff k).hdiv (Spectral.lp_arr k hx) j).2

def realLoops : Submodule ℝ Space where
  carrier := {x | Loop x ∧ star x = x}
  zero_mem' := ⟨.zero, star_zero _⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, by rw [star_add, hx.2, hy.2]⟩
  smul_mem' r _ hx := ⟨hx.1.smul r, by rw [star_smul, hx.2, star_trivial]⟩

lemma loops_prod {x y : Space} (hx : x ∈ realLoops) (hy : y ∈ realLoops) :
    x * y ∈ realLoops :=
  ⟨hx.1.mul hy.1, by rw [star_mul, hx.2, hy.2, mul_comm]⟩

/-! ## Projected dynamics -/

open Raw Spectral

def field (h : Stress) (n : ℕ) (k : ℤ) : Ten DW :=
  proj k ∘ h n

structure Spectra (m : ℕ) (h : Stress) (f : Ten DW) : Prop where
  dynamics : Dynamics m h
  depth : 2 ≤ m
  lead : h 1 = fundamental ∘ f
  div : hdiv (kd 1) f = 0
  re_two (i : SymIx) : h 2 i ∈ realLoops
  loop_three (hm : 3 ≤ m) (i : SymIx) : Loop (h 3 i)

namespace Spectra

variable {m : ℕ} {h : Stress} {f : Ten DW}

lemma prior (hs : Spectra m h f) : Prior h 2 :=
  hs.dynamics.prior_two (funext fun j => by
    rw [hs.lead, div_fund, hs.div, Pi.zero_apply, map_zero, Pi.zero_apply])

lemma loop (hs : Spectra m h f) (i : SymIx) : Loop (h 2 i) :=
  (hs.re_two i).1

lemma real (hs : Spectra m h f) : star (h 2) = h 2 :=
  funext fun i => (hs.re_two i).2

lemma real_mean (hs : Spectra m h f) :
    star (field h 2 0) = field h 2 0 := by
  funext i
  change star (proj 0 (h 2 i)) = _
  have e := proj_star 0 (h 2 i)
  rw [(hs.re_two i).2, neg_zero] at e
  exact e.symm

lemma wave (hs : Spectra m h f) {n : ℕ} (hn : n ≤ m) (hp : Prior h n)
    (hl : ∀ i, Loop (h n i)) (k : ℤ) (j : Ix) :
    box (kd k) (hdiv (kd k) (field h n k) j) = 0 := by
  have t := lp_diff k
  have e := (t.box (t.hdiv (lp_arr k hl) j)).2
  rw [hs.dynamics.wave hn hp, map_zero] at e
  exact e.symm

lemma wave_two (hs : Spectra m h f) (k : ℤ) (j : Ix) :
    box (kd k) (hdiv (kd k) (field h 2 k) j) = 0 :=
  hs.wave hs.depth hs.prior hs.loop k j

lemma wave_three (hs : Spectra m h f) (hm : 3 ≤ m) (hp : Prior h 3) (j : Ix) :
    box (kd 1) (hdiv (kd 1) (field h 3 1) j) = 0 :=
  hs.wave hm hp (hs.loop_three hm) 1 j

attribute [local irreducible] N Q

private lemma two_coord (hs : Spectra m h f) {k : ℤ} (hk : 0 ≤ k) (i : SymIx) :
    P (kd k) (field h 2 k) i =
      -(if k = 0 then (2 : ℝ) • Channel.mixed.Q₂ f i else
        if k = 2 then Channel.same.Q₂ f i else 0) := by
  refine ((lp_diff k).P (lp_arr k hs.loop) i).2.symm.trans ?_
  rw [hs.dynamics.two hs.depth hs.prior, hs.lead, Pi.neg_apply, map_neg,
    (fundamental_Q f i).proj_eq hk]

lemma two (hs : Spectra m h f) (s : Channel) :
    P (kd s.k) (field h 2 s.k) = -(s.weight • s.Q₂ f) := by
  funext i
  cases s
  · rw [Channel.k_same, hs.two_coord (by decide), ite_eq_right (by decide), ite_eq_left rfl, Channel.weight,
      one_smul, Pi.neg_apply]
  · rw [Channel.k_mixed, hs.two_coord le_rfl, ite_eq_left rfl]
    rfl

lemma other (hs : Spectra m h f) {k : ℤ} (hk : 0 < k) (h2 : k ≠ 2) :
    P (kd k) (field h 2 k) = 0 := by
  funext i
  rw [hs.two_coord hk.le, ite_eq_right hk.ne', ite_eq_right h2, neg_zero, Pi.zero_apply]

lemma aux (hs : Spectra m h f) (s : Channel) :
    (lp s.k).Arr (auxTwo h) (fun _ => s.A₂ f (field h 2 s.k)) := by
  simp only [auxTwo, hs.lead, Channel.A₂, sub_eq_add_neg]
  exact ((lp_diff s.k).conn (lp_arr s.k hs.loop)).add (((proj_N s f).lin _).neg)

lemma three (hs : Spectra m h f) (hm : 3 ≤ m) (hp : Prior h 3) :
    P (kd 1) (field h 3 1) =
      -(Channel.mixed.src f (field h 2 0) + Channel.same.src f (field h 2 2)) := by
  funext i
  refine ((lp_diff 1).P (lp_arr 1 (hs.loop_three hm)) i).2.symm.trans ?_
  rw [hs.dynamics.three hm hp, hs.lead, fundamental_eq, source_left, Pi.neg_apply,
    Pi.neg_apply, Pi.add_apply, Pi.add_apply, map_neg, map_add]
  refine congrArg Neg.neg (congrArg₂ (· + ·) ?_ ?_)
  · rw [Channel.src, Channel.sign_mixed, neg_neg, Channel.mate, star_star]
    exact (source_proj (show 1 - 1 = Channel.mixed.k by rfl) f (lp_arr _ hs.loop) (hs.aux _) i).2
  · rw [Channel.src, Channel.sign_same, Channel.mate]
    exact (source_proj (show 1 - (-1) = Channel.same.k by rfl) (star f)
      (lp_arr _ hs.loop) (hs.aux _) i).2

lemma prior_full (hs : Spectra m h f) (hb : ∀ i, h 2 i ∈ band)
    (hz : hdiv (kd 0) (field h 2 0) = 0)
    (hw : hdiv (kd 2) (field h 2 2) = 0) :
    Prior h 3 := by
  refine prior_three hs.prior (funext fun j => band_zero ?_ ?_ ?_ ?_)
  · unfold hdiv vdiv
    exact band.sum_mem fun i _ => (((mem_band _).mp (hb (ix i j))).diff i).mem
  · exact congrFun (by rw [← div_star, hs.real] :
      star (hdiv sd (h 2)) = hdiv sd (h 2)) j
  · rw [div_proj 0 hs.loop, ← field, hz, Pi.zero_apply]
  · rw [div_proj 2 hs.loop, ← field, hw, Pi.zero_apply]

end Spectra

/-! ## With physical series -/

local notation "Z" => Ten ℂ

structure Matched (m : ℕ) (F : Frame) (A : Y → Z) (y : Y → ℝ)
    (U : Probe) (u h : Stress) (w : Ten DW) : Prop where
  hm : Match m F A y U
  depth : 2 ≤ m
  inner : Inner m F U u h
  first_eq (j : Bool) (i : SymIx) (x : Y) :
    part j (w i) x = first A y j x i

variable {m : ℕ} {F : Frame} {A : Y → Z} {y : Y → ℝ}
  {U : Probe} {u h : Stress} {w : Ten DW}

lemma fundamental_apply (x : DW) (j : Bool) (t : ℝ) (p : Y) :
    part j (fundamental x) (tx t p) =
      oscK 1 t * part j x p + star (oscK 1 t * part j x p) := by
  rw [fundamental, map_add, Sm.add_apply, mod_apply, mod_apply, part_star, Sm.star_apply,
    star_mul, star_oscK, mul_comm (oscK (-1) t)]

lemma lin_mem {R I J : Type} [Fintype I] [AddCommGroup R] [Module ℝ R]
    (S : Submodule ℝ R) {x : I → R} (hx : ∀ i, x i ∈ S) (L : J → I → ℝ) (j : J) :
    lin L x j ∈ S := by
  rw [lin, lin₀]
  exact S.sum_mem fun i _ => S.smul_mem _ (hx i)

namespace Matched

variable (g : Matched m F A y U u h w)
include g

lemma mode_eq (n : ℕ) (k : ℤ) (j : Bool) (i : SymIx) (x : Y) :
    part j (field u n k i) x = mode U j n k x i := by
  rw [field, Function.comp_apply, proj_part, Sm.pr_apply, mode, harmon]
  exact harm_congr (fun _ => g.inner.table.eqn ..) k

lemma lead_u : u 1 = fundamental ∘ w := by
  funext i
  refine space_ext fun j t x => ?_
  rw [g.inner.table.eqn, Function.comp_apply, fundamental_apply, g.first_eq]
  exact congrFun (g.hm.lead j t x) i

lemma lead_h : h 1 = fundamental ∘ lin (push F) w := by
  rw [g.inner.one, g.lead_u]
  exact funext fun i => (map_lin fundMap _ _ _).symm

lemma loops {n : ℕ} (hn : n ≤ m) (i : SymIx) : u n i ∈ realLoops := by
  constructor
  · intro j x t
    rw [g.inner.table.eqn, g.inner.table.eqn]
    exact congrArg _ (congrFun (g.hm.per j n hn x t) i)
  · refine var_ext fun j => Sm.ext fun x => ?_
    rw [part_star, Sm.star_apply, g.inner.table.eqn]
    simp

lemma spectra (hd : hdiv (kd 1) (lin (push F) w) = 0) :
    Spectra m h (lin (push F) w) := by
  have l := g.loops (le_trans (by decide : 1 ≤ 2) g.depth)
  refine ⟨g.inner.dynamics, g.depth, g.lead_h, hd, ?_, ?_⟩
  · intro i
    have d := g.inner.rem2 realLoops (fun i j => loops_prod (l i) (l j)) i
    exact (realLoops.sub_mem_iff_left (lin_mem _ (g.loops g.depth) _ i)).mp d
  · intro hm i
    have d := g.inner.rem3 realLoops (fun i j => loops_prod (l i) (g.loops g.depth j))
      (fun i j k => loops_prod (l i) (loops_prod (l j) (l k))) i
    exact ((realLoops.sub_mem_iff_left (lin_mem _ (g.loops hm) _ i)).mp d).1

lemma band_u (hb : FarTwo U) (i : SymIx) : u 2 i ∈ band := by
  rw [mem_band]
  change Second _ (field u 2 0 i) (field u 2 2 i)
  refine ⟨star (field u 2 2 i), space_ext fun j t x => ?_⟩
  simp only [map_add, Sm.add_apply, mod_apply, oscK_zero, one_mul, part_star, Sm.star_apply,
    g.mode_eq, g.inner.table.eqn]
  refine (congrFun (hb.modes j t x) i).trans ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul, star_oscK]
  rw [mul_comm (oscK (-2) t)]
  abel

lemma band_h (hb : FarTwo U) (i : SymIx) : h 2 i ∈ band := by
  refine (band.sub_mem_iff_left (lin_mem _ (g.band_u hb) _ i)).mp (g.inner.rem2 band ?_ i)
  intro i j
  rw [g.lead_u]
  exact (second_prod ..).mem

lemma rem2 {k : ℤ} (hk : 0 ≤ k) (S : Submodule ℝ DW)
    (step : ∀ i j, (if k = 0 then w i * star (w j) + star (w i) * w j else
      if k = 2 then w i * w j else 0) ∈ S)
    (l : SymIx) :
    field h 2 k l - lin (push F) (field u 2 k) l ∈ S := by
  rw [field, field, ← map_lin, Function.comp_apply, ← map_sub]
  refine g.inner.rem2 (S.comap (proj k)) ?_ l
  intro i j
  rw [g.lead_u, Submodule.mem_comap, Function.comp_apply, Function.comp_apply,
    (second_prod _ _).proj_eq hk]
  exact step i j

lemma rem2_zero {k : ℤ} (hk : 0 < k) (hn : k ≠ 2) :
    field h 2 k = lin (push F) (field u 2 k) := by
  funext i
  refine sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (g.rem2 hk.le ⊥ ?_ i))
  intro j l
  rw [ite_eq_right hk.ne', ite_eq_right hn]
  exact zero_mem _

lemma rem3 (S : Submodule ℝ DW)
    (mixed : ∀ i j, w i * field u 2 0 j + star (w i) * field u 2 2 j ∈ S)
    (cubic : ∀ i j k, w i * (w j * star (w k) + star (w j) * w k)
      + star (w i) * (w j * w k) ∈ S)
    (l : SymIx) :
    field h 3 1 l - lin (push F) (field u 3 1) l ∈ S := by
  rw [field, field, ← map_lin, Function.comp_apply, ← map_sub]
  refine g.inner.rem3 (S.comap (proj 1)) ?_ ?_ l
  · intro i j
    rw [g.lead_u, Submodule.mem_comap, Function.comp_apply, proj_square_mix]
    exact mixed i j
  · intro i j k
    simp only [g.lead_u, Submodule.mem_comap, Function.comp_apply]
    rw [proj_square_mix, (second_prod _ _).proj_eq le_rfl,
      (second_prod _ _).proj_eq (by decide : (0:ℤ) ≤ 2)]
    exact cubic i j k

end Matched

/-- Obtain a matched series, given smooth representatives of the first harmonic. -/
lemma matched [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI]
    (hm : Match m F A y U) (hd : 2 ≤ m)
    (hw : ∀ j i x, part j (w i) x = first A y j x i) :
    ∃ u h, Matched m F A y U u h w := by
  obtain ⟨u,h,t⟩ := inner hm
  exact ⟨u,h,hm,hd,t,hw⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc
