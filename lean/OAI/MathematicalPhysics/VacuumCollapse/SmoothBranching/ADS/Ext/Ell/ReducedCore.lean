module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorEllReducedArray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedWeight
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Forms
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Duo
public import Mathlib.Tactic.Module

/-!
# Picard: Some Banach-space tools

We work on Banach arrays to perform uniform Picard iterations and
obtain control of parameter derivatives without having to vary the
function spaces with the parameters.

* `exists_picard`: fixed point obtained by iteration and depending smoothly
  at the base parameter.
* `smooth_poly`: uniform estimates for small polynomial arcs under a smooth
  Banach space map.
* Spaces of arrays. Slots are samples for checking Hölder estimates. We use
  slots at all widths simultaneously; `Reads` records correctness of all the
  samples for a particular width. Packing these in gap grids (value and
  weighted finite difference) gives the correct norm.
* `Recovers`: a continuous linear solver on the whole array space. We realize
  it by Hahn–Banach extension from the linear Schwarzschild solutions.
* `repair`: canonical (chosen) actual solution field of the linear problem,
  without the Hölder exponent as a parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Engine.Solver

open Filter Set
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed

section
variable {P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma small_of_eventually {E : Type} [NormedAddCommGroup E] {p : E → Prop}
    (h : ∀ᶠ x in 𝓝 0, p x) : ∃ δ > 0, ∀ x, ‖x‖ ≤ δ → p x := by
  obtain ⟨δ,d,u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨δ,d,fun _ hx => u (by rwa [Metric.mem_closedBall, dist_zero_right])⟩

/-- Vanishing derivative in the last variable implies an arbitrarily
small Lipschitz constant in that variable. -/
theorem tiny_lip {f : P × X → Y} (hf : ContDiffAt ℝ ∞ f 0)
    (d : HasFDerivAt (fun x => f (0,x)) (0 : X →L[ℝ] Y) 0)
    {k : ℝ} (hk : 0 < k) :
    ∃ δ > 0, ∀ p : P, ‖p‖ ≤ δ → ∀ x y : X, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      ‖f (p,x) - f (p,y)‖ ≤ k * ‖x-y‖ := by
  have df := hf.hasStrictFDerivAt (by decide)
  have e : fderiv ℝ f 0 ∘L .inr ℝ P X = 0 :=
    (df.hasFDerivAt.comp 0 (f := ContinuousLinearMap.inr ℝ P X)
       (ContinuousLinearMap.inr ℝ P X).hasFDerivAt).unique d
  have hp := df.isLittleO.bound hk
  obtain ⟨δ,a,u⟩ := small_of_eventually hp
  refine ⟨δ,a,fun p b x y c d => ?_⟩
  have v := u ((p,x),(p,y)) (max_le (max_le b c) (max_le b d))
  have z : fderiv ℝ f 0 (0,x-y) = 0 := DFunLike.congr_fun e (x-y)
  rw [Prod.mk_sub_mk, sub_self, z, sub_zero] at v
  simpa [Prod.norm_def] using v

lemma smooth_lip {f : X → Y} (hf : ContDiffAt ℝ ∞ f 0) :
    ∃ δ > 0, ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      ‖f x - f y‖ ≤ C * ‖x-y‖ := by
  obtain ⟨K,s,h,l⟩ := (hf.hasStrictFDerivAt (by decide)).exists_lipschitzOnWith
  obtain ⟨δ,a,u⟩ := small_of_eventually (eventually_mem_set.mpr h)
  refine ⟨δ,a,max K 1,lt_max_of_lt_right zero_lt_one,fun x y b c => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (l.dist_le_mul _ (u x b) _ (u y c)).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)

structure Picard (f : P × X → X) (u : P → X) : Prop where
  smooth : ContDiffAt ℝ ∞ u 0
  zero : u 0 = 0
  eq_tendsto : ∀ᶠ p in 𝓝 (0 : P), f (p, u p) = u p ∧
    Tendsto (fun n => (fun x => f (p,x))^[n] 0) atTop (𝓝 (u p))
  small {q : P × X → Prop} : (∀ᶠ w in 𝓝 0, q w) →
    ∀ᶠ p in 𝓝 0, ∀ n, q (p,(fun x => f (p,x))^[n] 0)

lemma small_nhds {E : Type} [NormedAddCommGroup E] {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ x : E in 𝓝 0, ‖x‖ ≤ δ :=
  (eventually_mem_set.mpr (Metric.closedBall_mem_nhds (0 : E) h)).mono fun _ hx => by
    rwa [Metric.mem_closedBall, dist_zero_right] at hx

theorem exists_picard [CompleteSpace P] [CompleteSpace X] {f : P × X → X}
    (hf : ContDiffAt ℝ ∞ f 0) (z : f 0 = 0)
    (d : HasFDerivAt (fun x => f (0,x)) (0 : X →L[ℝ] X) 0) :
    ∃ u, Picard f u := by
  let g (w : P × X) := w.2 - f w
  have cg : ContDiffAt ℝ ∞ g 0 := contDiffAt_snd.sub hf
  have n : ∞ ≠ (0 : ℕ∞ω) := by decide
  have dg : HasFDerivAt (fun x => g (0,x)) (.id ℝ X) 0 := by
    simpa only [sub_zero] using! (hasFDerivAt_id (𝕜 := ℝ) (0 : X)).sub d
  have e : fderiv ℝ g 0 ∘L .inr ℝ P X = .id ℝ X :=
    ((cg.differentiableAt n).hasFDerivAt.comp 0 (f := ContinuousLinearMap.inr ℝ P X)
      (ContinuousLinearMap.inr ℝ P X).hasFDerivAt).unique dg
  have inv : (fderiv ℝ g 0 ∘L .inr ℝ P X).IsInvertible := ⟨.refl ℝ X,e.symm⟩
  let u := cg.implicitFunction n inv
  have z' : u 0 = 0 := cg.implicitFunction_apply_self n inv
  have cu : ContDiffAt ℝ ∞ u 0 := cg.contDiffAt_implicitFunction n inv
  have tu : Tendsto u (𝓝 0) (𝓝 0) := z' ▸ cu.continuousAt
  have fix : ∀ᶠ p in 𝓝 0, f (p,u p) = u p := by
    filter_upwards [cg.eventually_apply_implicitFunction n inv] with p h
    change u p - f (p,u p) = 0 - f 0 at h
    rw [z, sub_self, sub_eq_zero] at h
    exact h.symm
  let v (p : P) (k : ℕ) := (fun x => f (p,x))^[k] 0
  obtain ⟨δ,a,l⟩ := tiny_lip hf d (half_pos zero_lt_one)
  have b (p k) (h : ‖v p k - u p‖ ≤ (1/2)^k * ‖u p‖) :
      ‖v p k‖ ≤ 2 * ‖u p‖ := by
    rw [two_mul]
    exact (norm_le_norm_sub_add ..).trans
      (add_le_add (h.trans (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by norm_num) (by norm_num)))) le_rfl)
  have decay : ∀ᶠ p in 𝓝 0, ∀ k, ‖v p k - u p‖ ≤ (1/2)^k * ‖u p‖ := by
    filter_upwards [fix, small_nhds a, tu.eventually (small_nhds (half_pos a))]
      with p fp hp hu k
    induction k with
    | zero => simp [v]
    | succ k ih =>
      have d₁ := l p hp (v p k) (u p) ((b p k ih).trans (by linarith only [hu]))
        (hu.trans (half_le_self a.le))
      rw [fp] at d₁
      have eq : v p (k+1) = f (p,v p k) := Function.iterate_succ_apply' _ _ _
      rw [eq, pow_succ', mul_assoc]
      exact d₁.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  refine ⟨u,cu,z',?_,?_⟩
  · filter_upwards [fix,decay] with p fp hp
    refine ⟨fp, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have t : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have t' := t.mul_const ‖u p‖
    rw [zero_mul] at t'
    exact squeeze_zero (fun _ => norm_nonneg _) hp t'
  · intro q hq
    obtain ⟨r,rp,s⟩ := small_of_eventually hq
    filter_upwards [decay, small_nhds rp, tu.eventually (small_nhds (half_pos rp))]
      with p hp hr hu k
    exact s _ (max_le hr ((b p k (hp k)).trans (by linarith only [hu])))

/-! ## Polynomial arcs -/

private def primitive (y : Y) (b : ℕ → Y) : ℕ → Y
  | 0 => y
  | i+1 => ((i:ℝ)+1)⁻¹ • b i

private lemma primitive_deriv (n : ℕ) (y : Y) (b : ℕ → Y) (t : ℝ) :
    HasDerivAt (fun x => ∑ i ∈ Finset.range (n+1), x^i • primitive y b i)
      (∑ i ∈ Finset.range n, t^i • b i) t := by
  simp only [Finset.sum_range_succ', pow_zero, one_smul, primitive]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro i _
  have h := (hasDerivAt_pow (i+1) t).smul_const (((i:ℝ)+1)⁻¹ • b i)
  rw [smul_smul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
    mul_comm ((i:ℝ)+1), mul_inv_cancel_right₀ (by positivity)] at h
  exact h

omit [NormedSpace ℝ P] in
private lemma tube {q : P × ℝ → Prop} (h : ∀ t, ∀ᶠ z in 𝓝 (0,t), q z) :
    ∀ᶠ p in 𝓝 0, ∀ t, |t| ≤ 1 → q (p,t) := by
  obtain ⟨u,v,ou,_,hu,hv,e⟩ := generalized_tube_lemma
    (s := {(0:P)}) isCompact_singleton (t := Icc (-1:ℝ) 1) isCompact_Icc
    (isOpen_interior (s := {z | q z}))
    (by rintro ⟨_,t⟩ ⟨rfl : _ = _,_⟩; exact mem_interior_iff_mem_nhds.mpr (h t))
  filter_upwards [ou.eventually_mem (hu rfl)] with p hp t ht
  exact interior_subset (e ⟨hp,hv (abs_le.mp ht)⟩)

private lemma uniform_taylor (n : ℕ) {f : P × ℝ → Y}
    (hf : ∀ t, ContDiffAt ℝ ∞ f (0,t))
    {y : Y} (c : ∀ t, f (0,t) = y)
    {C} (hy : ‖y‖ < C) :
    ∀ᶠ p in 𝓝 0, ∃ a : ℕ → Y, (∀ i < n, ‖a i‖ ≤ C) ∧
      ∀ t, |t| ≤ 1 →
        ‖f (p,t) - ∑ i ∈ Finset.range n, t^i • a i‖ ≤ C * |t|^n := by
  induction n generalizing f y with
  | zero =>
    have h (t) : ∀ᶠ z in 𝓝 (0,t), ‖f z‖ < C :=
      (hf t).continuousAt.norm.eventually (gt_mem_nhds (by simpa only [c] using hy))
    filter_upwards [tube h] with p hp
    exact ⟨0, by simp, fun t ht => by simpa using (hp t ht).le⟩
  | succ n ih =>
    have cp : 0 < C := (norm_nonneg y).trans_lt hy
    let d (z : P × ℝ) := fderiv ℝ f z (0,1)
    have sd (t) : ContDiffAt ℝ ∞ d (0,t) :=
      ((hf t).fderiv_right le_rfl).clm_apply contDiffAt_const
    have hd (z : P × ℝ) (h : DifferentiableAt ℝ f z) :
        HasDerivAt (fun x => f (z.1,x)) (d z) z.2 :=
      h.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const ..).prodMk (hasDerivAt_id' _))
    have zd (t) : d (0,t) = 0 := by
      apply (hd _ ((hf t).differentiableAt (by decide))).unique
      simp only [c]
      exact hasDerivAt_const ..
    have h (t) : ∀ᶠ z in 𝓝 (0,t), ‖f z‖ < C ∧ DifferentiableAt ℝ f z :=
      ((hf t).continuousAt.norm.eventually (gt_mem_nhds (by simpa only [c] using hy))).and
        ((((hf t).of_le (show 1 ≤ _ by decide)).eventually (by decide)).mono fun _ hz =>
          hz.differentiableAt (by decide))
    filter_upwards [ih sd zd (by simpa), tube h] with p hpoly hp
    obtain ⟨b,bn,bb⟩ := hpoly
    let a := primitive (f (p,0)) b
    refine ⟨a,?_,fun t ht => ?_⟩
    · rintro (_|i) hi
      · exact (hp 0 (by simp)).1.le
      dsimp [a, primitive]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by simp))).trans (bn _ (Nat.lt_of_succ_lt_succ hi))
    · let R (x) := f (p,x) - ∑ i ∈ Finset.range (n+1), x^i • a i
      let R' x := d (p,x) - ∑ i ∈ Finset.range n, x^i • b i
      let s := Icc (- |t|) |t|
      have hr : ∀ x ∈ s, HasDerivWithinAt R (R' x) s x := fun x hx =>
        ((hd _ (hp x ((abs_le.mpr hx).trans ht)).2).sub (primitive_deriv ..)).hasDerivWithinAt
      have rz : R 0 = 0 := by
        simp [R, Finset.sum_range_succ', a, primitive]
      have hb : ∀ x ∈ s, ‖R' x‖ ≤ C * |t|^n := fun x hx =>
        (bb x ((abs_le.mpr hx).trans ht)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) n) cp.le)
      have est := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hr hb
        (show 0 ∈ s from abs_le.mp (by simp)) (show t ∈ s from abs_le.mp le_rfl)
      rw [rz, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_succ] at est
      exact est

lemma smooth_poly (n : ℕ) {f : X → Y} (hf : ContDiffAt ℝ ∞ f 0)
    {C} (hC : ‖f 0‖ < C) :
    ∃ ε > 0, ∀ p : ℕ → X, (∀ i ≤ n, ‖p i‖ ≤ ε) →
      ∃ q : ℕ → Y, (∀ i ≤ n, ‖q i‖ ≤ C) ∧
        ∀ t, |t| ≤ 1 →
          ‖f (crPoly n p t) - crPoly n q t‖ ≤ C * |t| ^ (n+1) := by
  let A (z : (Fin (n+1) → X) × ℝ) := ∑ i, z.2 ^ i.val • z.1 i
  have z (t : ℝ) : A (0,t) = 0 := by simp [A]
  have d (t : ℝ) : ContDiffAt ℝ ∞ (f ∘ A) (0,t) := by
    apply ContDiffAt.comp
    · rwa [z]
    · unfold A; fun_prop
  obtain ⟨ε,h,u⟩ := small_of_eventually
    (uniform_taylor (n+1) d (fun t => congrArg f (z t)) hC)
  refine ⟨ε,h,fun p hp => ?_⟩
  let v (i : Fin (n+1)) := p i
  obtain ⟨q,b,e⟩ := u v ((pi_norm_le_iff_of_nonneg h.le).mpr fun i =>
    hp i (Nat.le_of_lt_succ i.isLt))
  refine ⟨q,fun i hi => b i (Nat.lt_succ_of_le hi), fun t ht => ?_⟩
  rw [crPoly, ← Fin.sum_univ_eq_sum_range]
  exact e t ht

end

/-! ## Arrays in the weighted spaces -/

open scoped Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise InjectiveBox.Fast
sb_fix_matrix
open Ax Chart

abbrev Width := {h // GoodH h}
abbrev Exp := {α // Goodα α}

structure Patch where
  zone : Width → Zone
  ok : ∀ h, (zone h).OK

def outer : Patch := ⟨fun h => boltZ h 0, fun h => boltZ_ok h.property.1⟩
def inner : Patch := ⟨fun _ => wickZ, fun _ => wickZ_ok⟩

structure Slot (p : Patch) (α : Exp) where
  h : Width
  x : V 4
  y : V 4
  hx : x ∈ (p.zone h).set
  hy : y ∈ (p.zone h).set
  near : dist y x ≤ (p.zone h).l x / 64

variable {p : Patch} {α : Exp} {h : Width}

namespace Slot

variable (i : Slot p α)

def z := p.zone i.h
def r := i.z.r i.x
def l := i.z.l i.x
def w := i.z.w i.x
def σ := i.z.σ i.x
def top := i.z.top i.x

lemma ok : i.z.OK := p.ok i.h
lemma lp : 0 < i.l := i.ok.pos i.hx
lemma rp : 0 < i.r := i.ok.rpos i.hx
lemma wp : 0 < i.w := i.ok.wpos i.hx
lemma σp : 0 < i.σ := i.ok.σpos i.hx
lemma tp : 0 < i.top := i.ok.top_pos i.hx

def pt : Bool → V 4
  | false => i.x
  | true => i.y

lemma mem : ∀ b, i.pt b ∈ i.z.set
  | false => i.hx
  | true => i.hy

def diag (p : Patch) (α : Exp) (h : Width) (x) (hx : x ∈ (p.zone h).set) : Slot p α :=
  ⟨h,x,x,hx,hx,by rw [dist_self]; exact div_nonneg ((p.ok h).pos hx).le (by norm_num)⟩

end Slot

namespace Patch

variable (p : Patch) (α : Exp)

def grid : GapGrid (Slot p α) where
  gap i :=
    if i.y = i.x then 1 else (dist i.y i.x / i.l) ^ (α:ℝ)
  good i := by
    split
    · exact ⟨zero_lt_one,le_rfl⟩
    rename_i n
    exact ⟨Real.rpow_pos_of_pos (div_pos (dist_pos.mpr n) i.lp) _,
      Real.rpow_le_one (div_nonneg dist_nonneg i.lp.le)
        ((div_le_one i.lp).mpr (i.near.trans (div_le_self i.lp.le (by norm_num))))
        α.property.1.le⟩

abbrev Array (E : Type) [NormedAddCommGroup E] := (p.grid α).Space E

end Patch

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev read (i : Slot p α) (b : Bool) : p.Array α E →L[ℝ] E := (p.grid α).test i b

/-- Validation of an array against observations in the block at width h. -/
def Reads (h : Width) (a : p.Array α E) (f : V 4 → V 4 → E) :=
  ∀ i, i.h = h → ∀ b, read i b a = f i.x (i.pt b)

variable {a a' : p.Array α E} {f f' : V 4 → V 4 → E} {C : ℝ}

def Slot.sample (i : Slot p α) (f : V 4 → V 4 → E) : E × E :=
  (p.grid α).pack i (fun b => f i.x (i.pt b))

lemma sample_le (i : Slot p α) (h : i.z.Bound α C f) :
    ‖i.sample f‖ ≤ C := by
  rw [Slot.sample, GapGrid.norm_pack_le]
  refine ⟨h.bound _ i.hx,?_⟩
  change ‖f i.x i.y - f i.x i.x‖ ≤ _ * if _ then _ else _
  split
  · rename_i e; rw [e, sub_self, norm_zero, mul_one]; exact h.nonneg ⟨_,i.hx⟩
  · exact h.holder _ i.hx _ i.hy i.near

lemma Reads.sample (r : Reads h a f) (i) (hi : i.h = h) :
    i.sample f = a i := by
  have e : (fun b => f i.x (i.pt b)) = fun b => read i b a :=
    funext fun b => (r i hi b).symm
  rw [Slot.sample,e]
  exact (p.grid α).pack_test a i

lemma Reads.bound (r : Reads h a f) : (p.zone h).Bound α ‖a‖ f where
  bound x hx := by
    let i := Slot.diag p α h x hx
    exact (r i rfl false) ▸
      (norm_fst_le (a i)).trans (InjectiveBox.norm_apply_le a i)
  holder x hx y hy d := by
    by_cases e : y = x
    · rw [e, sub_self, norm_zero, dist_self, zero_div]
      positivity
    let i : Slot p α := ⟨h,x,y,hx,hy,d⟩
    have l : ‖i.sample f‖ ≤ ‖a‖ := (r.sample i rfl).symm ▸ InjectiveBox.norm_apply_le a i
    rw [Slot.sample, GapGrid.norm_pack_le] at l
    have w : (p.grid α).gap i = _ := ite_eq_right e
    rw [w] at l; exact l.2

lemma Reads.at_le (r : Reads h a f) {D}
    (bd : (p.zone h).Bound α D f) (i) (hi : i.h = h) :
    ‖a i‖ ≤ D := by
  subst h
  rw [← r.sample i rfl]
  exact sample_le i bd

def Thin (h : Width) (a : p.Array α E) := ∀ i, i.h ≠ h → a i = 0

omit [NormedSpace ℝ E] in
lemma Thin.sub (m : Thin h a) (n : Thin h a') : Thin h (a-a') := by
  intro i hi
  change a i - a' i = 0
  rw [m i hi, n i hi, sub_self]

lemma Reads.tight (r : Reads h a f) (m : Thin h a)
    (nn : 0 ≤ C) (bd : (p.zone h).Bound α C f) : ‖a‖ ≤ C := by
  apply InjectiveBox.norm_le nn
  intro i
  by_cases e : i.h = h
  · exact r.at_le bd i e
  · rwa [m i e, norm_zero]

lemma exists_Thin (bd : (p.zone h).Bound α C f) :
    ∃ a : p.Array α E, Reads h a f ∧ Thin h a := by
  let u (i : Slot p α) (b) := if i.h = h then f i.x (i.pt b) else 0
  let G := p.grid α
  have np : ∃ K, ∀ i, ‖G.pack i (u i)‖ ≤ K := by
    refine ⟨max C 0,fun i => ?_⟩
    by_cases e : i.h = h
    · simp only [u,e,ite_true]
      subst h
      exact (sample_le i bd).trans (le_max_left ..)
    · simp [GapGrid.pack, u, e]
  refine ⟨G.embed u, fun i hi b => (G.test_embed np i b).trans (ite_eq_left hi), fun i hi => ?_⟩
  suffices G.embed u i = (0 : p.Array α E) i from this
  apply G.point_eq
  intro b
  rw [G.test_embed np, map_zero]
  exact ite_eq_right hi

namespace Reads

lemma zero : Reads h (0 : p.Array α E) 0 := fun _ _ _ => map_zero _

lemma add (r : Reads h a f) (s : Reads h a' f') : Reads h (a+a') (f+f') := by
  intro i hi b
  rw [map_add, r i hi, s i hi]; rfl

lemma sub (r : Reads h a f) (s : Reads h a' f') : Reads h (a-a') (f-f') := by
  intro i hi b
  rw [map_sub, r i hi, s i hi]; rfl

lemma smul (r : Reads h a f) (k : ℝ) : Reads h (k • a) (k • f) := by
  intro i hi b
  rw [map_smul, r i hi]; rfl

lemma congr (r : Reads h a f)
    (e : ∀ x ∈ (p.zone h).set, ∀ y ∈ (p.zone h).set, f x y = f' x y) :
    Reads h a f' := by
  rintro i rfl b
  exact (r i rfl b).trans (e _ i.hx _ (i.mem b))

end Reads

/-! ## Input and output arrays -/

abbrev XBox (k : Rank) (α : Exp) :=
  outer.Array α (JetTwo k.R) × inner.Array α (JetTwo k.C)
abbrev YBox (k : Rank) (α : Exp) :=
  outer.Array α k.R × inner.Array α k.C

variable {k : Rank}

structure RX (h : Width) (x : XBox k α) (u : Pair k) : Prop where
  fst : Reads h x.1 ((outer.zone h).xQty u.1)
  snd : Reads h x.2 ((inner.zone h).xQty u.2)

structure RY (h : Width) (x : YBox k α) (u : Pair k) : Prop where
  fst : Reads h x.1 ((outer.zone h).yQty u.1)
  snd : Reads h x.2 ((inner.zone h).yQty u.2)

lemma wickTrim_nonempty : wickTrim.Nonempty := by
  refine ⟨vec4 0 1 0 0, ?_⟩
  change rho _ ≤ _
  norm_num [rho, srad, rad, sp, dotProduct, Fin.sum_univ_succ]

variable {u v : Pair k}

namespace RX

variable {x y : XBox k α}

def Padded (h : Width) (x : XBox k α) := Thin h x.1 ∧ Thin h x.2

lemma bound (r : RX h x u) : BBdX α h 0 ‖x‖ u :=
  ⟨r.fst.bound.mono (norm_fst_le x), r.snd.bound.mono (norm_snd_le x)⟩

lemma tight (r : RX h x u) (p : Padded h x) (b : BBdX α h 0 C u) :
    ‖x‖ ≤ C :=
  let n := Zone.Bound.nonneg b.snd wickTrim_nonempty
  max_le (r.fst.tight p.1 n b.fst) (r.snd.tight p.2 n b.snd)

lemma make (h : Width) (b : BBdX α h 0 C u) :
    ∃ x : XBox k α, RX h x u ∧ Padded h x ∧ ‖x‖ ≤ C := by
  obtain ⟨x,f,p⟩ := exists_Thin (p := outer) (h := h) (α := α) b.fst
  obtain ⟨y,g,q⟩ := exists_Thin (p := inner) (h := h) (α := α) b.snd
  have r : RX h (x,y) u := ⟨f,g⟩
  exact ⟨_, r, ⟨p,q⟩, r.tight ⟨p,q⟩ b⟩

lemma Padded.sub (p : Padded h x) (q : Padded h y) : Padded h (x-y) :=
  ⟨p.1.sub q.1,p.2.sub q.2⟩

lemma zero : RX h (0 : XBox k α) 0 := by
  constructor
  · refine Reads.zero.congr (fun _ _ _ _ => ?_)
    simp only [Prod.fst_zero, Zone.xQty, jetTwo_zero, Zone.scaled_zero, Pi.zero_apply]
  · refine Reads.zero.congr (fun _ _ _ _ => ?_)
    simp only [Prod.snd_zero, Zone.xQty, jetTwo_zero, Zone.scaled_zero, Pi.zero_apply]

lemma add (r : RX h x u) (s : RX h y v) (hu : BWeak k 0 u) (hv : BWeak k 0 v) :
    RX h (x+y) (u+v) := by
  constructor
  · refine (r.fst.add s.fst).congr fun _ _ _ hz => ?_
    have m := boltTrim_sub hz
    simp only [Pi.add_apply, Prod.fst_add, Zone.xQty, jetTwo_add (hu.cd _ m) (hv.cd _ m),
      Zone.scaled_add]
  · refine (r.snd.add s.snd).congr fun _ _ _ hz => ?_
    have m := wickTrim_sub hz
    simp only [Pi.add_apply, Prod.snd_add, Zone.xQty,
      jetTwo_add (hu.wick_cd _ m) (hv.wick_cd _ m), Zone.scaled_add]

lemma smul (r : RX h x u) (c : ℝ) : RX h (c • x) (c • u) := by
  constructor
  · refine (r.fst.smul c).congr (fun _ _ _ _ => ?_)
    simp only [Pi.smul_apply, Prod.smul_fst, Zone.xQty, jetTwo_smul, Zone.scaled_smul]
  · refine (r.snd.smul c).congr (fun _ _ _ _ => ?_)
    simp only [Pi.smul_apply, Prod.smul_snd, Zone.xQty, jetTwo_smul, Zone.scaled_smul]

lemma sub (r : RX h x u) (s : RX h y v) (hu : BWeak k 0 u) (hv : BWeak k 0 v) :
    RX h (x-y) (u-v) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact r.add (by simpa using s.smul (-1)) hu hv.neg

end RX

namespace RY

variable {x y : YBox k α}

lemma bound (r : RY h x u) : BBdY α h 0 ‖x‖ u :=
  ⟨r.fst.bound.mono (norm_fst_le x), r.snd.bound.mono (norm_snd_le x)⟩

lemma make (h : Width) (b : BBdY α h 0 C u) :
    ∃ x : YBox k α, RY h x u ∧ ‖x‖ ≤ C := by
  obtain ⟨x,f,p⟩ := exists_Thin (p := outer) (h := h) (α := α) b.fst
  obtain ⟨y,g,q⟩ := exists_Thin (p := inner) (h := h) (α := α) b.snd
  have n := Zone.Bound.nonneg b.snd wickTrim_nonempty
  exact ⟨(x,y), ⟨f,g⟩, max_le (f.tight p n b.fst) (g.tight q n b.snd)⟩

lemma zero : RY h (0 : YBox k α) 0 := by
  constructor
  · refine Reads.zero.congr (fun _ _ _ _ => ?_)
    simp only [Zone.yQty, Prod.fst_zero, Pi.zero_apply, smul_zero]
  · refine Reads.zero.congr (fun _ _ _ _ => ?_)
    simp only [Zone.yQty, Prod.snd_zero, Pi.zero_apply, smul_zero]

lemma add (r : RY h x u) (s : RY h y v) : RY h (x+y) (u+v) :=
  ⟨(r.fst.add s.fst).congr (fun _ _ _ _ => (smul_add ..).symm),
    (r.snd.add s.snd).congr (fun _ _ _ _ => (smul_add ..).symm)⟩

lemma smul (r : RY h x u) (c : ℝ) : RY h (c • x) (c • u) :=
  ⟨(r.fst.smul c).congr (fun _ _ _ _ => smul_comm ..),
    (r.snd.smul c).congr (fun _ _ _ _ => smul_comm ..)⟩

end RY

/-! ## Bounded linear solution map in arrays -/

def FinX (α : Exp) (u : Pair k) := ∃ C, BBdX α 1 0 C u

lemma FinX.at_width (fin : FinX α u) (h : Width) : ∃ C, BBdX α h 0 C u :=
  let ⟨_,b⟩ := fin
  ⟨_, b.shrink_h α.property.1.le h.property.1⟩

lemma RX.fin {x : XBox k α} (r : RX h x u) : FinX α u :=
  r.bound.to_one α.property.1.le h.property

def Estimate (k : Rank) (α : Exp) (C : ℝ) :=
  ∀ (h : Width) {u f : Pair k}, BOK k 0 u → BOK k 0 f → BEq k 0 u f → FinX α u →
    ∀ {D}, BBdY α h 0 D f → BBdX α h 0 (C*D) u

def Recovers (T : YBox k α →L[ℝ] XBox k α) :=
  ∀ {h u f}, BOK k 0 u → BOK k 0 f → BEq k 0 u f → FinX α u →
    ∀ {y}, RY h y f → RX h (T y) u

private def graph (h : Width) (y : YBox k α) (x : XBox k α) :=
  ∃ u f, BOK k 0 u ∧ BOK k 0 f ∧ BEq k 0 u f ∧ RY h y f ∧ RX h x u ∧ RX.Padded h x

omit [NormedSpace ℝ E] in
lemma Thin.add (m : Thin h a) (n : Thin h a') : Thin h (a+a') := by
  intro i hi
  change a i + a' i = 0
  rw [m i hi, n i hi, add_zero]

lemma Thin.smul (m : Thin h a) (c : ℝ) : Thin h (c • a) := by
  intro i hi
  change c • a i = 0
  rw [m i hi, smul_zero]

private lemma graph_bounded (est : Estimate k α C) :
    InjectiveBox.BoundedGraph (graph (k := k) (α := α) h) C where
  zero := ⟨0,0,.zero,.zero,.zero,.zero,.zero,fun _ _ => rfl,fun _ _ => rfl⟩
  add := by
    rintro _ _ _ _ ⟨_,_,u,f,e,y,x,p,q⟩ ⟨_,_,u',f',e',y',x',p',q'⟩
    exact ⟨_,_, u.add u', f.add f', e.add e' u.weak u'.weak, y.add y',
      x.add x' u.weak u'.weak, p.add p', q.add q'⟩
  smul := by
    rintro _ _ ⟨_,_,u,f,e,y,x,p,q⟩ c
    exact ⟨_,_, u.smul c, f.smul c, e.smul c, y.smul c, x.smul c, p.smul c, q.smul c⟩
  bound := by
    rintro _ _ ⟨_,_,u,f,e,y,x,p⟩
    exact x.tight p (est h u f e x.fin y.bound)

private lemma extend_proj [FiniteDimensional ℝ E]
    (nn : 0 ≤ C) (est : Estimate k α C)
    (π : XBox k α →L[ℝ] p.Array α E) (hπ : ∀ x, ‖π x‖ ≤ ‖x‖) :
    ∃ T : YBox k α →L[ℝ] p.Array α E, ∀ {h y x}, graph h y x →
      ∀ (i : Slot p α), i.h = h → T y i = π x i := by
  let R (i : Slot p α) y v := ∃ x, graph i.h y x ∧ π x i = v
  have b (i) : InjectiveBox.BoundedGraph (R i) C := by
    have g := graph_bounded (h := i.h) est
    constructor
    · exact ⟨_,g.zero,by rw [map_zero]; rfl⟩
    · rintro _ _ _ _ ⟨_,r,rfl⟩ ⟨_,s,rfl⟩
      exact ⟨_,g.add r s,by rw [map_add]; rfl⟩
    · rintro _ _ ⟨_,r,rfl⟩ c
      exact ⟨_,g.smul r c,by rw [map_smul]; rfl⟩
    · rintro _ _ ⟨_,r,rfl⟩
      exact (InjectiveBox.norm_apply_le ..).trans ((hπ _).trans (g.bound r))
  obtain ⟨T,g⟩ := InjectiveBox.extend_graphs R nn b
  exact ⟨T,by rintro _ _ _ r i rfl; exact g i _ _ ⟨_,r,rfl⟩⟩

lemma Reads.copy (r : Reads h a f) (e : ∀ i, i.h = h → a' i = a i) : Reads h a' f := by
  intro i hi b
  rw [← r i hi b]
  cases b
  · exact congrArg Prod.fst (e i hi)
  · change (a' i).1 + (p.grid α).gap i • (a' i).2 = _
    rw [e i hi]; rfl

theorem exists_recovers (nn : 0 ≤ C) (est : Estimate k α C) :
    ∃ T : YBox k α →L[ℝ] XBox k α, Recovers T := by
  obtain ⟨A,g⟩ := extend_proj (p := outer) nn est (.fst ..) norm_fst_le
  obtain ⟨B,l⟩ := extend_proj (p := inner) nn est (.snd ..) norm_snd_le
  refine ⟨A.prod B, fun {h u f} hu hf e fin {y} ry => ?_⟩
  obtain ⟨_,b⟩ := fin.at_width h
  obtain ⟨x,r,p,-⟩ := RX.make h b
  have q : graph h y x := ⟨u,f,hu,hf,e,ry,r,p⟩
  exact ⟨r.fst.copy (g q),r.snd.copy (l q)⟩

/-- A grade-independent choice of solution of the linear problem. -/
def repair (f : Pair k) : Pair k :=
  Classical.epsilon fun v => BOK k 0 v ∧ BEq k 0 v f ∧ ∃ α, FinX α v

/-- Uniform bounds from the linear Schwarzschild theory. -/
structure Linear (k : Rank) : Prop where
  estimate (α : Exp) : ∃ C, 0 ≤ C ∧ Estimate k α C

structure Shoot (k : Rank) : Prop where
  solve (α : Exp) {f : Pair k} : BOK k 0 f → (∃ C, BBdY α 1 0 C f) →
    ∃ u, BOK k 0 u ∧ BEq k 0 u f ∧ FinX α u

def full : Width := ⟨1,zero_lt_one,le_rfl⟩

lemma FinX.lower {β : Exp} (b : FinX α u) (le : (β : ℝ) ≤ α) : FinX β u :=
  let ⟨_,c⟩ := b
  ⟨_, c.lower β.property.1.le le⟩

lemma FinX.sub (b : FinX α u) (d : FinX α v) (m : BOK k 0 u) (n : BOK k 0 v) :
    FinX α (u-v) :=
  let ⟨_,s⟩ := b
  let ⟨_,t⟩ := d
  ⟨_,s.sub t m.weak n.weak⟩

omit [NormedSpace ℝ E] in
private lemma change_zero {Z : Zone} {q} (s : Z.Bound q 0 f) (r) : Z.Bound r 0 f := by
  refine ⟨s.bound,fun x hx y hy e => ?_⟩
  simpa only [zero_mul] using s.holder x hx y hy e

theorem repair_works (lin : Linear k) (p : Shoot k) {f : Pair k} (hf : BOK k 0 f)
    (bf : ∃ C, BBdY α 1 0 C f) :
    BOK k 0 (repair f) ∧ BEq k 0 (repair f) f ∧ FinX α (repair f) := by
  obtain ⟨u,m,e,b⟩ := p.solve α hf bf
  let v := repair f
  have good : BOK k 0 v ∧ BEq k 0 v f ∧ ∃ β, FinX β v :=
    Classical.epsilon_spec (show ∃ v, BOK k 0 v ∧ BEq k 0 v f ∧ ∃ β, FinX β v from
      ⟨u,m,e,α,b⟩)
  obtain ⟨n,d,β,c⟩ := good
  refine ⟨n,d,?_⟩
  rcases le_total (α : ℝ) β with l|l
  · exact c.lower l
  have r := d.sub e n.weak m.weak
  rw [sub_self] at r
  obtain ⟨_,_,est⟩ := lin.estimate β
  have z := est full (n.sub m) .zero r (c.sub (b.lower l) n m) (D := 0) .zero
  rw [mul_zero] at z
  have y : BBdX α 1 0 0 (v-u) := ⟨change_zero z.fst _, change_zero z.snd _⟩
  obtain ⟨_,x⟩ := b
  have w := y.add x (n.weak.sub m.weak) m.weak
  rw [sub_add_cancel] at w
  exact ⟨_,w⟩

theorem Recovers.repair {T : YBox k α →L[ℝ] XBox k α} (R : Recovers T) (lin : Linear k) (p : Shoot k)
    {f : Pair k} (hf : BOK k 0 f) {y} (ry : RY h y f) :
    BOK k 0 (repair f) ∧ BEq k 0 (repair f) f ∧ RX h (T y) (repair f) :=
  let ⟨m,e,b⟩ := repair_works lin p hf (ry.bound.to_one α.property.1.le h.property)
  ⟨m,e,R m hf e b ry⟩

end Engine.Solver
end

/-!
# Variation: Variations of the state polynomials

Two algebraic features of the reduced operators are useful for nonlinear estimates:
affineness in all second derivatives and the exact linearization at the background.
The calculations are on all states; no integrability or symmetry assumed.
-/

section
namespace Reduced

open scoped Matrix Matrix.Norms.Elementwise ContDiff

variable {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-! ## Affineness in Hessians -/

def blend {E : Type} [AddCommGroup E] [Module ℝ E] (t : ℝ) (x y : E) :=
  t • x + (1-t) • y

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] (t : ℝ)

lemma blend_self (x : E) : blend t x x = x := by simp [blend, ← add_smul]

lemma blend_zero (x y : E) : blend 0 x y = y := by simp [blend]

lemma blend_one (x y : E) : blend 1 x y = x := by simp [blend]

lemma map_blend {L : Type} [FunLike L E F] [LinearMapClass L ℝ E F]
    (l : L) (x y : E) :
    l (blend t x y) = blend t (l x) (l y) := by rw [blend,blend,map_add,map_smul,map_smul]

lemma blend_add_blend (x y u v : E) :
    blend t x y + blend t u v = blend t (x+u) (y+v) := by
  simp only [blend, smul_add]
  exact add_add_add_comm ..

lemma blend_sub_blend (x y u v : E) :
    blend t x y - blend t u v = blend t (x-u) (y-v) := by
  simp only [blend, smul_sub]
  abel

lemma smul_blend (s : ℝ) (x y : E) :
    s • blend t x y = blend t (s • x) (s • y) := by
  rw [blend,blend,smul_add,smul_comm s t,smul_comm s (1-t)]

end

/-- Agree at orders 0,1. -/
def Level {E : Type} (x y : State ι E) := x.1 = y.1 ∧ x.2.1 = y.2.1

omit [Fintype ι] [DecidableEq ι] in
lemma Level.add {E : Type} [AddCommGroup E] {x y : State ι E} (h : Level x y) (g) :
    Level (g + x) (g + y) :=
  ⟨congrArg (g.1 + ·) h.1, congrArg (g.2.1 + ·) h.2⟩

omit [Fintype ι] [DecidableEq ι] in
lemma Level.blend {E : Type} [AddCommGroup E] [Module ℝ E] {x y : State ι E}
    (h : Level x y) (t) :
    Level (Reduced.blend t x y) x :=
  ⟨show Reduced.blend t x.1 y.1 = _ by rw [h.1,blend_self],
   show Reduced.blend t x.2.1 y.2.1 = _ by rw [h.2,blend_self]⟩

private def affineTest : Grade (fun _ : ℝ => 𝕜) where
  ok p f := (p ≤ 1 → ∀ t u, f t = f u) ∧
    (p ≤ 2 → ∀ t, f t = blend t (f 1) (f 0))
  zero _ := ⟨fun _ _ _ => rfl, fun _ _ => (blend_self ..).symm⟩
  one := ⟨fun _ _ _ => rfl, fun _ _ => (blend_self ..).symm⟩
  half := ⟨fun _ _ _ => rfl, fun _ _ => (blend_self ..).symm⟩
  add a b := ⟨fun h t u => congrArg₂ _ (a.1 h t u) (b.1 h t u),
    fun h t => by dsimp only; rw [a.2 h t,b.2 h t,blend_add_blend]⟩
  neg a := ⟨fun h t u => congrArg _ (a.1 h t u),
    fun h t => by dsimp only; rw [a.2 h t]; simp only [blend, neg_add, smul_neg]⟩
  mul {p q} _ _ := by
    intro a b
    refine ⟨fun h t u => congrArg₂ _ (a.1 (by omega) t u) (b.1 (by omega) t u), ?_⟩
    intro h t
    dsimp only
    by_cases hp : p ≤ 1
    · rw [b.2 (by omega) t,a.1 hp 1 t,a.1 hp 0 t]
      simp only [blend,mul_add,mul_smul_comm]
    · rw [a.2 (by omega) t,b.1 (by omega) 1 t,b.1 (by omega) 0 t]
      simp only [blend,add_mul,smul_mul_assoc]

private lemma ft_const {p : ℕ} {f : ℝ → 𝕜} {x} (h : ∀ t, f t = x) :
    affineTest.ok p f :=
  ⟨fun _ _ _ => (h _).trans (h _).symm, fun _ t => by rw [h t,h 1,h 0,blend_self]⟩

private lemma ft_top (x y : 𝕜) : affineTest.ok 2 (fun t => blend t x y) :=
  ⟨by omega, fun _ _ => by simp only [blend_one,blend_zero]⟩

private lemma ft_metric {g g' : MS ι 𝕜} (h : Level g g') :
    affineTest.OnMetric 1 (fun t => blend t g g') := by
  refine ⟨⟨fun i j => ?_, fun i j k => ?_, fun i j k l => ft_top _ _⟩, fun i j => ?_⟩
  · exact ft_const (fun t => congrArg (fun m => m i j) (h.blend t).1)
  · exact ft_const (fun t => congrArg (fun v => v i j k) (h.blend t).2)
  · exact ft_const (fun t => congrArg (fun m => m⁻¹ i j) (h.blend t).1)

lemma redForm_blend {g g' : MS ι 𝕜} (h : Level g g') (t : ℝ) (b : MS ι 𝕜) :
    redForm (blend t g g') b = blend t (redForm g b) (redForm g' b) := by
  have hb : Level b b := ⟨rfl,rfl⟩
  ext i j
  have e := (affineTest.redForm (ft_metric h) (ft_metric hb) i j).2 le_rfl t
  simp only [blend_one,blend_zero,blend_self] at e
  exact e

lemma vecForm_blend {g g' : MS ι 𝕜} (h : Level g g') (t : ℝ)
    {v v' : VS ι 𝕜} (j : Level v v') :
    vecForm (blend t g g') (blend t v v') = blend t (vecForm g v) (vecForm g' v') := by
  have hv : affineTest.OnVS 1 0 (fun t => blend t v v') :=
    ⟨fun i => ft_const (fun t => congrFun (j.blend t).1 i),
     fun i k => ft_const (fun t => congrFun (congrFun (j.blend t).2 i) k),
     fun _ _ _ => ft_top _ _⟩
  funext i
  have e := (affineTest.vecForm (ft_metric h) hv i).2 le_rfl t
  simp only [blend_one,blend_zero] at e
  exact e

/-! ## Derivative -/

open EE (duo duoM)
open scoped DualNumber

private abbrev FieldAt (𝕜 : Type) : Option ℝ → Type
  | none => 𝕜[ε]
  | some _ => 𝕜

private instance : ∀ i, CommRing (FieldAt 𝕜 i)
  | none => inferInstanceAs (CommRing 𝕜[ε])
  | some _ => inferInstanceAs (CommRing 𝕜)

private instance : ∀ i, Algebra ℚ (FieldAt 𝕜 i)
  | none => inferInstanceAs (Algebra ℚ 𝕜[ε])
  | some _ => inferInstanceAs (Algebra ℚ 𝕜)

private def diffTest : Grade (FieldAt 𝕜) where
  ok _ f := let c : 𝕜[ε] := f none
            let a : ℝ → 𝕜 := fun x => f x
            c.fst = a 0 ∧ HasDerivAt a c.snd 0
  zero _ := ⟨rfl, hasDerivAt_const _ (0:𝕜)⟩
  one := ⟨rfl, hasDerivAt_const _ (1:𝕜)⟩
  half := ⟨rfl, hasDerivAt_const _ (EE.half:𝕜)⟩
  add a b := ⟨congrArg₂ _ a.1 b.1, HasDerivAt.add a.2 b.2⟩
  neg a := ⟨congrArg _ a.1, HasDerivAt.neg a.2⟩
  mul a b := by
    refine ⟨congrArg₂ _ a.1 b.1, ?_⟩
    have e := HasDerivAt.mul a.2 b.2
    dsimp only at a b
    rw [add_comm, ← a.1, ← b.1] at e
    exact e

private lemma line_inv (g h : Mx ι 𝕜) (d : g.det ≠ 0) :
    HasDerivAt (fun t : ℝ => (g + t • h)⁻¹) (EE.linInv g⁻¹ h) 0 := by
  let A (t : ℝ) := g + t • h
  have ca : ContDiffAt ℝ 1 A 0 := by unfold A; fun_prop
  have da : (A 0).det ≠ 0 := by simpa [A] using d
  let L : Mx ι 𝕜 →ₗ[ℝ] Mx ι 𝕜 :=
    ⟨⟨fun u => u*h*g⁻¹, fun x y => by rw [add_mul, add_mul]⟩,
     fun c x => by change (c • x)*_*_ = _; rw [smul_mul_assoc, smul_mul_assoc]; rfl⟩
  have m : DifferentiableAt ℝ (fun t => L (A t)⁻¹) 0 :=
    L.toContinuousLinearMap.differentiableAt.comp 0
      ((contDiffAt_inv_mx ca da).differentiableAt one_ne_zero)
  have hm := (hasDerivAt_const _ g⁻¹).sub ((hasDerivAt_id' _).smul m.hasDerivAt)
  simp only [zero_smul, one_smul, zero_add, A, add_zero, zero_sub] at hm
  refine hm.congr_of_eventuallyEq ?_
  filter_upwards [(contDiffAt_det ca).continuousAt.eventually_ne da] with t ht
  change (A t)⁻¹ = g⁻¹ - t • ((A t)⁻¹*h*g⁻¹)
  rw [← smul_mul_assoc, ← mul_smul_comm, show t • h = A t - g by simp [A],
    mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht), sub_mul, one_mul,
    mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d), mul_one,
    sub_sub_cancel]

private def bridge (f : ℝ → Mx ι 𝕜) (x y : Mx ι 𝕜) :
    ∀ a, Mx ι (FieldAt 𝕜 a)
  | none => duoM x y
  | some t => f t

omit [DecidableEq ι] in
private lemma md_iff {f : ℝ → Mx ι 𝕜} {x : Mx ι 𝕜} :
    HasDerivAt f x 0 ↔ ∀ i j, HasDerivAt (fun t => f t i j) (x i j) 0 := by
  exact (show HasDerivAt (fun t i j => f t i j) (fun i j => x i j) 0 ↔
      ∀ i j, HasDerivAt (fun t => f t i j) (x i j) 0 by simp only [hasDerivAt_pi])

omit [DecidableEq ι] in
private lemma dt_bridge {f : ℝ → Mx ι 𝕜} {x y}
    (e : f 0 = x) (d : HasDerivAt f y 0) :
    diffTest.mx 0 (bridge f x y) :=
  fun i j => ⟨congrArg (fun m => m i j) e.symm, md_iff.mp d i j⟩

private lemma dline {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x y : X) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x

private lemma line_ric (g v : MS ι 𝕜) (d : g.1.det ≠ 0) :
    HasDerivAt (fun t : ℝ => EE.ricci (g.1 + t • v.1)⁻¹
      (g.2.1 + t • v.2.1) g.2.2)
      (EE.linRicci g.1⁻¹ g.2.1 g.2.2 v.1 v.2.1 0) 0 := by
  let dg a i := bridge (fun t => g.2.1 i + t • v.2.1 i) (g.2.1 i) (v.2.1 i) a
  let dd a i j := bridge (fun _ => g.2.2 i j) (g.2.2 i j) 0 a
  refine md_iff.mpr fun i j => ?_
  have c := (diffTest.ricci (p := 0) (dg := dg) (ddg := dd)
    (dt_bridge (x := g.1⁻¹) (by simp) (line_inv _ v.1 d))
    (fun _ => dt_bridge (by simp) (dline ..))
    (fun _ _ => dt_bridge rfl (hasDerivAt_const ..)) i j).2
  have eq := EE.ricci_duo g.1⁻¹ g.2.1 g.2.2 v.1 v.2.1 0
  have w := congrArg (fun m => (m i j).snd) eq
  rw [EE.duoM_apply,EE.duo_snd] at w
  exact w ▸ c

/-- A grading that keeps track of leading terms to order one. -/
private def lead : Grade (fun _ : Option ℝ => 𝕜) where
  ok p f :=
    (p = 0 → f (some 0) = f none ∧ DifferentiableAt ℝ (fun x : ℝ => f x) 0) ∧
    (p = 1 → f (some 0) = 0 ∧ HasDerivAt (fun x : ℝ => f x) (f none) 0)
  zero _ := ⟨fun _ => ⟨rfl,differentiableAt_const _⟩,fun _ => ⟨rfl,hasDerivAt_const ..⟩⟩
  one := ⟨fun _ => ⟨rfl,differentiableAt_const _⟩, by omega⟩
  half := ⟨fun _ => ⟨rfl,differentiableAt_const _⟩, by omega⟩
  add a b := ⟨fun h => ⟨congrArg₂ _ (a.1 h).1 (b.1 h).1, (a.1 h).2.add (b.1 h).2⟩,
    fun h => ⟨by simp only [(a.2 h).1,(b.2 h).1,add_zero], (a.2 h).2.add (b.2 h).2⟩⟩
  neg a := ⟨fun h => ⟨congrArg _ (a.1 h).1, (a.1 h).2.neg⟩,
    fun h => ⟨by simp only [(a.2 h).1,neg_zero], (a.2 h).2.neg⟩⟩
  mul {p q f g} a b := by
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
      exact ⟨congrArg₂ _ (a.1 rfl).1 (b.1 rfl).1,(a.1 rfl).2.mul (b.1 rfl).2⟩
    · intro h
      rcases (show p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · obtain ⟨e,d⟩ := a.1 rfl
        obtain ⟨e',d'⟩ := b.2 rfl
        exact ⟨by simp only [e',mul_zero],by
          simpa only [e,e',mul_zero,zero_add] using! d.hasDerivAt.mul d'⟩
      · obtain ⟨e,d⟩ := a.2 rfl
        obtain ⟨e',d'⟩ := b.1 rfl
        exact ⟨by simp only [e,zero_mul],by
          simpa only [e,e',zero_mul,add_zero] using! d.mul d'.hasDerivAt⟩

private lemma lead_const (x : 𝕜) : lead.ok 0 (fun _ => x) :=
  ⟨fun _ => ⟨rfl,differentiableAt_const _⟩, by omega⟩

private def high {X : Type} [SMul ℝ X] (x : X) : Option ℝ → X
  | none => x
  | some t => t • x

private def lowPath {X : Type} [SMul ℝ X] [Add X] (x y : X) : Option ℝ → X
  | none => x
  | some t => x + t • y

private lemma lead_top {p : Option ℝ → 𝕜}
    (e : ∀ t : ℝ, p t = t • p none) :
    lead.ok 1 p := by
  refine ⟨by omega,fun _ => ⟨by rw [e,zero_smul],?_⟩⟩
  rw [funext e]
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (p none))

omit [DecidableEq ι] in
private lemma lead_d {p : Option ℝ → Mx ι 𝕜} {m}
    (e : p (some 0) = p none) (d : HasDerivAt (fun t : ℝ => p t) m 0) :
    lead.mx 0 p :=
  fun i j => ⟨fun _ => ⟨congrArg (fun x => x i j) e, (md_iff.mp d i j).differentiableAt⟩,
    by omega⟩

omit [DecidableEq ι] in
private lemma lead_result {p : Option ℝ → Mx ι 𝕜}
    (h : lead.mx 1 p) : HasDerivAt (fun t : ℝ => p t) (p none) 0 :=
  md_iff.mpr fun i j => ((h i j).2 rfl).2

lemma line_redForm (g v : MS ι 𝕜) (d : g.1.det ≠ 0) :
    HasDerivAt (fun t : ℝ => redForm (g + t • v) g)
      ((-1/2:ℝ) • waveForm g v) 0 := by
  have u : lead.mx 0 (fun a => (lowPath g.1 v.1 a)⁻¹) :=
    lead_d (by simp [lowPath]) (line_inv _ _ d)
  have hb : lead.OnMetric 0 (fun _ => g) :=
    ⟨⟨fun _ _ => lead_const _,fun _ _ _ => lead_const _,fun _ _ _ _ => lead_const _⟩,
      fun _ _ => lead_const _⟩
  have s := lead_result (lead.sGauge (q := 1)
    (dg := lowPath g.2.1 v.2.1) (h := high v.1) (dh := high v.2.1)
    u (fun _ => lead_d (by simp [lowPath]) (dline ..)) hb
    (fun _ _ => lead_top (fun _ => rfl)) (fun _ _ _ => lead_top (fun _ => rfl)))
  have t := lead_result (lead.tr_mx (r := 1) (ddg := high v.2.2) u
    (fun _ _ _ _ => lead_top (fun _ => rfl)))
  simp only [lowPath, high] at s t
  have c := ((line_ric g v d).fun_sub s).fun_sub (t.const_smul (EE.half : 𝕜))
  have hh : algebraMap ℝ 𝕜 (-1/2) = -EE.half := by rw [map_div₀,map_neg,map_one,map_ofNat]; simp [EE.half,neg_div]
  have hm : (-EE.half : 𝕜) * -2 = 1 := by rw [neg_mul_neg,mul_two,EE.half_add_half]
  rw [← algebraMap_smul 𝕜, hh, waveForm, waveLower, smul_add, smul_smul, hm, one_smul,
    neg_smul, add_comm, ← sub_eq_add_neg]
  apply c.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro i
  simp only [redForm,redLower, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    add_sub_cancel_left, Pi.smul_apply, tr_add, smul_add]
  abel

end Reduced
end

/-!
# Core: Rescaling the nonlinear residual

We seek both an equation on metrics (the reduced system) and estimates
on the gauge covector; we take a product with a vector equation to get
the estimates in a similar format.

This file gives the two equations, schematically

* reduced Ricci of background plus perturbation (subtracting background),
  plus source = 0,
* covector operator at that metric plus vector source = 0.

Sources here are abstract terms up to first order. A local equation becomes
"Schwarzschild linear operator = residual", with both sides in stored
components rather than physical components. The local formulas include
frame changes.

`core` gives that residual on states. With dilation of coordinates understood
already, two further rescalings are needed:

* Gain weight at infinity, scaling the whole perturbation by a decay factor.
* Allow **discounted** second derivatives near prospective concentration.
  One can see the formulas extend smoothly to discount factor zero because
  all terms are jointly affine in all second derivatives and sources.

The smooth point operator incorporating these factors is `normal`.
-/

namespace Engine.Solver

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise ContDiff Topology
open scoped InjectiveBox.Fast
sb_fix_matrix
set_option synthInstance.maxSize 512 -- large spaces of arrays and jets

open Ax Chart Reduced Filter

abbrev Mat4 (𝕜 : Type) := Mx (Fin 4) 𝕜
abbrev Vec4 (𝕜 : Type) := Vec (Fin 4) 𝕜
abbrev MJ (𝕜 : Type) := JetTwo (Mat4 𝕜)
abbrev VJ (𝕜 : Type) := JetTwo (Vec4 𝕜)

variable {𝕜 Z : Type} [RCLike 𝕜]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev TwoX (𝕜 : Type) := MJ 𝕜 × VJ 𝕜
abbrev TwoY (𝕜 : Type) := Mat4 𝕜 × Vec4 𝕜

/- Instance synthesis shortcuts for the Banach spaces in use. -/

namespace Hot
variable {X : Type} [NormedAddCommGroup X]
@[reducible] scoped instance (priority := 2000) : Zero X := by infer_instance
@[reducible] scoped instance (priority := 2000) : Neg X := by infer_instance
@[reducible] scoped instance (priority := 2000) : Add X := by infer_instance
@[reducible] scoped instance (priority := 2000) : Sub X := by infer_instance
@[reducible] scoped instance (priority := 2000) : Norm X := by infer_instance
@[reducible] scoped instance (priority := 2000) : Dist X := by infer_instance
@[reducible] scoped instance (priority := 2000) : TopologicalSpace X := by infer_instance
@[reducible] scoped instance (priority := 2000) : UniformSpace X := by infer_instance

@[reducible] scoped instance (priority := 2000) : NormedAddCommGroup (JetTwo X) :=
  by infer_instance
variable [NormedSpace ℝ X]
@[reducible] scoped instance (priority := 2000) : NormedSpace ℝ (JetTwo X) :=
  by infer_instance
scoped instance (priority := 2000) [FiniteDimensional ℝ X] :
    FiniteDimensional ℝ (JetTwo X) :=
  by infer_instance

@[reducible] scoped instance (priority := 2000) : NormedAddCommGroup (TwoX 𝕜) :=
  by infer_instance
@[reducible] scoped instance (priority := 2000) : NormedSpace ℝ (TwoX 𝕜) :=
  by infer_instance
scoped instance (priority := 2000) : FiniteDimensional ℝ (TwoX 𝕜) :=
  by infer_instance

@[reducible] scoped instance (priority := 2000) : NormedAddCommGroup (TwoY 𝕜) :=
  by infer_instance
@[reducible] scoped instance (priority := 2000) : NormedSpace ℝ (TwoY 𝕜) :=
  by infer_instance
scoped instance (priority := 2000) : FiniteDimensional ℝ (TwoY 𝕜) :=
  by infer_instance

end Hot

open scoped Hot

/-- Abstract source terms in the two equations. Linear in the last argument
and depending on metric through first order. -/
structure Load (𝕜 Z : Type) [RCLike 𝕜] [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  get : ℝ → MJ 𝕜 → Z → TwoY 𝕜
  linear r m : IsLinearMap ℝ (get r m)
  level (r) {m n} : Level m n → get r m = get r n
  smooth r m z : m.1.det ≠ 0 →
    ContDiffAt ℝ ∞ (fun x : ℝ × MJ 𝕜 × Z => get x.1 x.2.1 x.2.2) (r,m,z)
  dilation {r : ℝ} (hr : r ≠ 0) (m z) :
    get r⁻¹ (scale r m) z = get 1 m z

variable {E F A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma Load.smooth_get (s : Load 𝕜 Z) {t : A} {r : A → ℝ} {g : A → MJ 𝕜} {z : A → Z}
    (r' : ContDiffAt ℝ ∞ r t) (g' : ContDiffAt ℝ ∞ g t) (z' : ContDiffAt ℝ ∞ z t)
    (d : (g t).1.det ≠ 0) : ContDiffAt ℝ ∞ (fun t => s.get (r t) (g t) (z t)) t :=
  (s.smooth (r t) (g t) (z t) d).comp (f := fun x => (r x, g x, z x)) t (r'.prodMk (g'.prodMk z'))

/-- Equations in physical components; zero at a solution. -/
def problem (s : Load 𝕜 Z) (r : ℝ) (b : MJ 𝕜) (x : TwoX 𝕜) (z : Z) : TwoY 𝕜 :=
  (redForm (b+x.1) b - redForm b b, vecForm (b+x.1) x.2) + s.get r (b+x.1) z

/-- Schwarzschild linearizations. -/
def tangent (b : MJ 𝕜) (x : TwoX 𝕜) : TwoY 𝕜 :=
  (LC .m b x.1, LC .v b x.2)

/-- Background and changes of component. `give` transforms stored variations
to physical variations; `save` transforms physical equation back to stored
components, with the first component multiplied by 2 and the second by −1. -/
abbrev Coef (𝕜 : Type) [RCLike 𝕜] :=
  (MJ 𝕜 × MJ 𝕜) × ℝ × (TwoX 𝕜 →L[ℝ] TwoX 𝕜) × (TwoY 𝕜 →L[ℝ] TwoY 𝕜)

abbrev Coef.bg0 (d : Coef 𝕜) := d.1.1
abbrev Coef.bg (d : Coef 𝕜) := d.1.2
abbrev Coef.rate (d : Coef 𝕜) := d.2.1
abbrev Coef.give (d : Coef 𝕜) := d.2.2.1
abbrev Coef.save (d : Coef 𝕜) := d.2.2.2

def weights : TwoY 𝕜 →L[ℝ] TwoY 𝕜 :=
  ((2:ℝ) • ContinuousLinearMap.fst ..).prod (-ContinuousLinearMap.snd ..)

lemma weights_apply (y : TwoY 𝕜) :
    weights y = ((2:ℝ) • y.1, -y.2) := rfl

/-- Local residual. Inputs are states, data, and source values. The
equation reads `tangent = core`. -/
def core (s : Load 𝕜 Z) (d : Coef 𝕜) (xz : TwoX 𝕜 × Z) : TwoY 𝕜 :=
  tangent d.bg0 xz.1 + d.save (problem s d.rate d.bg (d.give xz.1) xz.2)

variable (s : Load 𝕜 Z)

lemma linear_tangent (b : MJ 𝕜) : IsLinearMap ℝ (tangent b) := by
  constructor
  · intro x y; simp [tangent]
  · intro t x; simp [tangent]

lemma problem_zero (b : MJ 𝕜) (r) : problem s r b 0 0 = 0 := by
  simp only [problem,Prod.fst_zero,Prod.snd_zero,add_zero,sub_self,
    (linear_vecForm b).map_zero,(s.linear _ _).map_zero]
  rfl

lemma core_zero (d : Coef 𝕜) : core s d 0 = 0 := by
  rw [core,Prod.fst_zero,Prod.snd_zero,map_zero d.give,problem_zero,map_zero,add_zero,
    (linear_tangent _).map_zero]

lemma smooth_problem {t : A} {r : A → ℝ} {b : A → MJ 𝕜} {x : A → TwoX 𝕜} {z : A → Z}
    (r' : ContDiffAt ℝ ∞ r t) (b' : ContDiffAt ℝ ∞ b t)
    (x' : ContDiffAt ℝ ∞ x t) (z' : ContDiffAt ℝ ∞ z t)
    (db : (b t).1.det ≠ 0) (dg : (b t + (x t).1).1.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun t => problem s (r t) (b t) (x t) (z t)) t :=
  let g := b'.add x'.fst
  (((contDiffAt_redForm g dg b' db).sub (contDiffAt_redForm b' db b' db)).prodMk
    (contDiffAt_vecForm g dg x'.snd)).add (s.smooth_get r' g z' dg)

lemma smooth_tangent {t : A} {b : A → MJ 𝕜} {x : A → TwoX 𝕜}
    (b' : ContDiffAt ℝ ∞ b t) (x' : ContDiffAt ℝ ∞ x t) (db : (b t).1.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun t => tangent (b t) (x t)) t :=
  (contDiffAt_waveForm b' db x'.fst).prodMk (contDiffAt_vecForm b' db x'.snd)

structure Sound (d : Coef 𝕜) : Prop where
  bg0 : d.bg0.1.det ≠ 0
  bg : d.bg.1.det ≠ 0

lemma smooth_core_aux {t : A} {d : A → Coef 𝕜} {x : A → TwoX 𝕜 × Z}
    (d' : ContDiffAt ℝ ∞ d t) (x' : ContDiffAt ℝ ∞ x t) (sd : Sound (d t)) (z : x t = 0) :
    ContDiffAt ℝ ∞ (fun t => core s (d t) (x t)) t := by
  refine (smooth_tangent d'.fst.fst x'.fst sd.bg0).add
    (d'.snd.snd.snd.clm_apply (smooth_problem s d'.snd.fst d'.fst.snd
      (d'.snd.snd.fst.clm_apply x'.fst) x'.snd sd.bg ?_))
  simp only [z,Prod.fst_zero,map_zero,add_zero]
  exact sd.bg

lemma smooth_core (d : Coef 𝕜) (sd : Sound d) :
    ContDiffAt ℝ ∞ (Function.uncurry (core s)) (d,0) :=
  smooth_core_aux s contDiffAt_fst contDiffAt_snd sd rfl

structure Flat (d : Coef 𝕜) : Prop extends Sound d where
  eq : d.bg0 = d.bg
  give : d.give = .id ℝ _
  save : d.save = weights

private lemma problem_deriv (r : ℝ) (b : MJ 𝕜) (db : b.1.det ≠ 0) (x : TwoX 𝕜) :
    HasDerivAt (fun t : ℝ => weights (problem s r b (t • x) 0)) (-(tangent b x)) 0 := by
  have dm := ((line_redForm b x.1 db).sub_const (redForm b b)).const_smul (2:ℝ)
  rw [smul_smul,show (2:ℝ)*(-1/2) = -1 by norm_num,neg_one_smul] at dm
  let f (t : ℝ) := LC .v (b+t • x.1) x.2
  have ds : ContDiffAt ℝ ∞ f 0 :=
    contDiffAt_vecForm (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
      (by simpa using db) contDiffAt_const
  have dv := ((hasDerivAt_id' _).smul (ds.differentiableAt (by decide)).hasDerivAt).neg
  have z : f 0 = LC .v b x.2 := by simp [f]
  rw [zero_smul, one_smul, zero_add,z] at dv
  refine (dm.prodMk dv).congr_of_eventuallyEq (.of_forall fun t => ?_)
  dsimp only
  rw [problem,(s.linear _ _).map_zero,add_zero,weights_apply]
  change (_, -LC .v _ (t • x.2)) = _
  rw [map_smul]; rfl

lemma core_deriv {d : Coef 𝕜} (hd : Flat d) (x : TwoX 𝕜) :
    HasDerivAt (fun t : ℝ => core s d (t • x,0)) 0 0 := by
  have e := ((hasDerivAt_id' (0:ℝ)).smul_const (tangent d.bg x)).add
    (problem_deriv s d.rate d.bg hd.bg x)
  rw [one_smul,add_neg_cancel] at e
  refine e.congr_of_eventuallyEq (.of_forall fun t => ?_)
  dsimp only
  rw [core,hd.eq,hd.save,hd.give,(linear_tangent _).map_smul]
  rfl

def Alike (x y : TwoX 𝕜) := Level x.1 y.1 ∧ Level x.2 y.2

def Filtered (d : Coef 𝕜) :=
  ∀ ⦃x y⦄, Alike x y → Alike (d.give x) (d.give y)

lemma get_blend (r : ℝ) {g g' : MJ 𝕜} (h : Level g g') (t) (z z') :
    s.get r (blend t g g') (blend t z z') = blend t (s.get r g z) (s.get r g' z') := by
  rw [s.level _ (h.blend t), s.level _ h]
  exact map_blend t ((s.linear _ _).mk' _) z z'

lemma problem_blend (r : ℝ) (b : MJ 𝕜) {x y : TwoX 𝕜} (h : Alike x y) (t) (z z') :
    problem s r b (blend t x y) (blend t z z') =
      blend t (problem s r b x z) (problem s r b y z') := by
  have hg := h.1.add b
  have g : b+(blend t x y).1 = blend t (b+x.1) (b+y.1) := by
    rw [← blend_add_blend,blend_self]; rfl
  rw [problem,g,redForm_blend hg,
    show (blend t x y).2 = blend t x.2 y.2 from rfl, vecForm_blend hg _ h.2, get_blend s r hg]
  conv_lhs => rw [← blend_self t (redForm b b),blend_sub_blend]
  exact blend_add_blend t ((_,_):TwoY 𝕜) (_,_) _ _

lemma core_blend {d : Coef 𝕜} (fd : Filtered d) (t) (x y : TwoX 𝕜 × Z)
    (h : Alike x.1 y.1) :
    core s d (blend t x y) = blend t (core s d x) (core s d y) := by
  have b : tangent d.bg0 (blend t x.1 y.1) = _ :=
    map_blend t ((linear_tangent d.bg0).mk' _) x.1 y.1
  rw [core,show (blend t x y).1 = blend t x.1 y.1 from rfl,
    show (blend t x y).2 = blend t x.2 y.2 from rfl,
    b,map_blend,problem_blend s _ _ (fd h),map_blend]
  exact blend_add_blend ..

/-! ## Smooth secants -/

section

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

def delta (f : D → E → F) (d : D) (t : ℝ) (x : E) :=
  GapGrid.diff (Function.uncurry f) (t,(d,0),(0,x))

lemma delta_eq {t : ℝ} (ht : t ≠ 0) (f : D → E → F) (d : D) (x : E) :
    delta f d t x = t⁻¹ • (f d (t • x) - f d 0) := by
  rw [delta, GapGrid.diff_eq ht]
  simp only [Function.uncurry, Prod.fst_add,Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_zero, add_zero, zero_add]

lemma smooth_delta [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [CompleteSpace F]
    {f : D → E → F} {a : A} {d : A → D} {x : A → E} {t : A → ℝ}
    (d' : ContDiffAt ℝ ∞ d a) (t' : ContDiffAt ℝ ∞ t a) (x' : ContDiffAt ℝ ∞ x a)
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (d a,0))
    (hg : ContDiffAt ℝ ∞ (Function.uncurry f) (d a,t a • x a)) :
    ContDiffAt ℝ ∞ (fun a => delta f (d a) (t a) (x a)) a := by
  refine (GapGrid.smooth_diff ?_ ?_).comp a (t'.prodMk
    ((d'.prodMk contDiffAt_const).prodMk (contDiffAt_const.prodMk x')))
  · exact hf
  · simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,zero_add]

end

/-! ## Discount -/

/-- Set the Hessian to zero. -/
def halfJet : JetTwo E →L[ℝ] JetTwo E :=
  (ContinuousLinearMap.fst ..).prod
    (((ContinuousLinearMap.fst ..).comp (.snd ..)).prod 0)

def lo : TwoX 𝕜 →L[ℝ] TwoX 𝕜 := halfJet.prodMap halfJet

def floorX : TwoX 𝕜 × Z →L[ℝ] TwoX 𝕜 × Z := lo.prodMap 0

def damp (σ : ℝ) : JetTwo E →L[ℝ] JetTwo E :=
  blend σ (.id ..) halfJet

lemma damp_blend (σ : ℝ) (x : JetTwo E) :
    damp σ x = blend σ x (halfJet x) := rfl

lemma damp_eq (σ : ℝ) (x : JetTwo E) :
    damp σ x = (x.1,x.2.1,σ • x.2.2) := by
  apply Prod.ext (blend_self ..)
  refine Prod.ext (blend_self ..) ?_
  change σ • x.2.2 + (1-σ) • 0 = _
  rw [smul_zero,add_zero]

def discount (σ : ℝ) (x : TwoX 𝕜 × Z) :=
  blend σ x (floorX x)

lemma discount_apply (σ : ℝ) (x : TwoX 𝕜 × Z) :
    discount σ x = ((damp σ x.1.1, damp σ x.1.2), σ • x.2) := by
  refine Prod.ext rfl ?_
  change σ • x.2 + (1-σ) • 0 = _
  rw [smul_zero,add_zero]

lemma floorX_discount (σ : ℝ) (x : TwoX 𝕜 × Z) : floorX (discount σ x) = floorX x := by
  rw [discount_apply,damp_eq,damp_eq]; rfl

def normal (d : Coef 𝕜) (T σ : ℝ) (x : TwoX 𝕜 × Z) :=
  delta (core s) d T x - (1-σ) • delta (core s) d T (floorX x)

lemma smooth_normal [FiniteDimensional ℝ Z] {a : A} {d : A → Coef 𝕜}
    {T σ : A → ℝ} {x : A → TwoX 𝕜 × Z}
    (d' : ContDiffAt ℝ ∞ d a) (T' : ContDiffAt ℝ ∞ T a)
    (σ' : ContDiffAt ℝ ∞ σ a) (x' : ContDiffAt ℝ ∞ x a)
    (sd : Sound (d a)) (z : x a = 0) :
    ContDiffAt ℝ ∞ (fun a => normal s (d a) (T a) (σ a) (x a)) a := by
  have c := smooth_core s _ sd
  exact (smooth_delta d' T' x' c (by rw [z,smul_zero]; exact c)).sub
    ((contDiffAt_const.sub σ').smul (smooth_delta d' T'
      ((floorX (𝕜 := 𝕜) (Z := Z)).contDiff.contDiffAt.comp _ x') c
      (by rw [z,map_zero,smul_zero]; exact c)))

lemma normal_real {d : Coef 𝕜} (fd : Filtered d) {T : ℝ}
    (t : T ≠ 0) (σ : ℝ) (x : TwoX 𝕜 × Z) :
    normal s d T σ (T⁻¹ • discount σ x) = (T⁻¹*σ) • core s d x := by
  rw [normal,map_smul,floorX_discount,delta_eq t,delta_eq t,core_zero,sub_zero,sub_zero,
    smul_inv_smul₀ t, smul_inv_smul₀ t, discount, core_blend s fd _ _ _
      (show Alike x.1 (floorX x).1 from ⟨⟨rfl,rfl⟩,rfl,rfl⟩)]
  rw [blend,smul_add,smul_comm _ (1-σ), add_sub_cancel_right, smul_smul]

lemma normal_zero (d : Coef 𝕜) {T : ℝ} (t : T ≠ 0) (σ : ℝ) :
    normal s d T σ 0 = 0 := by
  simp [normal,delta_eq t]

lemma normal_deriv {d : Coef 𝕜} (fd : Flat d) {T : ℝ} (t : T ≠ 0)
    (σ : ℝ) (x : TwoX 𝕜) :
    HasDerivAt (fun b : ℝ => normal s d T σ (b • x,0)) 0 0 := by
  have h (x : TwoX 𝕜) :
      HasDerivAt (fun b : ℝ => delta (core s) d T (b • x,0)) 0 0 := by
    have v := (core_deriv s fd (T • x)).const_smul T⁻¹
    rw [smul_zero] at v
    refine v.congr_of_eventuallyEq (.of_forall fun b => ?_)
    simp only [delta_eq t, Prod.smul_mk, smul_zero, core_zero, sub_zero, Pi.smul_apply,
      smul_comm T b]
  have e := (h x).sub ((h (lo x)).const_smul (1-σ))
  rw [smul_zero,sub_zero] at e
  refine e.congr_of_eventuallyEq (.of_forall fun b => ?_)
  have : floorX (b • x,(0:Z)) = (b • lo x,0) := by rw [← map_smul]; rfl
  simp only [normal,this,Pi.sub_apply,Pi.smul_apply]

/-! ## Dilation -/

lemma scale_add (r : ℝ) (x y : JetTwo E) :
    scale r x + scale r y = scale r (x+y) := by
  rw [scale,scale,scale,Prod.snd_add,Prod.fst_add,Prod.fst_add,Prod.snd_add,
    smul_add,smul_add]
  rfl

def zoomX (r : ℝ) (x : TwoX 𝕜) : TwoX 𝕜 := (scale r x.1,scale r x.2)

lemma tangent_zoom (r : ℝ) (b : MJ 𝕜) (x : TwoX 𝕜) :
    tangent (scale r b) (zoomX r x) = r^2 • tangent b x :=
  Prod.ext (waveForm_scale ..) (vecForm_scale ..)

lemma problem_zoom {r : ℝ} (hr : r ≠ 0) (b : MJ 𝕜) (x : TwoX 𝕜) (z : Z) :
    problem s r⁻¹ (scale r b) (zoomX r x) (r^2 • z) =
      r^2 • problem s 1 b x z := by
  simp only [problem, zoomX, scale_add,
    redForm_scale, vecForm_scale, (s.linear ..).map_smul,
    s.dilation hr, smul_add, Prod.smul_mk, smul_sub]

structure Dilation (r : ℝ) (d d' : Coef 𝕜) : Prop where
  bg0 : d'.bg0 = scale r d.bg0
  bg : d'.bg = scale r d.bg
  give x : d'.give (zoomX r x) = zoomX r (d.give x)
  save : d'.save = d.save
  rate : d.rate = 1
  scaled : d'.rate = r⁻¹

lemma core_zoom {r : ℝ} (hr : r ≠ 0) {d d' : Coef 𝕜}
    (h : Dilation r d d') (x : TwoX 𝕜) (z : Z) :
    core s d' (zoomX r x,r^2 • z) = r^2 • core s d (x,z) := by
  rw [core,h.bg0,tangent_zoom,h.bg,h.scaled,h.save,h.give,
    problem_zoom s hr,d.save.map_smul,core,h.rate,smul_add]

variable {p : Patch} {α : Exp}

lemma Slot.mul_top (i : Slot p α) : i.w * (i.σ * i.r^2) = i.top := by
  rw [mul_comm i.σ, ← mul_assoc]; rfl

lemma Slot.damp_scale (i : Slot p α) (x : JetTwo E) :
    i.w • damp i.σ (scale i.r x) = i.z.scaled i.x x := by
  simp only [damp_eq, scale, Prod.smul_mk, smul_smul, i.mul_top]
  rfl

theorem normal_slot (i : Slot p α) {d d' : Coef 𝕜} (h : Dilation i.r d d')
    (fd : Filtered d') (u : MJ 𝕜) (v : VJ 𝕜) (z : Z) :
    normal s d' i.w⁻¹ i.σ ((i.z.scaled i.x u,i.z.scaled i.x v), i.top • z)
      = i.top • core s d ((u,v),z) := by
  have e := normal_real s fd (inv_ne_zero i.wp.ne') i.σ (zoomX i.r (u,v),i.r^2 • z)
  rw [core_zoom s i.rp.ne' h,smul_smul,mul_assoc,inv_inv,i.mul_top,discount_apply] at e
  simpa only [zoomX,Prod.smul_mk,i.damp_scale,smul_smul,i.mul_top] using e

/-! ## Lifting on one patch -/

abbrev Device (𝕜 : Type) [RCLike 𝕜] := Coef 𝕜 × ℝ × ℝ

/-- Given the coefficient at physical points, here is the data needed
for smooth compactification of the dilated coefficients. -/
structure Card (p : Patch) (α : Exp) (raw : ℝ → V 4 → Coef 𝕜)
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  places : p.Array α W
  readOut : W × ℝ → Device 𝕜
  good w : w ∈ (p.grid α).support places →
    ContDiffAt ℝ ∞ readOut (w,0) ∧ Flat (readOut (w,0)).1
  realizes (a : ℝ) (i : Slot p α) (b : Bool) (ha : |a| < 1) :
    let d := readOut (read i b places,a)
    Dilation i.r (raw a (i.pt b)) d.1 ∧ Filtered d.1 ∧ d.2 = (i.w⁻¹,i.σ)

/-- Smooth family, zero at zero and with vanishing linearization in the unknowns. -/
structure Rest (f : A × E → F) : Prop where
  smooth : ContDiffAt ℝ ∞ f 0
  zero : f 0 = 0
  line (x : E) : HasDerivAt (fun t : ℝ => f (0,t • x)) 0 0

namespace Rest

variable {f : A × E → F}

lemma deriv (h : Rest f) :
    HasFDerivAt (fun x => f (0,x)) (0 : E →L[ℝ] F) 0 := by
  have d := (h.smooth.differentiableAt (by decide)).hasFDerivAt
  have l : HasFDerivAt (fun x : E => f (0,x)) _ 0 :=
    d.comp _ (f := ContinuousLinearMap.inr ℝ A E) (ContinuousLinearMap.inr ℝ A E).hasFDerivAt
  convert l using 1
  refine ContinuousLinearMap.ext fun x => (h.line x).unique ?_
  have j : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const x
  have z : (0:ℝ) • x = 0 := zero_smul _ _
  exact (show HasFDerivAt (fun x : E => f (0,x)) _ _ from
    (z.symm ▸ l)).comp_hasDerivAt _ j

lemma pair {g : A × E → Z} (h : Rest f) (j : Rest g) :
    Rest (fun x => (f x,g x)) :=
  ⟨h.smooth.prodMk j.smooth, Prod.ext h.zero j.zero, fun x => (h.line x).prodMk (j.line x)⟩

lemma pre (h : Rest f) (L : Z →L[ℝ] E) :
    Rest (fun x : A × Z => f (x.1,L x.2)) where
  smooth := by
    refine ContDiffAt.comp (f := fun x : A × Z => (x.1,L x.2)) (g := f) _ ?_ ?_
    · simp only [Prod.fst_zero,Prod.snd_zero,map_zero]; exact h.smooth
    · exact contDiffAt_fst.prodMk (L.contDiff.contDiffAt.comp _ contDiffAt_snd)
  zero := by simp only [Prod.fst_zero,Prod.snd_zero,map_zero]; exact h.zero
  line x := by simp only [map_smul]; exact h.line (L x)

lemma post (h : Rest f) (L : F →L[ℝ] Z) :
    Rest (fun x => L (f x)) where
  smooth := L.contDiff.contDiffAt.comp _ h.smooth
  zero := by rw [h.zero,map_zero]
  line x := by
    simpa only [map_zero] using! L.hasFDerivAt.comp_hasDerivAt _ (h.line x)

end Rest

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma above [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [CompleteSpace F]
    (places : p.Array α W) {f : W × E → F}
    (hf : ∀ w ∈ (p.grid α).support places, ContDiffAt ℝ ∞ f (w,0))
    (L : A →L[ℝ] p.Array α E) :
    ∃ g : A → p.Array α F, ContDiffAt ℝ ∞ g 0 ∧
      ∀ᶠ x in 𝓝 0, ∀ i b, read i b (g x) = f (read i b places, read i b (L x)) := by
  let G := p.grid α
  let X (a : A) := G.merge (places,L a)
  have s : ContDiffAt ℝ ∞ X 0 := by unfold X; fun_prop
  have h : ∀ w ∈ G.support (X 0), ContDiffAt ℝ ∞ f w := by
    simp only [X,map_zero]
    rintro ⟨w,e⟩ hw
    obtain ⟨a,b⟩ := G.support_merge hw
    have : e = 0 := G.support_zero b
    rw [this]; exact hf w a
  obtain ⟨c,h⟩ := G.smooth_op h
  refine ⟨_, c.comp 0 s, ?_⟩
  filter_upwards [s.continuousAt.eventually h] with a ha i b
  exact (ha i b).trans <| congrArg f (G.test_merge ..)

lemma slot_rest {g : A × E → p.Array α F} (cg : ContDiffAt ℝ ∞ g 0)
    (z : ∀ i b, read i b (g 0) = 0)
    (d : ∀ x i b, HasDerivAt (fun t : ℝ => read i b (g (0,t • x))) 0 0) :
    Rest g where
  smooth := cg
  zero := (p.grid α).ext (by intros; rw [map_zero]; apply z)
  line x := by
    have c : ContDiffAt ℝ ∞ (fun t : ℝ => g (0,t • x)) 0 := by
      apply ContDiffAt.comp (f := fun t => (0,t • x)) (g := g)
      · simpa only [zero_smul] using! cg
      · fun_prop
    have h := (c.differentiableAt (by decide)).hasDerivAt
    convert h using 1
    exact (p.grid α).ext fun i b => by
      rw [map_zero]
      exact (d x i b).unique ((read i b).hasFDerivAt.comp_hasDerivAt _ h)

variable {raw : ℝ → V 4 → Coef 𝕜}

def localCore (raw : ℝ → V 4 → Coef 𝕜) (a : ℝ)
    (u : V 4 → Mat4 𝕜) (v : V 4 → Vec4 𝕜) (z : V 4 → Z) (y : V 4) :=
  core s (raw a y) ((jetTwo u y,jetTwo v y),z y)

theorem lift_patch [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z] [CompleteSpace F]
    (c : Card p α raw W) (π : TwoY 𝕜 →L[ℝ] F)
    (spin : A →L[ℝ] ℝ) (feed : A →L[ℝ] p.Array α Z)
    (metric : E →L[ℝ] p.Array α (MJ 𝕜)) (vector : E →L[ℝ] p.Array α (VJ 𝕜)) :
    ∃ g : A × E → p.Array α F, Rest g ∧
      ∀ᶠ x in 𝓝 0, ∀ {h u v z},
        Reads h (feed x.1) ((p.zone h).yQty z) →
        Reads h (metric x.2) ((p.zone h).xQty u) →
        Reads h (vector x.2) ((p.zone h).xQty v) →
        Reads h (g x) ((p.zone h).yQty
          (fun y => π (localCore s raw (spin x.1) u v z y))) := by
  let G := p.grid α
  let pair := G.merge.comp (metric.prod vector)
  let addZ := G.merge.comp ((pair.comp (.snd ℝ A E)).prod (feed.comp (.fst ..)))
  let L := G.merge.comp ((G.constant.comp (spin.comp (.fst ..))).prod addZ)
  have test x i b : read i b (L x) = (spin x.1,
      (read i b (metric x.2),read i b (vector x.2)), read i b (feed x.1)) := by
    simp only [L,pair,addZ,read,G, ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      GapGrid.test_merge,GapGrid.test_constant]
    rfl
  let op (d : Device 𝕜) := normal s d.1 d.2.1 d.2.2
  let f (x : W × ℝ × TwoX 𝕜 × Z) := π (op (c.readOut (x.1,x.2.1)) x.2.2)
  have hf (w) (hw : w ∈ G.support c.places) : ContDiffAt ℝ ∞ f (w,0) := by
    obtain ⟨h,j⟩ := c.good w hw
    have h' := h.comp (w,(0 : ℝ × TwoX 𝕜 × Z)) (f := fun x => (x.1,x.2.1))
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    exact π.contDiff.contDiffAt.comp _ (smooth_normal s h'.fst h'.snd.fst h'.snd.snd
      contDiffAt_snd.snd j.toSound rfl)
  obtain ⟨g,cg,t⟩ := above c.places hf L
  let dev i b a := c.readOut (read i b c.places,a)
  have tm : ∀ᶠ x in 𝓝 0, ∀ i b,
      read i b (g x) = π (op (dev i b (spin x.1))
        ((read i b (metric x.2),read i b (vector x.2)), read i b (feed x.1))) := by
    filter_upwards [t] with x hx i b
    rw [hx,test]
  have nz i b : (dev i b 0).2.1 ≠ 0 := by
    unfold dev; rw [(c.realizes 0 i b (by norm_num)).2.2]
    exact inv_ne_zero i.wp.ne'
  refine ⟨g, slot_rest cg ?_ ?_, ?_⟩
  · intro i b
    rw [tm.self_of_nhds]
    simp only [Prod.fst_zero,Prod.snd_zero,map_zero]
    change π (normal s _ _ _ 0) = 0
    rw [normal_zero s _ (nz i b),map_zero]
  · intro x i b
    have flat : Flat (dev i b 0).1 := (c.good _ (G.test_support _ i b)).2
    have h := π.hasFDerivAt.comp_hasDerivAt _ (normal_deriv s flat (nz i b) (dev i b 0).2.2
      (read i b (metric x), read i b (vector x)))
    rw [map_zero] at h
    refine h.congr_of_eventuallyEq ?_
    have l : Tendsto (fun t : ℝ => ((0:A),t • x)) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => ((0:A),t • x)) := by fun_prop
      simpa only [zero_smul] using! this.tendsto 0
    filter_upwards [l.eventually tm] with t ht
    rw [ht]
    simp only [map_zero,map_smul]
    rfl
  · have a : ∀ᶠ x : A × E in 𝓝 0, |spin x.1| < 1 :=
      ((spin.continuous.comp continuous_fst).abs.tendsto _).eventually
        (gt_mem_nhds (by simp))
    filter_upwards [a, tm] with x hx tx h u v z f m k i hi b
    obtain ⟨d,q,r⟩ := c.realizes _ i b hx
    subst h
    rw [tx, f i rfl, m i rfl, k i rfl]
    unfold op dev
    rw [r]
    change π (normal s _ i.w⁻¹ i.σ
      ((i.z.scaled i.x _,i.z.scaled i.x _),i.top • _)) = _
    rw [normal_slot s i d q,map_smul]
    rfl

end Engine.Solver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
