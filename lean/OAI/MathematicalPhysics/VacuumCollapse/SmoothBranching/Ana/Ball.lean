module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change

/-!
# Gaussian balls and complex tubes

Definitions for the analytic approximation (Zd4). We use a Gaussian rather than
exponential weight internally. Bounds are in sup norms, including for derivatives.
The tube ball predicate `TBall` is on *real* fields: it means that a holomorphic
extension with the indicated bound exists. This keeps algebra on the real slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise ContDiff
open Constraint

abbrev Vc := Fin 3 → ℂ
abbrev MatC := Matrix (Fin 3) (Fin 3) ℂ
abbrev JetC := (MatC × MatC) × (Fin 3 → MatC)

/-! ## Real-to-complex embeddings -/

/-- A specified real embedding into the space for the extension to the tube, with a
contractive projection. -/
structure Emb (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  coe : E →L[ℝ] F
  re : F →L[ℝ] E
  re_coe (x) : re (coe x) = x
  norm_coe_le (x) : ‖coe x‖ ≤ ‖x‖
  norm_re_le (x) : ‖re x‖ ≤ ‖x‖

attribute [simp] Emb.re_coe

namespace Emb

variable {E E' F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  (e : Emb E F) (e' : Emb E' F')

@[simp] theorem norm_coe (x) : ‖e.coe x‖ = ‖x‖ :=
  le_antisymm (e.norm_coe_le _) (by simpa using e.norm_re_le (e.coe x))

def prod : Emb (E × E') (F × F') where
  coe := e.coe.prodMap e'.coe
  re := e.re.prodMap e'.re
  re_coe _ := Prod.ext (e.re_coe _) (e'.re_coe _)
  norm_coe_le x := max_le_max (e.norm_coe_le x.1) (e'.norm_coe_le x.2)
  norm_re_le x := max_le_max (e.norm_re_le x.1) (e'.norm_re_le x.2)

theorem prod_coe (x) : (e.prod e').coe x = (e.coe x.1, e'.coe x.2) := rfl

theorem prod_re (x) : (e.prod e').re x = (e.re x.1, e'.re x.2) := rfl

def pi (ι : Type) [Fintype ι] : Emb (ι → E) (ι → F) where
  coe := .pi fun i => e.coe.comp (.proj i)
  re := .pi fun i => e.re.comp (.proj i)
  re_coe _ := funext fun _ => e.re_coe _
  norm_coe_le x := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (e.norm_coe_le _).trans (norm_le_pi_norm x i)
  norm_re_le x := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (e.norm_re_le _).trans (norm_le_pi_norm x i)

variable {ι : Type} [Fintype ι]

theorem pi_coe (x) (i) : (e.pi ι).coe x i = e.coe (x i) := rfl

theorem pi_re (x) (i) : (e.pi ι).re x i = e.re (x i) := rfl

end Emb

def embR : Emb ℝ ℂ where
  coe := Complex.ofRealLI.toContinuousLinearMap
  re := Complex.reCLM
  re_coe _ := rfl
  norm_coe_le x := (Complex.ofRealLI.norm_map x).le
  norm_re_le := Complex.abs_re_le_norm

abbrev embV : Emb (V 3) Vc := embR.pi _

def embMat : Emb (Mat 3 3) MatC :=
  (embR.pi (Fin 3)).pi (Fin 3)

abbrev embPair := embMat.prod embMat

abbrev embJet : Emb Change.Jet JetC :=
  embPair.prod (embMat.pi (Fin 3))

abbrev embSrc := embR.prod embV

theorem embMat_coe (m i j) : embMat.coe m i j = (m i j : ℂ) := rfl

theorem embMat_re (m i j) : embMat.re m i j = (m i j).re := rfl

/-! ## Tube -/

abbrev cpx := embV.coe
abbrev real := embV.re

def imag : Vc →L[ℝ] V 3 :=
  .pi fun i => Complex.imCLM.comp (.proj i)

theorem cpx_apply (x i) : cpx x i = x i := rfl

theorem real_apply (z i) : real z i = (z i).re := rfl

theorem imag_apply (z i) : imag z i = (z i).im := rfl

theorem real_cpx (x) : real (cpx x) = x := rfl

@[simp] theorem imag_cpx (x) : imag (cpx x) = 0 := rfl

theorem norm_imag_le (z) : ‖imag z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)

theorem cpx_real_add_imag (z) : cpx (real z) + Complex.I • cpx (imag z) = z :=
  funext fun i => by
    change ↑(z i).re + Complex.I * ↑(z i).im = z i
    rw [mul_comm, Complex.re_add_im]

theorem dist_cpx_real (z) : dist z (cpx (real z)) = ‖imag z‖ := by
  rw [dist_eq_norm, show z - cpx (real z) = Complex.I • cpx (imag z) from
    sub_eq_iff_eq_add'.mpr (cpx_real_add_imag z).symm, norm_smul, Complex.norm_I,
    one_mul]
  exact embV.norm_coe _

def tube (r : ℝ) : Set Vc := {z | ‖imag z‖ < r}

theorem isOpen_tube (r) : IsOpen (tube r) := isOpen_lt imag.continuous.norm continuous_const

theorem tube_mono {r s} (h : r ≤ s) : tube r ⊆ tube s := fun _ hz => lt_of_lt_of_le hz h

theorem cpx_mem_tube {r} (hr : 0 < r) (x) : cpx x ∈ tube r := by
  simpa only [tube, Set.mem_ofPred_eq, imag_cpx, norm_zero]

/-! ## Weight -/

/-- Squared Euclidean radius (not the squared sup norm). -/
def rSq (x : V 3) : ℝ := ∑ i, x i ^ 2

theorem rSq_nonneg (x) : 0 ≤ rSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_rSq : Continuous rSq :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow _

theorem rSq_le (x) : rSq x ≤ 3 * ‖x‖ ^ 2 :=
  calc
    _ ≤ ∑ _ : Fin 3, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs (x i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _
    _ = _ := by simp

theorem norm_sq_le_rSq (x) : ‖x‖ ^ 2 ≤ rSq x := by
  apply (Real.le_sqrt (norm_nonneg _) (rSq_nonneg _)).mp
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (rSq_nonneg _), Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Gaussian weight. `q = 0` gives unweighted bounds. -/
def wt (q : ℝ) (x : V 3) : ℝ := Real.exp (q * rSq x)

theorem continuous_wt (q) : Continuous (wt q) :=
  (continuous_const.mul continuous_rSq).rexp

theorem wt_pos (q x) : 0 < wt q x := Real.exp_pos _

theorem wt_nonneg (q x) : 0 ≤ wt q x := (wt_pos q x).le

@[simp] theorem wt_zero (x) : wt 0 x = 1 := by simp [wt]

theorem wt_mono {p q} (h : p ≤ q) (x) : wt p x ≤ wt q x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (rSq_nonneg _))

theorem one_le_wt {q} (h : 0 ≤ q) (x) : 1 ≤ wt q x := by rw [← wt_zero x]; exact wt_mono h x

theorem wt_add (p q x) : wt (p + q) x = wt p x * wt q x := by
  rw [wt, add_mul, Real.exp_add]; rfl

/-! ## Balls -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Gaussian-weighted `C^k` ball of smooth functions. -/
structure CBall (q : ℝ) (k : ℕ) (f : V 3 → E) (a : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ m ≤ k, ∀ x, wt q x * ‖iteratedFDeriv ℝ m f x‖ ≤ a

section Tube

variable [NormedSpace ℂ F]

/-- `g` is a holomorphic extension of `f` to the tube of radius `r`. -/
structure ExtendsTube (e : Emb E F) (r : ℝ) (f : V 3 → E) (g : Vc → F) : Prop where
  eq (x) : g (cpx x) = e.coe (f x)
  diff : DifferentiableOn ℂ g (tube r)

/-- Gaussian-weighted tube ball of real functions. We include positivity of the
radius throughout. -/
structure TBall (e : Emb E F) (q r : ℝ) (f : V 3 → E) (a : ℝ) : Prop where
  pos : 0 < r
  ext : ∃ g, ExtendsTube e r f g ∧ ∀ z ∈ tube r, wt q (real z) * ‖g z‖ ≤ a

def TBound (e : Emb E F) (q : ℝ) (f : V 3 → E) : Prop :=
  ∃ r a, TBall e q r f a

variable {e : Emb E F} {r s a b q p : ℝ} {f : V 3 → E}

theorem ExtendsTube.shrink {g} (h : ExtendsTube e r f g) (hs : s ≤ r) :
    ExtendsTube e s f g := ⟨h.eq, h.diff.mono (tube_mono hs)⟩

namespace TBall

theorem toTBound (h : TBall e q r f a) : TBound e q f := ⟨_, _, h⟩

theorem value (h : TBall e q r f a) (x) : wt q x * ‖f x‖ ≤ a := by
  obtain ⟨g, hg, hb⟩ := h.ext
  simpa only [real_cpx, hg.eq, Emb.norm_coe] using hb _ (cpx_mem_tube h.pos x)

theorem nonneg (h : TBall e q r f a) : 0 ≤ a :=
  (mul_nonneg (wt_nonneg _ _) (norm_nonneg _)).trans (h.value 0)

theorem mono (h : TBall e q r f a) (hab : a ≤ b) : TBall e q r f b := by
  obtain ⟨g, hg, hb⟩ := h.ext
  exact ⟨h.pos, g, hg, fun z hz => (hb z hz).trans hab⟩

theorem lower (h : TBall e q r f a) (hp : p ≤ q) : TBall e p r f a := by
  obtain ⟨g, hg, hb⟩ := h.ext
  exact ⟨h.pos, g, hg, fun z hz =>
    (mul_le_mul_of_nonneg_right (wt_mono hp _) (norm_nonneg _)).trans (hb z hz)⟩

theorem shrink (h : TBall e q r f a) (hs : 0 < s) (hsr : s ≤ r) :
    TBall e q s f a := by
  obtain ⟨g, hg, hb⟩ := h.ext
  exact ⟨hs, g, hg.shrink hsr, fun z hz => hb z (tube_mono hsr hz)⟩

end TBall

theorem TBound.lower (h : TBound e q f) (hp : p ≤ q) : TBound e p f := by
  obtain ⟨_, _, h⟩ := h
  exact (h.lower hp).toTBound

end Tube

namespace CBall

variable {f g : V 3 → E} {a b p q : ℝ} {j k : ℕ}

theorem value (h : CBall q k f a) (x) : wt q x * ‖f x‖ ≤ a := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0 (Nat.zero_le _) x

theorem nonneg (h : CBall q k f a) : 0 ≤ a :=
  (mul_nonneg (wt_nonneg _ _) (norm_nonneg _)).trans (h.value 0)

theorem mk_zero (hs : ContDiff ℝ ∞ f) (h : ∀ x, wt q x * ‖f x‖ ≤ a) :
    CBall q 0 f a := by
  refine ⟨hs, fun i hi x => ?_⟩
  rw [Nat.eq_zero_of_le_zero hi, norm_iteratedFDeriv_zero]
  exact h x

theorem mono (h : CBall q k f a) (hab : a ≤ b) : CBall q k f b :=
  ⟨h.smooth, fun _ hi x => (h.bound _ hi x).trans hab⟩

theorem lower (h : CBall q k f a) (hp : p ≤ q) : CBall p k f a :=
  ⟨h.smooth, fun _ hi x =>
    (mul_le_mul_of_nonneg_right (wt_mono hp _) (norm_nonneg _)).trans (h.bound _ hi x)⟩

theorem shrink (h : CBall q k f a) (hj : j ≤ k) : CBall q j f a :=
  ⟨h.smooth, fun _ hi => h.bound _ (hi.trans hj)⟩

theorem zero : CBall q k (0 : V 3 → E) 0 :=
  ⟨contDiff_const, fun _ _ _ => by simp⟩

theorem neg (h : CBall q k f a) : CBall q k (-f) a :=
  ⟨h.smooth.neg, fun _ hi x => by rw [iteratedFDeriv_neg_apply, norm_neg]; exact h.bound _ hi x⟩

theorem add (h : CBall q k f a) (h' : CBall q k g b) : CBall q k (f + g) (a + b) := by
  refine ⟨h.smooth.add h'.smooth, fun i hi x => ?_⟩
  have hil : (i : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [iteratedFDeriv_add_apply (h.smooth.of_le hil).contDiffAt (h'.smooth.of_le hil).contDiffAt]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (wt_nonneg _ _)).trans ?_
  rw [mul_add]
  exact add_le_add (h.bound i hi x) (h'.bound i hi x)

theorem sub (h : CBall q k f a) (h' : CBall q k g b) : CBall q k (f - g) (a + b) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem smul (h : CBall q k f a) (c : ℝ) : CBall q k (c • f) (|c| * a) := by
  refine ⟨h.smooth.const_smul c, fun i hi x => ?_⟩
  have hil : (i : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [iteratedFDeriv_const_smul_apply (h.smooth.of_le hil).contDiffAt, norm_smul,
    Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.bound i hi x) (abs_nonneg _)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → V 3 → E} {a : ι → ℝ}
    (h : ∀ i ∈ s, CBall q k (f i) (a i)) :
    CBall q k (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem clm (h : CBall q k f a) (u : E →L[ℝ] F) :
    CBall q k (u ∘ f) (‖u‖ * a) := by
  refine ⟨u.contDiff.comp h.smooth, fun i hi x => ?_⟩
  rw [u.iteratedFDeriv_comp_left h.smooth.contDiffAt (show (i : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)]
  refine (mul_le_mul_of_nonneg_left (u.norm_compContinuousMultilinearMap_le _) (wt_nonneg _ _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.bound i hi x) (norm_nonneg _)

theorem clm₁ (h : CBall q k f a) (u : E →L[ℝ] F) (hu : ‖u‖ ≤ 1) :
    CBall q k (u ∘ f) a :=
  (h.clm u).mono (mul_le_of_le_one_left h.nonneg hu)

end CBall

section T

variable [NormedSpace ℂ F] {e : Emb E F} {a b q r : ℝ} {f g : V 3 → E}

namespace TBall

theorem zero (hr : 0 < r) : TBall e q r 0 0 :=
  ⟨hr, 0, ⟨by simp, differentiableOn_const _⟩, by simp⟩

theorem const (hr : 0 < r) (x : E) : TBall e 0 r (fun _ => x) ‖x‖ :=
  ⟨hr, fun _ => e.coe x, ⟨fun _ => rfl, differentiableOn_const _⟩, by simp⟩

theorem neg (h : TBall e q r f a) : TBall e q r (-f) a := by
  obtain ⟨u, hu, hb⟩ := h.ext
  exact ⟨h.pos, -u, ⟨by simp [hu.eq], hu.diff.neg⟩, by simpa using hb⟩

theorem add (h : TBall e q r f a) (h' : TBall e q r g b) :
    TBall e q r (f + g) (a + b) := by
  obtain ⟨u, hu, hb⟩ := h.ext
  obtain ⟨v, hv, hb'⟩ := h'.ext
  refine ⟨h.pos, u + v, ⟨by simp [hu.eq, hv.eq], hu.diff.add hv.diff⟩, fun z hz => ?_⟩
  rw [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (wt_nonneg _ _)).trans ?_
  rw [mul_add]
  exact add_le_add (hb z hz) (hb' z hz)

theorem sub (h : TBall e q r f a) (h' : TBall e q r g b) :
    TBall e q r (f - g) (a + b) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem smul (h : TBall e q r f a) (c : ℝ) : TBall e q r (c • f) (|c| * a) := by
  obtain ⟨u, hu, hb⟩ := h.ext
  refine ⟨h.pos, c • u, ⟨by simp [hu.eq], hu.diff.const_smul _⟩, fun z hz => ?_⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb _ hz) (abs_nonneg _)

theorem sum (hr : 0 < r) {ι : Type*} (s : Finset ι) {f : ι → V 3 → E} {a : ι → ℝ}
    (h : ∀ i ∈ s, TBall e q r (f i) (a i)) :
    TBall e q r (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] {e' : Emb E' F'}

theorem clm (h : TBall e q r f a) (u : E → E') (v : F →L[ℂ] F')
    (hu : ∀ x, v (e.coe x) = e'.coe (u x)) : TBall e' q r (u ∘ f) (‖v‖ * a) := by
  obtain ⟨f', hf, hb⟩ := h.ext
  refine ⟨h.pos, v ∘ f', ⟨by simp [hf.eq, hu], v.differentiable.comp_differentiableOn hf.diff⟩,
    fun z hz => ?_⟩
  rw [Function.comp_apply]
  refine (mul_le_mul_of_nonneg_left (v.le_opNorm _) (wt_nonneg _ _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)

theorem clm₁ (h : TBall e q r f a) (u : E → E') (v : F →L[ℂ] F')
    (hu : ∀ x, v (e.coe x) = e'.coe (u x)) (hv : ‖v‖ ≤ 1) : TBall e' q r (u ∘ f) a :=
  (h.clm u v hu).mono (mul_le_of_le_one_left h.nonneg hv)

end TBall

namespace TBound

open Filter
open scoped Topology

theorem eventually_ball (h : TBound e q f) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a, TBall e q r f a := by
  obtain ⟨_, _, h⟩ := h
  filter_upwards [Ioc_mem_nhdsGT h.pos] with s hs
  exact ⟨_, h.shrink hs.1 hs.2⟩

theorem zero : TBound e q 0 := (TBall.zero zero_lt_one).toTBound

theorem const (x : E) : TBound e 0 (fun _ => x) := (TBall.const zero_lt_one x).toTBound

theorem neg (h : TBound e q f) : TBound e q (-f) :=
  let ⟨_, _, h⟩ := h; h.neg.toTBound

theorem add (h : TBound e q f) (h' : TBound e q g) : TBound e q (f + g) := by
  obtain ⟨_, ⟨_, h⟩, _, h'⟩ := (h.eventually_ball.and h'.eventually_ball).exists
  exact (h.add h').toTBound

theorem sub (h : TBound e q f) (h' : TBound e q g) : TBound e q (f - g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem smul (h : TBound e q f) (c : ℝ) : TBound e q (c • f) :=
  let ⟨_, _, h⟩ := h; (h.smul c).toTBound

theorem sum {ι : Type*} (s : Finset ι) {f : ι → V 3 → E}
    (h : ∀ i ∈ s, TBound e q (f i)) : TBound e q (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

end TBound

end T

/-- Density of the image of compactly supported increments under the linearized
constraint, to remove the finite-dimensional obstruction in analytic correction. -/
def LinDense (v : Pair) : Prop :=
  ∀ (b : Source) {a}, CBall 3 0 b a → ∀ ε > 0,
    ∃ w : Pair, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ IsSymm w ∧
      ∀ x, wt 2 x * ‖(L w + DN 0 v w - b) x‖ ≤ ε

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
