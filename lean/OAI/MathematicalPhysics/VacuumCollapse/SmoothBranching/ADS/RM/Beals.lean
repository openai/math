module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BealsZone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation

/-!
# Beals, part 2: mixed jets of the response; exact symbols

Continuing from `Zone`, we now prove symbol bounds for operators
passing the commutator tests `Touches`. We're after bounds on all
mixed jets. The algebra for differentiating responses and the
pointwise bound were the preparations; here we proceed by induction,
with a trick to avoid needing higher divided differences of the
clock coordinate (the jet splitting lemma).

We also give transfers to and from the torus:

* Exact identity — pulling an operator gives the toroidal left
  quantization of the corresponding localized symbol.
* Implantation — toroidal operators (symbol estimates) implant back
  on cylinder with full `Smooth` estimates of matching order,
  even in sums over a mesh. This uses the torus commutator calculus.

Thus the mesh near part of an operator satisfying `Touches` is
`Smooth`; it remains (part 3) to handle the remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Beals

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter
open scoped Topology ContDiff

open scoped Matcalc Ultra.Auction

variable {I J K : Type} {b : Budget} {A : Hy ℝ} {m : ℝ}

/-! ## A joint jet step -/

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem joint_aux (k : ℕ) {f : Hy (PS 4 → G)} {d e : Hy (PS 4 → V 4 →L[ℝ] G)}
    (h : Ev (∀ x, HasFDerivAt f ((d x).coprod (e x)) x)) (hv : ‖f 0‖ ≲[b] A)
    (hd : Ev (ContDiffAt ℝ k d 0)) (hd' : JetAt b k A (fun y => d (y, 0)) 0)
    (he : JetAt b k A e 0) :
    JetAt b (k + 1) A f 0 := by
  refine JetAt.of_joint ?_ (by aprice []) ?_ ?_
  · filter_upwards [h, hd, he.cd] with _ h hd he
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_, ⟨_, univ_mem, fun x _ => h x⟩, ?_⟩
    exact (hd.clm_comp (contDiffAt_const (c := ContinuousLinearMap.fst ℝ (V 4) (V 4)))).add
      (he.clm_comp (contDiffAt_const (c := ContinuousLinearMap.snd ℝ (V 4) (V 4))))
  · refine JetAt.of_hasFDerivAt hd' hv ?_
    filter_upwards [h] with _ h
    refine .of_forall fun x => ?_
    have h' := (h _).comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) 0 x))
    refine h'.congr_fderiv ?_
    ext; simp
  · intro v hv
    have hh := he.clm_apply_const (c := v) (B := 1) (by aprice [hv])
    simp only [one_mul] at hh
    refine hh.congr ?_
    filter_upwards [h] with _ h using
      .of_forall fun x => by simp [(h x).fderiv]

def rank1 (j : Fin 4) : G →L[ℝ] V 4 →L[ℝ] G :=
  ContinuousLinearMap.smulRightL ℝ _ _ (ContinuousLinearMap.proj j)

def row (v : Fin 4 → G) : V 4 →L[ℝ] G := ∑ j, rank1 j (v j)

theorem row_apply (v : Fin 4 → G) (w) : row v w = ∑ j, w j • v j := by
  rw [row, sum_apply]
  rfl

theorem eq_row (g : V 4 →L[ℝ] G) {v} (h : ∀ j, g (Pi.single j 1) = v j) :
    g = row v := by
  apply ContinuousLinearMap.ext
  intro w
  rw [row_apply]
  simp_rw [← h, ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Pi.single_apply]

theorem joint_jet (k : ℕ) {f : Hy (PS 4 → G)} {d e : Hy (PS 4 → Fin 4 → G)}
    (h : Ev (∀ x, HasFDerivAt f ((row (d x)).coprod (row (e x))) x)) (hv : ‖f 0‖ ≲[b] A)
    (hd : ∀ j, Ev (ContDiffAt ℝ k (fun y => d y j) 0))
    (hd' : ∀ j, JetAt b k A (fun y => d (y, 0) j) 0)
    (he : ∀ j, JetAt b k A (fun y => e y j) 0) :
    JetAt b (k + 1) A f 0 := by
  refine joint_aux k h hv ?_ (.sum (fun j _ => (hd' j).map _)) (.sum (fun j _ => (he j).map _))
  have h' : Ev (∀ j, ContDiffAt ℝ k (fun y => d y j) 0) := eventually_all.mpr hd
  filter_upwards [h'] with _ g
  unfold row
  exact ContDiffAt.sum fun j _ => (rank1 j).contDiff.comp_contDiffAt _ (g j)

open Asymptotics

/-- If f has a first order expansion in frequency with quadratic
error uniform in position, and expanded terms are differentiable
in position, we can differentiate jointly. -/
theorem joint_deriv {f : PS 4 → G} {d : V 4 → Fin 4 → G} {ξ x : V 4} {e : V 4 →L[ℝ] G}
    (he : HasFDerivAt (fun y => f (ξ, y)) e x)
    (hd : ∀ j, DifferentiableAt ℝ (fun y => d y j) x)
    {C : ℝ}
    (h : ∀ y k, ‖k‖ ≤ 1 → ‖f (ξ + k, y) - (f (ξ, y) + ∑ j, k j • d y j)‖ ≤ C * ‖k‖ ^ 2) :
    HasFDerivAt f ((row (d x)).coprod e) (ξ, x) := by
  let g (p : PS 4) := f (ξ, p.2) + ∑ j, (p.1 j - ξ j) • d p.2 j
  have dg : HasFDerivAt g ((row (d x)).coprod e) (ξ, x) := by
    have hg (j : Fin 4) : HasFDerivAt (fun p => (p.1 j - ξ j) • d p.2 j)
        ((rank1 j (d x j)).comp (ContinuousLinearMap.fst ℝ (V 4) (V 4))) (ξ, x) := by
      have h1 := (hd j).hasFDerivAt.comp (ξ, x) (f := Prod.snd) hasFDerivAt_snd
      have h2 := (hasFDerivAt_apply (𝕜 := ℝ) j ξ).comp (ξ, x) (f := Prod.fst) hasFDerivAt_fst
      refine ((h2.sub_const (ξ j)).smul h1).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun _ => ?_; simp [rank1]
    refine ((he.comp (ξ, x) (f := Prod.snd) (g := fun y => f (ξ, y)) hasFDerivAt_snd).add
      (.fun_sum (fun j _ => hg j))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun _ => ?_
    simp [row_apply, rank1, add_comm]
  have h' : (fun p => f p - g p) =o[𝓝 (ξ, x)] fun p => p - (ξ, x) := by
    refine isLittleO_iff.mpr fun c hc => ?_
    have ht : Tendsto (fun p : PS 4 => ‖p.1 - ξ‖) (𝓝 (ξ, x)) (𝓝 0) := by
      have : ContinuousAt (fun p : PS 4 => ‖p.1 - ξ‖) (ξ, x) := by fun_prop
      simpa [ContinuousAt] using this
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), (ht.const_mul C).eventually
      (gt_mem_nhds (show C * 0 < c by simpa))] with p hp hq
    refine le_trans ?_ (mul_le_mul hq.le (norm_fst_le _) (norm_nonneg _) hc.le)
    rw [mul_assoc]
    simpa [g, sq] using h p.2 _ hp.le
  exact .of_isLittleO ((h'.add dg.isLittleO).congr (fun _ => by simp [g]; abel) (fun _ => rfl))

/-- Rescaling the frequency variable. -/
theorem row_scale {f : PS 4 → G} {d e : Fin 4 → G} (x ξ : V 4) (L : ℝ) (p : PS 4)
    (hf : HasFDerivAt f ((row d).coprod (row e)) (ξ + L • p.1, x + p.2)) :
    HasFDerivAt (fun q => f (ξ + L • q.1, x + q.2))
      ((row (fun j => L • d j)).coprod (row e)) p := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_smul L).const_add ξ
  refine (hf.comp p (f := fun q => (ξ + L • q.1, x + q.2))
    (h.prodMk (hasFDerivAt_snd.const_add x))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun _ => ?_
  simp [row_apply, Finset.smul_sum, smul_comm L]

end

/-! ## Frequency Taylor expansion -/

-- Uniform set of contract prerequisites throughout internal lemmas.

set_option linter.unusedSectionVars false

variable [BaseAPI] [RoughAPI] [LocalGeoAPI] [LocalSobAPI]
  [SymbolAlg] [TorAPI] [Fintype I] [Fintype J]
variable [HPeriod]

namespace Zone

def dot (k X : V 4) : ℂ := Complex.I * (k ⬝ᵥ X)

def head (k : V 4) : V 4 := ‖k‖⁻¹ • k

def error (k X : V 4) : ℂ :=
  dot (head k) X ^ 2 * tail2 (dot k X)

theorem phase_expand (k X : V 4) :
    plusExp k X = 1 + dot k X + ‖k‖ ^ 2 * error k X := by
  have h : ‖k‖ • head k = k := by
    by_cases h : k = 0
    · simp [h]
    rw [head, smul_smul, mul_inv_cancel₀ (by simpa), one_smul]
  have : ‖k‖ * dot (head k) X = dot k X := by
    rw [dot, mul_left_comm, ← Complex.ofReal_mul, ← smul_eq_mul ‖k‖,
      ← smul_dotProduct, h, dot]
  rw [error, ← mul_assoc, ← mul_pow, this]
  exact exp_tail2 _

variable (z : Zone)

def tail [UIdx] (k : V 4) (x y : ESU) := error k (z.X y - z.X x)

theorem cd_dot : ContDiff ℝ ∞ (fun p : PS 4 => dot p.1 p.2) := by
  change ContDiff ℝ ∞ (fun p : PS 4 => Complex.I * Complex.ofRealCLM (∑ i, p.1 i * p.2 i))
  fun_prop

theorem coeff_tail {k : Hy (V 4)} (hk : Ev (‖k‖ ≤ 1)) (x : Hy ESU) :
    Coeff b 1 (z.tail k x) := by
  have ht := (z.coeff_X .base).sub (Coeff.const ((z.coeff_X .base).val x))
  have hk' : Ev (‖head k‖ ≤ 1) := by
    apply Ev.of_forall; intro i
    rw [head, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hh : Coeff .base 1 (fun y => dot (head k) (z.X y - z.X x)) :=
    coeff_smooth cd_dot ((Coeff.const (show ‖head k‖ ≲[.base] 1 by aprice [hk'])).prodMk ht)
  have hg : Coeff .base 1 (fun y => dot k (z.X y - z.X x)) :=
    coeff_smooth cd_dot ((Coeff.const (by aprice [hk])).prodMk ht)
  unfold tail error
  simpa [sq] using
    ((hh.mul hh).mul (coeff_smooth cd_tail2 hg)).mono_budget b.base_le

def coord [UIdx] (j : Fin 4) (x : ESU) : ℂ := z.X x j

theorem coeff_coord' (j : Fin 4) : Coeff b 1 (z.coord j) :=
  ((z.coeff_X b).apply j).ofReal

def dFreq [UIdx] (T : COp I J) (e d : ESU → ℂ) (i : I) (ξ : V 4) (x : ESU) (j : Fin 4) :=
  (-Complex.I) • z.diff T e d i (z.coord j) ξ x

theorem expand [UIdx] (T : COp I J) (e d : ESU → ℂ) (i : I) (ξ k : V 4) (x : ESU) :
    z.rsp T e d i (ξ + k) x - (z.rsp T e d i ξ x + ∑ j, k j • z.dFreq T e d i ξ x j) =
      (‖k‖ ^ 2 : ℂ) • z.rsp T e (d * z.tail k x) i ξ x := by
  simp only [dFreq, ← smul_assoc, dispatch_R, dispatch_diff]
  simp only [← map_smul, ← map_sum, ← map_add, ← map_sub]
  congr 1
  funext y
  rw [Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
  have h : dot k (z.X y - z.X x) * z.packet e d ξ x y =
      ∑ j, (k j * -Complex.I) * (z.packet e d ξ x y * (z.coord j x - z.coord j y)) := by
    simp only [dot, dotProduct, Pi.sub_apply, coord]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, ← h]
  simp only [packet, Pi.mul_apply, tail, phase_add]
  rw [phase_expand k]
  ring

def dSpace [UIdx] (T : COp I J) (e d : ESU → ℂ) (i : I) (ξ x : V 4) (j : Fin 4) :=
  ∑ k, z.s.cot x j k • Ederiv k (z.rsp T e d i ξ) (z.s.pt x)

variable {z} {T : Hy (COp I J)} {e d : Hy (ESU → ℂ)}

section
variable (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d)
  (i : I) (ξ : Hy (V 4))
include ht he hd

theorem quadratic :
    Ev (∃ C : ℝ, ∀ y k, ‖k‖ ≤ 1 →
      ‖z.rsp T e d i (ξ + k) y - (z.rsp T e d i ξ y + ∑ j, k j • z.dFreq T e d i ξ y j)‖ ≤
        C * ‖k‖ ^ 2) := by
  obtain ⟨C, _, _, h⟩ := b.uniform (fun p : ESU × V 4 => ‖p.2‖ ≤ 1)
    (fun p => ‖z.rsp T e (d * z.tail p.2 p.1) i ξ p.1‖)
    (fun _ => A * brk ξ ^ m)
    (fun p hp => rsp_bound ht he (hd.mul (z.coeff_tail hp p.1)) i ξ p.1)
  filter_upwards [h] with _ g
  refine ⟨C * |A * brk ξ ^ m|, fun y k hk => ?_⟩
  rw [expand, norm_smul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
  have r := g (y, k) hk
  rw [abs_norm] at r
  exact mul_le_mul_of_nonneg_right r (sq_nonneg _)

theorem diff_space :
    Ev (∀ x, HasFDerivAt (fun y => z.rsp T e d i ξ (z.s.pt y))
      (row (z.dSpace T e d i ξ x)) x) := by
  filter_upwards [(regular_rsp ht he hd i ξ).cm_one] with _ g x
  have c := (z.s.cmAt_pt (x := x) (by simp)).mp (g _)
  exact (c.differentiableAt (by simp)).hasFDerivAt.congr_fderiv (eq_row _ (z.s.fderiv_pt (g _)))

/-- Joint derivative of a response in chart variables, at every point. -/
theorem rsp_deriv :
    Ev (∀ ξ x, HasFDerivAt (fun p : PS 4 => z.rsp T e d i p.1 (z.s.pt p.2))
      ((row (z.dFreq T e d i ξ (z.s.pt x))).coprod (row (z.dSpace T e d i ξ x))) (ξ, x)) := by
  refine ev_forall.mpr fun ξ => ?_
  have h : Ev (∀ j, Differentiable ℝ (fun y => z.dFreq T e d i ξ (z.s.pt y) j)) := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [diff_space ht (he.mul (z.coeff_coord' j)) hd i ξ,
      diff_space ht he (hd.mul (z.coeff_coord' j)) i ξ] with _ a c y
    exact ((a y).differentiableAt.sub (c y).differentiableAt).const_smul (-Complex.I)
  filter_upwards [quadratic ht he hd i ξ, diff_space ht he hd i ξ, h] with _ q g c x
  obtain ⟨C, q⟩ := q
  apply joint_deriv (d := fun y => z.dFreq T e d i ξ (z.s.pt y))
    (C := C)
  · exact g x
  · exact fun j => c j x
  · exact fun y => q (z.s.pt y)

end

/-! ## Sharp jets by induction -/

def Sharp (z : Zone) (b : Budget) (A : Hy ℝ) (i : I) (J : Type) (ξ x : Hy (V 4)) (k : ℕ)
    [Fintype J] : Prop :=
  ∀ {m : ℝ} {T : Hy (COp I J)} {e d : Hy (ESU → ℂ)},
    Touches b A m T → z.Lit b e → z.Lit b d →
    JetAt b k (A * brk ξ ^ m)
      (fun p : PS 4 => z.rsp T e d i (ξ + brk ξ • p.1) (z.s.pt (x + p.2))) 0

variable {i : I} {ξ x : Hy (V 4)} {k : ℕ}

def spin : Arr J →L[ℝ] Arr J :=
  (-Complex.I) • ContinuousLinearMap.id ℝ _

theorem spin_apply (v : Arr J) : spin v = (-Complex.I) • v := rfl

theorem boost : brk ξ * (A * brk ξ ^ (m - 1)) ≲[b] A * brk ξ ^ m := by
  aprice [show Ev (1 ≤ brk ξ) from .of_forall (one_le_brk _)]

theorem jet_var : JetAt b k (brk ξ) (fun p : PS 4 => ξ + brk ξ • p.1) 0 := by
  refine .add (.const (by aprice [show Ev (‖ξ‖ ≤ brk ξ) from .of_forall (norm_le_brk _)])) ?_
  have h : JetAt b k 1 (fun p : PS 4 => p.1) 0 := (JetAt.id (by simp; aprice [])).fst
  simpa only [mul_one] using h.const_smul (c := brk ξ) .rfl

namespace Sharp
variable (sh : z.Sharp b A i J ξ x k)
include sh

theorem form {F : Hy (V 4 → ESU → Arr J)} (h : z.Form b A i m (@F)) :
    JetAt b k (A * brk ξ ^ m)
      (fun p : PS 4 => F (ξ + brk ξ • p.1) (z.s.pt (x + p.2))) 0 := by
  induction h with
  | atom ht he hd => exact sh ht he hd
  | zero => exact JetAt.zero
  | add _ _ ih ig => exact ih.add ig
  | up j _ ih =>
    have g := (((jet_var (ξ := ξ)).apply j).smul (ih.map spin) (.const _)).mono boost
    simpa only [spin_apply, ← smul_assoc, Complex.real_smul, mul_comm (-Complex.I),
      Pi.smul_apply] using g

section
variable (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d)
include ht he hd

/-- Frequency row: joint regularity (ignore order gain here). -/
theorem cd_freq (j : Fin 4) :
    Ev (ContDiffAt ℝ k (fun p : PS 4 =>
      brk ξ • z.dFreq T e d i (ξ + brk ξ • p.1) (z.s.pt (x + p.2)) j) 0) :=
  (((sh ht (he.mul (z.coeff_coord' j)) hd).sub (sh ht he (hd.mul (z.coeff_coord' j)))).map
    spin |>.const_smul (c := brk ξ) .rfl).cd

variable (hx : Ev (‖x‖ ≤ z.r))
include hx

/-- Frequency row: sharp bounds for pure frequency jets, through
separation with frozen output location. -/
theorem jet_freq (j : Fin 4) :
    JetAt b k (A * brk ξ ^ m)
      (fun v => brk ξ • z.dFreq T e d i (ξ + brk ξ • v) (z.s.pt x) j) 0 := by
  have g : Ev (z.region (z.s.pt x)) := by
    filter_upwards [hx] with _ hx using
      ⟨z.s.valid_pt x, by rwa [z.s.focus_pt (z.widen hx)]⟩
  obtain ⟨F, hf, eq⟩ := separate_form ht he hd i (z.separates_X j g)
  have a : JetAt b k 1 (fun v => ((v, 0) : PS 4)) 0 :=
    (JetAt.id (by simp; aprice [])).prodMk .zero
  refine (((a.comp_left (sh.form hf) (.const _)).map spin).const_smul (c := brk ξ) .rfl
    |>.mono boost).congr ?_
  filter_upwards [eq] with _ g
  exact .of_forall fun v => by simp only [add_zero, ← g _ _ rfl]; rfl

/-- Space row: sharp joint jets. -/
theorem jet_space (j : Fin 4) :
    JetAt b k (A * brk ξ ^ m)
      (fun p : PS 4 => z.dSpace T e d i (ξ + brk ξ • p.1) (x + p.2) j) 0 := by
  have a : JetAt b k 1 (fun p : PS 4 => z.s.cot (x + p.2)) 0 := by
    have g : JetAt b k 1 (fun p : PS 4 => p.2) 0 := (JetAt.id (by simp; aprice [])).snd
    refine g.comp_left (.comp_add_left x ?_) (.const _)
    simpa using Patch.jet_cot z.s b (hx.mono fun h => z.widen h) k
  refine JetAt.sum fun l _ => ?_
  obtain ⟨F, hf, eq⟩ := d_form ht he hd i l
  have hc : JetAt b k 1 (fun p : PS 4 => z.s.cot (x + p.2) j l) 0 :=
    (a.apply j).apply l
  have g := hc.smul (sh.form hf) (.const _)
  simp only [one_mul] at g
  refine g.congr ?_
  filter_upwards [eq] with _ eq using .of_forall fun p => by simp only [eq]

end

theorem next (hx : Ev (‖x‖ ≤ z.r)) : z.Sharp b A i J ξ x (k + 1) := by
  intro m T e d ht he hd
  refine joint_jet k ?_ ?_ (sh.cd_freq ht he hd) ?_ (sh.jet_space ht he hd hx)
  · filter_upwards [rsp_deriv ht he hd i] with _ g p using row_scale _ _ _ _ (g _ _)
  · exact (sh ht he hd).val
  · simpa only [add_zero] using sh.jet_freq ht he hd hx

end Sharp

theorem sharp (hx : Ev (‖x‖ ≤ z.r)) : z.Sharp b A i J ξ x k := by
  induction k with
  | zero =>
    intro m T e d ht he hd
    apply JetAt.of_order_zero
    · filter_upwards [rsp_deriv ht he hd i] with _ g
      refine (contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun p => ?_)).contDiffAt
      exact (row_scale x ξ (brk ξ) p (g _ _)).continuousAt
    · simpa using rsp_bound ht he hd i ξ (z.s.pt x)
  | succ _ ih => exact ih.next hx

theorem rsp_symbol (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d)
    (hx : Ev (‖x‖ ≤ z.r)) :
    SymbolAt b A m (fun p : PS 4 => z.rsp T e d i p.2 (z.s.pt p.1)) x ξ := by
  unfold SymbolAt
  intro k
  have h : JetAt b k 1 (fun p : PS 4 => p) 0 := .id (by simp; aprice [])
  exact (h.snd.prodMk h.fst).comp_left
    (sharp (i := i) (ξ := ξ) hx ht he hd) (.const _)

end Zone

/-! ## The probe and pulled symbol -/

variable {T : Hy (COp I J)} {d e : Hy (V 4 → ℝ)}

namespace Zone

variable (z : Zone)

theorem lit_push (hd : Bump b 1 d) (hs : Ev (∀ x, z.r < ‖x‖ → d x = 0))
    {g : Hy (V 4 → ℝ)} (hg : ∀ x : Hy (V 4), Ev (‖x‖ ≤ 25 / 64) → AllJetAt b 1 g x) :
    z.Lit b (fun p => (z.s.pushFn d g p : ℝ)) := by
  refine ⟨Coeff.ofReal (by simpa using hd.coeff_pushFn z.s hg), ?_⟩
  filter_upwards [hs] with _ hs p hp
  by_cases h : z.s.valid p
  · simp [Patch.pushFn, h, hs (z.s.focus p) (lt_of_not_ge fun a => hp ⟨h, a⟩)]
  · simp [Patch.pushFn, h]

theorem wave_plane [UIdx] {d : V 4 → ℝ} (hs : ∀ x, z.r < ‖x‖ → d x = 0)
    (i : I) (ξ : V 4) :
    coeff (z.wave (fun p => (z.s.pushFn d (fun _ => 1) p : ℝ)) ξ i) =
      z.s.plane d ξ (unit i) := by
  rw [Patch.plane]
  congr 1
  ext p j
  by_cases h : z.s.valid p
  · by_cases a : ‖z.s.focus p‖ ≤ z.r
    · simp [wave, Patch.pushFn, h, phase, z.X_eq ⟨h, a⟩, Complex.real_smul, mul_assoc]
    · simp [wave, Patch.pushFn, h, hs _ (lt_of_not_ge a)]
  · simp [wave, Patch.pushFn, h]

theorem probe_bound (ht : Touches b A m T) (hd : Bump b 1 d) (he : Bump b 1 e)
    (hs : Ev (∀ x, z.r < ‖x‖ → d x = 0)) (hs' : Ev (∀ x, z.r < ‖x‖ → e x = 0))
    (x ξ : Hy (V 4)) (hx : Ev (‖x‖ ≤ z.r)) (hg : Ev (∀ᶠ y in 𝓝 x, e y = 1)) :
    SymbolAt b A m (z.s.probe d T) x ξ := by
  have g := z.lit_push hd hs (g := fun _ => 1) (fun _ _ => .const (by simp; aprice []))
  have f := z.lit_push he hs' (g := fun y => z.s.half y ^ 2) (fun y hy => by
    have h := Patch.jet_half z.s b hy
    simpa [sq] using h.mul h)
  refine SymbolAt.matrix fun j i =>
    ((rsp_symbol (i := i) ht f g hx).apply j).congr ?_
  filter_upwards [hg, hs, hx] with _ hg hs hx
  filter_upwards [continuousAt_fst.eventually hg,
    continuousAt_fst.norm.eventually (gt_mem_nhds (hx.trans_lt z.lt))] with p h hp
  have eq : z.s.pushFn e (fun y => z.s.half y ^ 2) (z.s.pt p.1) = z.s.half p.1 := by
    simp [Patch.pushFn, z.s.valid_pt, z.s.focus_pt (hp.trans z.small).le, h,
      sq, (z.s.half_pos _).ne']
  simp only [Patch.probe_apply, rsp, eq, phase,
    z.X_pt hp.le, phase_neg, Pi.smul_apply, smul_eq_mul]
  rw [act_apply, z.wave_plane hs, mul_comm _ (z.s.half p.1 : ℂ)]

end Zone

/-- Exact symbol bound from touches. -/
theorem probe (ht : Touches b A m T) (hd : Bump b 1 d) (s : Hy Patch)
    (x ξ : Hy (V 4)) {r : ℝ} (hr : r < 25 / 64) (hx : Ev (‖x‖ ≤ r)) :
    SymbolAt b A m (s.probe d T) x ξ := by
  obtain ⟨R, h, hR⟩ := exists_between hr
  obtain ⟨e, he, hg⟩ := cap hR
  obtain ⟨a, ha, hs⟩ := hd.supp
  obtain ⟨c, hc, hs'⟩ := he.supp
  obtain ⟨z, rfl, eq⟩ := Zone.exists_zone (@s) (max_lt hr (max_lt ha hc))
  refine z.probe_bound ht hd (he.mono_budget b.base_le) ?_ ?_ x ξ ?_ ?_
  · exact hs.mono fun g y hy => g y ((show a ≤ z.r by rw [eq]; simp).trans_lt hy)
  · exact hs'.mono fun g y hy => g y ((show c ≤ z.r by rw [eq]; simp).trans_lt hy)
  · exact hx.mono fun g => g.trans (by rw [eq]; simp)
  · filter_upwards [hx] with _ hx
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (hx.trans_lt h))]
      with y hy using hg y hy.le

theorem pulled_local {s : Hy Patch} (hd : Bump b 1 d)
    {r : ℝ} (hr : r < 1 / 2) (hs : Ev (∀ x, r < ‖x‖ → d x = 0))
    (hp : ∀ x ξ : Hy (V 4), Ev (‖x‖ ≤ r) → SymbolAt b A m (s.probe e T) x ξ) :
    TorSymbol b A m (s.pullSym d e T) where
  per := .of_forall fun _ _ _ => by simp only [Patch.pullSym_apply, intoCube_add]
  jet x ξ := by
    by_cases h : Ev (‖intoCube x‖ ≤ r)
    · have g : SymbolAt b A m (fun p => d p.1 • s.probe e T p) (intoCube x) ξ := by
        simpa using (SymbolAt.posOnly (hd.jet _) ξ).smul (hp _ ξ h)
      refine .of_box (g.box.congr ?_)
      filter_upwards [h] with _ h
      have t : Tendsto (fun p : PS 4 => x + p.1) (𝓝 0) (𝓝 x) := by
        simpa using (show ContinuousAt (fun p : PS 4 => x + p.1) 0 by fun_prop).tendsto
      filter_upwards [t.eventually (eventually_intoCube (h.trans_lt hr))] with p hp
      simp [Patch.pullSym_apply, hp, add_comm p.1 (intoCube x)]
    · refine SymbolAt.zero.congr ?_
      filter_upwards [hs, ev_not.mpr h] with _ hs h
      filter_upwards [continuousAt_fst.eventually (continuous_norm_intoCube.continuousAt.eventually
        (lt_mem_nhds (lt_of_not_ge h)))] with p g
      rw [Patch.pullSym_apply, hs _ g, zero_smul]

theorem pulled (ht : Touches b A m T) (hd : Bump b 1 d) (he : Bump b 1 e) (s : Hy Patch) :
    TorSymbol b A m (s.pullSym d e T) := by
  obtain ⟨r, hr, hs⟩ := hd.supp
  exact pulled_local hd (hr.trans (by norm_num)) hs (fun x ξ => probe ht he s x ξ hr)

/-! ## Exact reconstruction by torus quantization -/

theorem osc_cancel (k : Λ 4) (x : V 4) :
    osc k x * conj (osc k (intoCube x)) = 1 := by
  obtain ⟨p, h⟩ := intoCube_shift x
  rw [h, tper_osc k x p, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_osc]
  simp

/-- Torus pull identity. The minimal hypothesis here also covers
a priori unsmooth operators in the short-range criterion. -/
theorem pull_identity (ht : ∀ u : Hy (CField I), Full u → Ev (Fits 1 (T u)))
    (hd : Bump b 1 d) (he : Bump b 1 e) (s : Hy Patch) :
    Ev (s.pull d ⊚ T ⊚ (s.pull e)† = torLeft (s.pullSym d e T)) := by
  have h : Ev (∀ i, (s.pull d ⊚ T ⊚ (s.pull e)†).col i =
      (torLeft (s.pullSym d e T)).col i) := by
    refine ev_forall.mpr fun i => ?_
    filter_upwards [hd.cubeCut, he.cubeCut,
      ht _ (full_plane he s (freq i.1) (unit i.2))] with _ hd he hf
    have eq : s.plane e (freq i.1) (unit i.2) = (s.pull e)†.col i := by
      simp only [Patch.plane, phase_freq, ← MatOp.ap_unit]
      exact (s.rep_push he (TorRep.rep_unit i)).coeff_eq
    rw [MatOp.mul_col, MatOp.mul_col, ← eq,
      ← (s.rep_pull hd (CRep.to_fn hf)).vanalyze_eq, torLeft_col]
    congr 1
    ext x j
    simp [Patch.pullFn, Patch.pullSym_apply, Patch.probe_apply, phase_freq,
      Complex.real_smul]
    calc
      _ = _ := (one_mul _).symm
      _ = _ := by rw [← osc_cancel i.1 x]; ring
  exact h.mono fun g => MatOp.ext_col g

/-! ## Implantation

To test commutators through implantation, we use covariance of the
patch pull with respect to momentum and scalar multiplication. For
momentum we account for the differentiated cutoffs; for the clock
(a potentially *large* multiplier) we center it in each chart.
-/

namespace Plant

abbrev Tile (I J : Type) := MatOp (Λ 4 × I) (Λ 4 × J)

def center [UIdx] (s : Patch) (f : ESU → ℂ) (p : ESU) := f p - f (s.pt 0)

theorem center_clock (s : Hy Patch) (d : Bool)
    (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 25 / 64)) :
    AllJetAt b 1 (fun y => center s (clockFn d) (s.pt y)) x := by
  let k : ℤ := if d then 1 else -1
  let f (y : V 4) := (8 * Complex.I * k) * (y 0)
  have cf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun y : V 4 => (8 * Complex.I * k) * Complex.ofRealCLM (y 0))
    fun_prop
  have hr : AllJetAt .base 1 (fun _ => (Period.rad : ℂ)⁻¹) x :=
    .const (by simp; aprice [show Ev (1 ≤ Period.rad) from .of_forall Period.valid])
  have hf := limited_jet (x := x) (b := .base) cf (by aprice [hx])
  have g : AllJetAt .base 1 (fun y => tail1 (f y * (Period.rad : ℂ)⁻¹)) x := by
    have h := hf.mul hr
    simp only [one_mul] at h
    exact h.comp_left (limited_jet cd_tail1 (by aprice [h.val]))
  have u : AllJetAt .base 1 (fun _ => tchar k s.t) x := .const (by simp; aprice [])
  have j := ((u.mul hf).mul g).mono_budget b.base_le
  simp only [one_mul] at j
  refine j.congr (.of_forall ?_)
  intro i
  refine .of_forall fun y => ?_
  have h : tchar k (8 * y 0) = Complex.exp (f y * (Period.rad : ℂ)⁻¹) := by
    unfold tchar tau f
    congr 1
    push_cast
    ring
  have hr : (Period.rad : ℂ) ≠ 0 := by exact_mod_cast Period.rad_pos.ne'
  change Period.rad * tchar k (s.t + 8 * y 0) - Period.rad * tchar k (s.t + 8 * 0) = _
  rw [tchar_add, h, exp_tail1, mul_zero, add_zero]
  field_simp
  ring

theorem center_coeff {s : Hy Patch} {f : Hy (ESU → ℂ)} (h : Coeff b A f) :
    Coeff b A (center s f) := h.sub (.const (h.val (s.pt 0)))

/-- A multiplier under consideration, with cheap centered coefficients
for any patch cutoff. -/
structure Lamp (b : Budget) (f : Hy (ESU → ℂ)) : Prop where
  coeff : ∃ B : Hy ℝ, Coeff b B f
  tor (s : Hy Patch) {a : Hy (V 4 → ℝ)} :
    Bump b 1 a → TorCoeff b 1 (s.coeffTor a (center s f))

theorem lamp_clock (d : Bool) : Lamp b (clockFn d) where
  coeff := ⟨_, coeff_clockFn d⟩
  tor s _ ha := by
    unfold Patch.coeffTor
    simpa only [one_mul] using Patch.torCoeff_of_local ha (center_clock s d)

theorem lamp_coeff {f : Hy (ESU → ℂ)} (h : Coeff b 1 f) : Lamp b f where
  coeff := ⟨_, h⟩
  tor s _ ha := by simpa using Patch.torCoeff_coeffTor s ha (center_coeff (s := s) h)

/-- Cutoff a dominates d. -/
def Covers (a d : Hy (V 4 → ℝ)) : Prop :=
  Ev (∀ x, d x ≠ 0 → a x = 1)

theorem scalar_commute [UIdx] (s : Patch) {d} (hd : CubeCut d)
    {f : ESU → ℂ} (hp : Per f) (hf : Continuous f)
    {g : V 4 → ℂ} (ht : TPer g) (hg : Continuous g)
    (he : ∀ x, d x ≠ 0 → f (s.pt x) = g x) :
    s.pull (I := I) d ⊚ scalarOp f = torScalarOp g ⊚ s.pull d ∧
      scalarOp f ⊚ (s.pull (I := I) d)† = (s.pull d)† ⊚ torScalarOp g := by
  refine ⟨s.comm_scalar hd hp hf ht hg he, ?_⟩
  have h := s.comm_scalar (I := I) hd (f := star f) (g := star g)
    (fun p => by simp only [Pi.star_apply, hp p])
    hf.star (fun x i => by simp only [Pi.star_apply, ht x i]) hg.star
    (fun x hx => by simp only [Pi.star_apply, he x hx])
  have k := congrArg MatOp.dag h
  rw [MatOp.dag_mul, MatOp.dag_mul, dag_scalarOp, dag_torScalarOp] at k
  simpa using k

variable {W : Hy (Tile I J)} {s : Hy Patch} {a : Hy (V 4 → ℝ)}
  {f : Hy (ESU → ℂ)} {v : Hy (ESU → V 4)}

theorem scalar_comm (hf : Lamp b f) (ha : Bump b 1 a) (hd : Bump b 1 d) (cd : Covers a d)
    {g : Hy (V 4 → ℂ)} (eg : Ev (g = s.coeffTor a (center s f))) :
    Ev (s.pull (I := I) d ⊚ scalarOp (center s f) = torScalarOp g ⊚ s.pull d ∧
      scalarOp (center s f) ⊚ (s.pull (I := I) d)† = (s.pull d)† ⊚ torScalarOp g) := by
  obtain ⟨_, c⟩ := hf.coeff
  have f' := center_coeff (s := s) c
  have t := hf.tor s ha
  filter_upwards [cd, hd.cubeCut, hd.inCube, f'.per, f'.cont, t.per, t.cd 0, eg]
    with _ cd hd hs hp hc ht ht' he
  rw [he]
  refine scalar_commute s hd hp hc ht ht'.continuous ?_
  intro x hx
  rw [s.coeffTor_pt _ _ (le_of_not_gt fun h => hx (hs _ h)), cd _ hx, one_smul]

def twist [UIdx] (g : V 4 → ℂ) (W : Tile I J) :=
  torScalarOp g ⊚ W - W ⊚ torScalarOp g

theorem implant_eqB [UIdx] (s : Patch) (d e : V 4 → ℝ) (W : Tile I J) :
    s.implant d e W = (s.pull d)† ⊚ W ⊚ s.pull e := rfl

theorem scalar_step (ht : TorPDO b A m W) (hf : Lamp b f) (ha : Bump b 1 a)
    (hd : Bump b 1 d) (he : Bump b 1 e) (cd : Covers a d) (ce : Covers a e) (s : Hy Patch) :
    Ev ((Probe.scalar f).ad (s.implant d e W) =
      s.implant d e (twist (s.coeffTor a (center s f)) W)) := by
  obtain ⟨_, c⟩ := hf.coeff
  have f' := center_coeff (s := s) c
  have t := hf.tor s ha
  have ed := (scalar_comm (I := J) (s := s) hf ha hd cd (.of_forall rfl)).mono fun h => h.2
  have ee := (scalar_comm (I := I) (s := s) hf ha he ce (.of_forall rfl)).mono fun h => h.1
  have aux (K : Type) : Ev (scalarOp (I := K) f =
      scalarOp (center s f) + f (s.pt 0) • 1) := by
    apply Ev.of_forall; intro i
    unfold center
    rw [← Pi.sub_def, map_sub, scalarOp_const, sub_add_cancel]
  simp only [Probe.ad, Probe.op, implant_eqB, twist]
  matcalc [aux J, aux I, ed, ee] using [ht.ready, hd.ready_pull (I := J) s, he.ready_pull (I := I) s,
    (f'.smooth_scalarOp (I := J)).ready, (f'.smooth_scalarOp (I := I)).ready,
    (t.pdo_torScalarOp (I := J)).ready, (t.pdo_torScalarOp (I := I)).ready]

def tilt [UIdx] (w : V 4 → V 4) (W : Tile I J) :=
  torMomOp w ⊚ W - W ⊚ torMomOp w

theorem dag_torMom [UIdx] (w : V 4 → V 4) :
    (torMomOp (I := I) w)† = torMomOp w := by
  unfold torMomOp
  dsimp only
  matcalc

theorem tor_mom (hv : Coeff b 1 v) (ha : Bump b 1 a) (s : Hy Patch) :
    TorCoeff b 1 (s.vectorTor a v) := by
  simpa using Patch.torCoeff_vectorTor s ha hv

theorem dir_bump (hd : Bump b 1 d) {w : Hy (V 4 → V 4)} (hw : TorCoeff b 1 w) :
    Bump b 1 (bumpDir w d) := by
  simpa using Patch.bump_bumpDir hd hw

theorem mom_comm (hv : Coeff b 1 v) (ha : Bump b 1 a) (hd : Bump b 1 d) (cd : Covers a d)
    (s : Hy Patch) :
    Ev (s.pull (I := I) d ⊚ momOp v = torMomOp (s.vectorTor a v) ⊚ s.pull d +
      Complex.I • s.pull (bumpDir (s.vectorTor a v) d)) := by
  have t := tor_mom hv ha s
  filter_upwards [cd, hd.inCube, hd.cd 1, hv.per, hv.cont, t.per, t.cd 0]
    with _ cd hs hd hp hc ht ht'
  refine s.mom_pull hs (by simpa using hd) hp hc ht ht'.continuous ?_
  intro x hx
  rw [s.vectorTor_pt _ _ (le_of_not_gt fun h => hx (hs _ h)), cd _ hx, one_smul]

theorem mom_step (ht : TorPDO b A m W) (hv : Coeff b 1 v) (ha : Bump b 1 a)
    (hd : Bump b 1 d) (he : Bump b 1 e) (cd : Covers a d) (ce : Covers a e) (s : Hy Patch) :
    Ev (let w := s.vectorTor a v
        (Probe.vector v).ad (s.implant d e W) = s.implant d e (tilt w W) +
          (-Complex.I) • (s.implant (bumpDir w d) e W + s.implant d (bumpDir w e) W)) := by
  have t := tor_mom hv ha s
  have ee := mom_comm (I := I) hv ha he ce s
  have ed := MC.lift (mom_comm (I := J) hv ha hd cd s) (fun X => X†)
  simp only [MatOp.dag_mul, MatOp.dag_add, dag_momOp, dag_torMom] at ed
  simp only [Probe.ad, Probe.op, implant_eqB, tilt]
  matcalc [ed, ee] using [ht.ready, hd.ready_pull (I := J) s, he.ready_pull (I := I) s,
    (dir_bump hd t).ready_pull (I := J) s, (dir_bump he t).ready_pull (I := I) s,
    (hv.smooth_momOp (I := J)).ready, (hv.smooth_momOp (I := I)).ready,
    (t.pdo_torMomOp (I := J)).ready, (t.pdo_torMomOp (I := I)).ready]

/-! A common cutoff can cover an internal finite family of bumps. -/

def Off (d : V 4 → ℝ) (r : ℝ) := ∀ x, r < ‖x‖ → d x = 0

theorem off_mono {d} {r t} (h : Off d r) (g : r ≤ t) : Off d t :=
  fun x hx => h x (lt_of_le_of_lt g hx)

theorem off_total (d e) :
    (∀ r, Off d r → Off e r) ∨ (∀ r, Off e r → Off d r) := by
  by_contra! h
  obtain ⟨⟨r, dr, er⟩, ⟨t, et, dt⟩⟩ := h
  rcases le_total r t with h | h
  · exact dt (off_mono dr h)
  · exact er (off_mono et h)

theorem off_peak {α : Type} [Fintype α] [Nonempty α] (d : α → V 4 → ℝ) :
    ∃ i, ∀ r, Off (d i) r → ∀ j, Off (d j) r := by
  classical
  suffices ∀ s : Finset α, ∃ i, ∀ r, Off (d i) r → ∀ j ∈ s, Off (d j) r by
    simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    obtain ⟨i, hi⟩ := ih
    rcases off_total (d i) (d j) with g | g
    · exact ⟨i, fun r h => by simpa using And.intro (g r h) (hi r h)⟩
    · exact ⟨j, fun r h => by simpa using And.intro h (hi r (g r h))⟩

variable {α : Hy Type} [∀ [UIdx], Fintype α] [∀ [UIdx], Nonempty α]

section
variable {d e : [UIdx] → α → V 4 → ℝ}

theorem off_family (hd : ∀ i : [UIdx] → α, Bump b 1 (d i)) :
    ∃ r < (25 / 64 : ℝ), Ev (∀ i, Off (d i) r) := by
  obtain ⟨i, h⟩ := ev_exists'.mp (.of_forall (off_peak d))
  obtain ⟨r, hr, g⟩ := (hd i).supp
  refine ⟨r, hr, ?_⟩
  filter_upwards [h, g] with _ h g using h r g

theorem covers_family (hd : ∀ i : [UIdx] → α, Bump b 1 (d i))
    (he : ∀ i : [UIdx] → α, Bump b 1 (e i)) :
    ∃ a : Hy (V 4 → ℝ), Bump b 1 a ∧ (∀ i : [UIdx] → α, Covers a (d i)) ∧
      (∀ i : [UIdx] → α, Covers a (e i)) := by
  obtain ⟨r, hr, gd⟩ := off_family hd
  obtain ⟨t, ht, ge⟩ := off_family he
  obtain ⟨a, ha, h⟩ := cap (max_lt hr ht)
  refine ⟨a, ha.mono_budget b.base_le, fun i => ?_, fun i => ?_⟩
  · exact gd.mono fun g x hx => h x
      (le_max_of_le_left (le_of_not_gt fun u => hx (g i x u)))
  · exact ge.mono fun g x hx => h x
      (le_max_of_le_right (le_of_not_gt fun u => hx (g i x u)))

end

/-- Atoms (sums of implantations), closed under linear combinations —
only the needed coefficient `-I`. The patch family s will be either
a singleton or the cylindrical mesh. -/
inductive Mix (s : [UIdx] → α → Patch) (b : Budget) (A : Hy ℝ) (m : ℝ) :
    Hy (COp I J) → Prop
  | atom {d e : [UIdx] → α → V 4 → ℝ} {T : [UIdx] → α → Tile I J}
      (ht : ∀ i : [UIdx] → α, TorPDO b A m (T i))
      (hd : ∀ i : [UIdx] → α, Bump b 1 (d i))
      (he : ∀ i : [UIdx] → α, Bump b 1 (e i)) :
      Mix (@s) b (@A) m (∑ i, (s i).implant (d i) (e i) (T i))
  | add {X Y : Hy (COp I J)} (hx : Mix (@s) b (@A) m X) (hy : Mix (@s) b (@A) m Y) :
      Mix (@s) b (@A) m (X + Y)
  | mul {X : Hy (COp I J)} (hx : Mix (@s) b (@A) m X) :
      Mix (@s) b (@A) m ((-Complex.I) • X)
  | congr {X Y : Hy (COp I J)} (hx : Mix (@s) b (@A) m X) (he : Ev (Y = X)) :
      Mix (@s) b (@A) m Y

theorem ev_sum {p q : [UIdx] → α → COp I J}
    (h : ∀ i : [UIdx] → α, Ev (p i = q i)) : Ev (∑ i, p i = ∑ i, q i) := by
  have g : Ev (∀ i, p i = q i) := ev_forall'.mpr h
  filter_upwards [g] with _ g using by simp only [g]

namespace Mix

variable {s : [UIdx] → α → Patch} {X : Hy (COp I J)}

section
variable {d e : [UIdx] → α → V 4 → ℝ} {T : [UIdx] → α → Tile I J}
  (ht : ∀ i : [UIdx] → α, TorPDO b A m (T i))
  (hd : ∀ i : [UIdx] → α, Bump b 1 (d i))
  (he : ∀ i : [UIdx] → α, Bump b 1 (e i))
include ht hd he

theorem scalar (hf : Lamp b f) :
    Mix s b A (m - 1) ((Probe.scalar f).ad (∑ i, (s i).implant (d i) (e i) (T i))) := by
  obtain ⟨a, ha, cd, ce⟩ := covers_family hd he
  let U : [UIdx] → α → Tile I J := fun i =>
    twist ((s i).coeffTor a (center (s i) f)) (T i)
  refine (atom (T := U) (fun i => (ht i).comm_scalar (hf.tor _ ha)) hd he).congr ?_
  have h : Ev (∀ i, (Probe.scalar f).ad ((s i).implant (d i) (e i) (T i)) =
      (s i).implant (d i) (e i) (U i)) :=
    ev_forall'.mpr fun i => scalar_step (ht i) hf ha (hd i) (he i) (cd i) (ce i) _
  filter_upwards [h] with _ h using by simp only [Probe.ad_sum, h]

theorem vector (hv : Coeff b 1 v) :
    Mix s b A m ((Probe.vector v).ad (∑ i, (s i).implant (d i) (e i) (T i))) := by
  obtain ⟨a, ha, cd, ce⟩ := covers_family hd he
  let w : [UIdx] → α → V 4 → V 4 := fun i => (s i).vectorTor a v
  have hw (i : [UIdx] → α) : TorCoeff b 1 (w i) := tor_mom hv ha (s i)
  refine Mix.congr ((atom (T := fun i => tilt (w i) (T i))
    (fun i => (ht i).comm_mom (hw i)) hd he).add
    ((atom (d := fun i => bumpDir (w i) (d i)) ht (fun i => dir_bump (hd i) (hw i)) he).add
      (atom (e := fun i => bumpDir (w i) (e i)) ht hd
        (fun i => dir_bump (he i) (hw i)))).mul) ?_
  simp only [Probe.ad_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine ev_sum ?_
  exact fun i => mom_step (ht i) hv ha (hd i) (he i) (cd i) (ce i) (s i)

end

theorem step (hx : Mix (@s) b (@A) m (@X)) {g : Probe} (hg : g.Valid false b) :
    Mix s b A (m - g.gain) (g.ad X) := by
  induction hx with
  | atom ht hd he =>
    cases g with
    | scalar f => exact scalar ht hd he (lamp_coeff hg)
    | clock d => exact scalar ht hd he (lamp_clock d)
    | vector v => simp only [Probe.gain, sub_zero]; exact vector ht hd he hg.1
  | add _ _ i j => simpa only [Probe.ad_add] using i.add j
  | mul _ i => simpa only [Probe.ad_smul] using i.mul
  | congr _ e i => exact i.congr (e.mono fun h => congrArg g.ad h)

variable (bound : ∀ {b : Budget} {n : ℝ} {d e : [UIdx] → α → V 4 → ℝ}
  {T : [UIdx] → α → Tile I J},
  (∀ i : [UIdx] → α, TorPDO b A n (T i)) →
  (∀ i : [UIdx] → α, Bump b 1 (d i)) →
  (∀ i : [UIdx] → α, Bump b 1 (e i)) →
  Shift b A n .F .F (∑ i, (s i).implant (d i) (e i) (T i)))
include bound

theorem shift (hx : Mix (@s) b (@A) m (@X)) : Shift b A m .F .F X := by
  induction hx with
  | atom t d e => exact bound t d e
  | add _ _ i j => exact i.add j
  | mul _ i => simpa using i.smul (-Complex.I)
  | congr _ e i => exact i.congr (e.mono fun h => h.symm)

theorem smooth {d e : [UIdx] → α → V 4 → ℝ} {T : [UIdx] → α → Tile I J}
    (ht : ∀ i : [UIdx] → α, TorPDO b A m (T i))
    (hd : ∀ i : [UIdx] → α, Bump b 1 (d i))
    (he : ∀ i : [UIdx] → α, Bump b 1 (e i)) :
    Smooth b A m (∑ i, (s i).implant (d i) (e i) (T i)) :=
  Adic.of_stable (fun c => Mix s c A)
    (fun _ _ _ h => h.shift bound)
    (fun _ _ _ h _ g => h.step g)
    (fun hc => .atom (fun i => (ht i).mono_budget hc)
      (fun i => (hd i).mono_budget hc) (fun i => (he i).mono_budget hc))

end Mix
end Plant

theorem implant {a : Hy (MSym 4 I J)} (ha : TorSymbol b A m a)
    (hd : Bump b 1 d) (he : Bump b 1 e) (s : Hy Patch) :
    Smooth b A m (s.implant d e (torLeft a)) := by
  have h := Plant.Mix.smooth (s := fun _ : Unit => s) (T := fun _ => torLeft a)
    (d := fun _ => d) (e := fun _ => e) ?_ (fun _ => ha.pdo) (fun _ => hd) (fun _ => he)
  · simpa using h
  · intro b n d e T ht hd he
    constructor
    intro r
    simpa [Plant.implant_eqB] using
      (Patch.omb_push s (hd ()) r).mul (((ht ()).order r).mul (Patch.omb_pull s (he ()) _))

theorem mesh_implant
    {a : [UIdx] → Pane × Bool → MSym 4 I J}
    {d e : [UIdx] → Pane × Bool → V 4 → ℝ}
    (ha : ∀ i : [UIdx] → Pane × Bool, TorSymbol b A m (a i))
    (hd : ∀ i : [UIdx] → Pane × Bool, Bump b 1 (d i))
    (he : ∀ i : [UIdx] → Pane × Bool, Bump b 1 (e i)) :
    Smooth b A m (∑ i, (meshChart i).implant (d i) (e i) (torLeft (a i))) := by
  refine Plant.Mix.smooth ?_ (fun i => (ha i).pdo) hd he
  intro b n d e T ht hd he
  constructor
  intro r
  simpa [Plant.implant_eqB] using omb_mesh_sum hd he (fun i => (ht i).order r)

/-! ## Mesh truncation -/

def Nearby (b : Budget) (A : Hy ℝ) (m : ℝ) (T : Hy (COp I J)) :=
  ∀ (s : Hy Patch) (x ξ : Hy (V 4)), Ev (‖x‖ ≤ 1 / 8) → SymbolAt b A m (s.probe meshCap T) x ξ

theorem nearby (ht : Touches b A m T) : Nearby b A m T :=
  fun s x ξ => probe ht (bump_meshCap b) s x ξ (by norm_num)

theorem mesh_sum [UIdx] (T : COp I J) :
    meshNear T = ∑ i, (meshChart i).implant mesh meshCap
      (torLeft ((meshChart i).pullSym mesh meshCap T)) := by simp [meshNear]

theorem near (hp : Nearby b A m T) : Smooth b A m (meshNear T) := by
  simp only [mesh_sum]
  refine mesh_implant (fun i => ?_) (fun _ => bump_mesh b) (fun _ => bump_meshCap b)
  exact pulled_local (bump_mesh b) (by norm_num : (1 / 8 : ℝ) < 1 / 2)
    (.of_forall fun x hx => mesh_eq_zero hx.le) (hp _)

/-- Cylinder multiplier corresponding to the patch cutoff. -/
def pad [UIdx] (s : Patch) (d : V 4 → ℝ) : COp I I :=
  scalarOp (fun p => s.weight d p)

def pad2 [UIdx] (s : Patch) (d : V 4 → ℝ) : COp I I :=
  (s.pull d)† ⊚ s.pull d

theorem pad_square (s : Hy Patch) (hd : Bump b 1 d) :
    Ev (pad2 (I := I) s d = pad s d ⊚ pad s d) := by
  filter_upwards [hd.cubeCut, (hd.coeff_weight s).ofReal.cont] with _ hd hc
  rw [pad2, s.dag_pull hd hd, pad, scalarOp_mul_scalarOp (memLp_cylVol hc) (memLp_cylVol hc)]
  simp

theorem pad_ord (s : Hy Patch) (hd : Bump b 1 d) :
    Smooth b 1 0 (pad (I := I) s d) :=
  (hd.coeff_weight s).ofReal.smooth_scalarOp

def OK (T : Hy (COp I J)) :=
  Ready Full Full T ∨ Ev (MMaps 1 1 T)

theorem OK.app (h : OK T) (u : Hy (CField I)) (hu : Full u) :
    Ev (Fits 1 (T u)) := by
  rcases h with h | h
  · exact (h.ap hu).l2
  filter_upwards [h, hu.l2] with _ h hu using h.ap hu

theorem sandwich (h : OK T) (s : Hy Patch) (hd : Bump b 1 d) (he : Bump b 1 e) :
    Ev (s.implant d e (torLeft (s.pullSym d e T)) = pad2 s d ⊚ T ⊚ pad2 s e) := by
  have eq : Ev ((s.pull d)† ⊚ (s.pull d ⊚ T ⊚ (s.pull e)†) ⊚ s.pull e =
      pad2 s d ⊚ T ⊚ pad2 s e) := by
    unfold pad2
    rcases h with h | h
    · matcalc using [h, hd.ready_pull (I := J) s, he.ready_pull (I := I) s]
    have p := (Patch.omb_pull (I := J) s hd 0).maps
    have q := (Patch.omb_pull (I := I) s he 0).maps
    simp at p q
    matcalc using [Ready.of_mmaps h, Ready.of_mmaps p, Ready.of_mmaps q]
  filter_upwards [pull_identity h.app hd he s, eq] with _ e g
  rw [← e]
  exact g

theorem far (h : OK T) :
    Ev (T - meshNear T =
      ∑ i, pad2 (meshChart i) mesh ⊚ T ⊚ (1 - pad2 (meshChart i) meshCap)) := by
  have g : Ev (meshNear T = ∑ i, pad2 (meshChart i) mesh ⊚ T ⊚ pad2 (meshChart i) meshCap) := by
    simp only [mesh_sum]
    exact Plant.ev_sum (fun i => sandwich h (meshChart i) (bump_mesh .base) (bump_meshCap .base))
  filter_upwards [g] with _ g
  rw [g]
  simp [MatOp.mul_sub, Finset.sum_sub_distrib, pad2, ← MatOp.sum_mul, Patch.square_partition]

theorem local_piece (h : Ev (MMaps 1 1 T)) (s : Hy Patch)
    (g : Ev (pad s mesh ⊚ T ⊚ (1 - pad s meshCap) = 0)) :
    Ev (pad2 s mesh ⊚ T ⊚ (1 - pad2 s meshCap) = 0) := by
  have e := pad_square (I := J) s (bump_mesh .base)
  have f := pad_square (I := I) s (bump_meshCap .base)
  have p := (pad_ord (I := J) s (bump_mesh .base)).shift.l2.maps
  have q := (pad_ord (I := I) s (bump_meshCap .base)).shift.l2.maps
  matcalc [e, f, g] using [Ready.of_mmaps h, Ready.of_mmaps p, Ready.of_mmaps q]

theorem of_local
    (h : Ev (MMaps 1 1 T))
    (hn : Ev (∀ i,
      scalarOp (fun q => ((meshChart i).weight mesh q : ℂ)) ⊚
      T ⊚ scalarOp (fun q => 1 - ((meshChart i).weight meshCap q : ℂ)) = 0))
    (hp : Nearby b A m T) :
    Smooth b A m T := by
  have g : Ev (∀ i, pad2 (meshChart i) mesh ⊚ T ⊚ (1 - pad2 (meshChart i) meshCap) = 0) := by
    refine ev_forall'.mpr fun i => local_piece h (meshChart i) ?_
    filter_upwards [hn] with _ hn
    unfold pad
    rw [← scalarOp_one, ← map_sub]
    exact hn i
  refine (near hp).congr ?_
  filter_upwards [g, far (Or.inr h)] with _ g e
  symm; simpa only [g, Finset.sum_const_zero, sub_eq_zero] using e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Beals
