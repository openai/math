module
public import OAI.NumberTheory.BSD.C05.Frame.Cov.Shape
public import OAI.NumberTheory.BSD.C05.Gauss.FrameLaw

/-!
# A lens on charge and central Gram forms

Apply the anchoring argument to a pair of quadratic maps on the Gaussian
input, one of cross type. We read the two coefficients on
* two opposite diagonals,
* two independent pure inputs.

Before determining the second coefficient we can evaluate a mixed
polarization on orthogonal parameters. This is key for testing to
refine on the pure covariance.

Some supporting lemmas on averages over frames.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 512
namespace OAI.NumberTheory.BSD.GFrame.Cov
open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace

@[expose] public section

section Averages

variable {ι : Type} [Fintype ι] {m : ℕ} {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def frAv (s : Param m) (q : Pair ι → U) :=
  av (cols ι m) (fun F => q (run F s))

def leftAv (q : Pair ι → U) :=
  av (white ι) (fun x => q (x,0))

def rightAv (q : Pair ι → U) :=
  av (white ι) (fun x => q (0,x))

variable {q : Pair ι → U}

omit [FiniteDimensional ℝ U] in
theorem quadSlow (h : Quad q) : Slow q := by
  obtain ⟨B,hB⟩ := h.diagonalize
  rw [← funext hB]
  fun_prop

theorem frAv_eq (h : Quad q) (s : Param m) :
    frAv s q = (s.1 ⬝ᵥ s.1) • leftAv q + (s.2 ⬝ᵥ s.2) • rightAv q := by
  obtain ⟨B,hB⟩ := h.diagonalize
  rw [← funext hB]
  exact run_cov _ _ B

theorem base_split (h : Quad q) :
    av (base ι) q = leftAv q + rightAv q := by
  rw [← av_comp (mp_run ι (col (0 : Fin 1) 1 1) (by simp [col]) (by simp [col]))
    q (quadSlow h), ← frAv, frAv_eq h]
  simp [col]

theorem frAv_null (h : Quad q) {s : Param m} (hs : J s s = 0) :
    frAv s q = (s.1 ⬝ᵥ s.1) • av (base ι) q := by
  rw [frAv_eq h, base_split h, sub_eq_zero.mp hs, smul_add]

theorem frAv_unit (h : Quad q) (i : Fin m) :
    frAv (col i 1 1) q = av (base ι) q := by
  rw [frAv_eq h, base_split h]; simp [col]

theorem frAv_left (h : Quad q) (i : Fin m) :
    frAv (col i 1 0) q = leftAv q := by rw [frAv_eq h]; simp [col]

structure Across (s t : Param m) : Prop where
  left : s.1 ⬝ᵥ t.1 = 0
  right : s.2 ⬝ᵥ t.2 = 0

variable {s t : Param m}

theorem Across.null (h : Across s t) : J s t = 0 := by simp [J,h.left,h.right]

theorem across_col {i j : Fin m} (h : i ≠ j) {a b c d} :
    Across (col i a b) (col j c d) := by
  constructor <;> simp [col,Ne.symm h]

theorem av_across (h : Across s t) (B : U →ₗ[ℝ] V →ₗ[ℝ] ℝ) {r : Pair ι → V}
    (hq : Quad q) (hr : Quad r) :
    av (cols ι m) (fun F => B (q (run F s)) (r (run F t))) =
      B (frAv s q) (frAv t r) := by
  have slow := quadSlow hq
  have slow' := quadSlow hr
  rw [av_indep (indep_run ι _ _ h.left h.right) (fun z u => B (q z) (r u))]
  exact av_bilin_prod B (fun F => q (run F s)) (fun F => r (run F t))

end Averages

abbrev scope (ι : ℕ → Type) [∀ n, Fintype (ι n)] (m : ℕ) (t : Tail) :
    World (fun n => Frame (ι n) m) where
  t := t
  μ _ := cols _ m

structure Lens (ι : Type) where
  U : Type
  V : Type
  [uN : NormedAddCommGroup U]
  [vN : NormedAddCommGroup V]
  [uP : InnerProductSpace ℝ U]
  [vP : InnerProductSpace ℝ V]
  [uF : FiniteDimensional ℝ U]
  [vF : FiniteDimensional ℝ V]
  g : Pair ι → U
  c : Pair ι → V
  qg : Quad g
  qc : Quad c
  left (x) : c (x,0) = 0
  right (x) : c (0,x) = 0

attribute [instance] Lens.uN Lens.vN Lens.uP Lens.vP Lens.uF Lens.vF

namespace Lens

variable {ι : Type} (l : Lens ι) {m : ℕ}

def H (z w) := ⟪l.g z, l.g w⟫ - ⟪l.c z, l.c w⟫

def read (F : Frame ι m) (s t : Param m) := l.H (run F s) (run F t)

theorem symm (F : Frame ι m) (s t) : l.read F s t = l.read F t s := by
  unfold read H
  rw [real_inner_comm, real_inner_comm (l.c _)]

theorem quad (F : Frame ι m) (s) : Quad (l.read F s) :=
  ((l.qg.comp _).map (innerₗ _ _)).sub ((l.qc.comp _).map (innerₗ _ _))

variable [Fintype ι]

/-- Four times the first coefficient, up to o(1). -/
def brilliance := av (base ι) (fun z => l.H z (z.1, -z.2))

/-- The second coefficient, up to o(1). -/
def inertia := ‖leftAv l.g‖ ^ 2

end Lens

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)]

structure Focus (l : ∀ n, Lens (ι n)) (α : ℝ) (m : ℕ) (u : Tail) : Prop where
  dim : 2 ≤ m
  center : Tendsto (fun n => ‖av (base _) (l n).g‖) u.filter (𝓝 0)
  strength : Tendsto (fun n => (l n).brilliance) u.filter (𝓝 (4*α))
  g (s) : (scope ι m u).Fair2 (fun n F => ‖(l n).g (run F s)‖)
  c (s) : (scope ι m u).Fair2 (fun n F => ‖(l n).c (run F s)‖)
  null (s) : J s s = 0 → (scope ι m u).Tiny (fun n F => (l n).read F s s)
  neg (s t) : J s s = 0 → (scope ι m u).Tiny (fun n F => ((l n).read F s t)⁻)

end

namespace Lens
variable {ι : Type} [Fintype ι] (l : Lens ι) {m : ℕ}

private theorem av_cross {s t : Param m} (h : Across s t) :
    av (cols _ m) (fun F => l.read F s t) = ⟪frAv s l.g, frAv t l.g⟫ := by
  have e : frAv s l.c = 0 := by
    rw [frAv_eq l.qc]
    simp [leftAv,rightAv,l.left,l.right]
  unfold read H
  rw [av_sub]
  change av _ (fun F => innerₗ _ (l.g (run F s)) (l.g (run F t))) -
    av _ (fun F => innerₗ _ (l.c (run F s)) (l.c (run F t))) = _
  rw [av_across h _ l.qg l.qg, av_across h _ l.qc l.qc, e, map_zero,
    LinearMap.zero_apply, sub_zero]
  rfl

public theorem av_same (i : Fin m) :
    av (cols _ m) (fun F => l.read F (col i 1 1) (col i 1 (-1))) = l.brilliance := by
  have g := quadSlow l.qg
  have c := quadSlow l.qc
  simp only [read, run_col, one_smul, neg_one_smul, Prod.mk.eta]
  exact av_comp (measurePreserving_eval (fun _ => base ι) i)
    (fun z => l.H z (z.1, -z.2)) (by unfold H; fun_prop)

private theorem av_diff {i j : Fin m} (h : i ≠ j) :
    av (cols _ m) (fun F => l.read F (col i 1 0) (col j 1 0)) = l.inertia := by
  rw [l.av_cross (across_col h), frAv_left l.qg, frAv_left l.qg, real_inner_self_eq_norm_sq]
  rfl

public theorem slow (s t : Param m) : Slow (fun F => l.read F s t) := by
  have g := quadSlow l.qg
  have c := quadSlow l.qc
  unfold read H
  fun_prop

private theorem indep {i j : Fin m} (h : i ≠ j) (a b c d : ℝ) :
    IndepFun (fun F => l.read F (col i a b) (col i c d))
      (fun F => l.read F (col j a b) (col j c d)) (cols _ m) := by
  simp only [read, run_col]
  have g := quadSlow l.qg
  have ch := quadSlow l.qc
  let f (z : Pair ι) := l.H (a • z.1, b • z.2) (c • z.1, d • z.2)
  have hf : Slow f := by unfold f H; fun_prop
  exact (iIndepFun_pi (X := fun _ => f) (μ := fun _ => base ι)
    (fun _ => hf.measurable.aemeasurable)).indepFun h

end Lens

open World
namespace Focus

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {l : ∀ n, Lens (ι n)}
  {α : ℝ} {m : ℕ} {u : Tail} (h : Focus l α m u)
include h

private theorem fair (s t) : (scope ι m u).Fair (fun n F => (l n).read F s t) :=
  (((h.g s).mul (h.g t)).add ((h.c s).mul (h.c t))).of_le fun _ _ =>
    (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..))

private theorem orth (s t : Param m) (hs : J s s = 0) (a : Across s t) :
    (scope ι m u).lim (fun n F => (l n).read F s t) = 0 := by
  have sl (n) : Slow (fun F => (l n).g (run F t)) := by
    have := quadSlow (l n).qg
    fun_prop
  have bd := (h.g t).lower.tendsto (fun n => (sl n).norm.integrable)
  have conv := (h.center.const_mul ‖s.1 ⬝ᵥ s.1‖).mul bd
  rw [mul_zero,zero_mul] at conv
  refine Tail.lim_eq (squeeze_zero_norm (fun n => ?_) conv)
  change |av (cols _ m) _| ≤ _ * av (cols _ m) _
  rw [(l n).av_cross a, frAv_null (l n).qg hs]
  refine (abs_real_inner_le_norm ..).trans ?_
  rw [← norm_smul (s.1 ⬝ᵥ s.1)]
  exact mul_le_mul_of_nonneg_left (norm_av_le (sl n)) (norm_nonneg _)

private theorem anchored :
    Anchored (scope ι m u) (fun s t n F => (l n).read F s t) := by
  have ia (s t) : (scope ι m u).IntVar (fun n F => (l n).read F s t) :=
    fun n => ((l n).slow s t).integrable
  exact
    { quad := fun _ n _ => (l n).quad ..
      symm := fun _ _ n _ => (l n).symm ..
      pos := fun _ hw s t hs => (hw.control_mul (h.fair s t)).lim_nonneg
        (hw.control_mul (h.neg s t hs)) (hw.int_mul (ia s t))
        (fun n F => by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le.mp (le_max_left ..)) (hw.nonneg n F))
      diag := fun s hs => (h.null s hs).lim_zero (ia s s)
      orth := fun s t hs hl hr => h.orth s t hs ⟨hl,hr⟩
      meas := fun _ _ n => ((l n).slow ..).measurable
      int := ia
      fair := h.fair
      indep := fun _ _ hij _ _ _ _ n => (l n).indep hij _ _ _ _ }

private theorem shape :
    ∃ v, Tendsto (fun n => (l n).inertia) u.filter (𝓝 v) ∧
      ∀ s t, (scope ι m u).lim (fun n F => (l n).read F s t) =
        α * J s t ^ 2 + v * J s s * J t t := by
  have := h.dim
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have : Nonempty (Fin m) := ⟨i⟩
  have ne : i ≠ j := by simp [i,j]
  obtain ⟨a,b,g⟩ := h.anchored.shape
  have ae : 4*α = a * (1*1-1*(-1))^2 + b * (1*1-1*1) * (1*1-(-1)*(-1)) := by
    rw [← Tail.lim_eq h.strength, show (fun n => (l n).brilliance) =
      (scope ι m u).avg (fun n F => (l n).read F (col i 1 1) (col i 1 (-1)))
        from funext fun _ => (Lens.av_same _ _).symm]
    simpa [J_col] using! g (col i 1 1) (col i 1 (-1))
  have ea : a = α := by linarith only [ae]
  subst a
  refine ⟨b, ?_, g⟩
  have conv := (h.fair (col i 1 0) (col j 1 0)).tendsto (h.anchored.int _ _)
  rw [g, J_col_ne ne, J_col, J_col] at conv
  simp_rw [← Lens.av_diff _ ne]
  simpa using! conv

/-- Orthogonal mixed polarization. Only the first coefficient contributes. -/
public theorem mix {s t : Param m} (a : Across s t) :
    Tendsto (fun n => av (cols _ m) (fun F => mixedRead ((l n).read F) s t))
      u.filter (𝓝 (α/2 * J s s * J t t)) := by
  obtain ⟨v,_,g⟩ := h.shape
  let b (x y : Param m) := α * J x y ^ 2 + v * J x x * J y y
  have conv (x y) : Tendsto (fun n => av (cols _ m) (fun F => (l n).read F x y))
      u.filter (𝓝 (b x y)) := by
    rw [show b x y = _ from (g x y).symm]
    exact (h.fair x y).tendsto (h.anchored.int x y)
  rw [show α/2 * J s s * J t t = mixedRead b s t by
    unfold b
    rw [mixedRead_Gram_general,a.null]
    ring]
  simp only [mixedRead, av_div_const, av_sub, av_add]
  exact ((((conv ..).add (conv ..)).sub (conv ..)).sub (conv ..)).div_const _

public theorem sharp (bal : Tendsto (fun n => (l n).inertia) u.filter (𝓝 (α/2))) (s t) :
    (scope ι m u).Tiny (fun n F => (l n).read F s t - gram α s t) := by
  obtain ⟨v,hv,g⟩ := h.shape
  rw [show gram α s t = (scope ι m u).lim (fun n F => (l n).read F s t) by
    rw [g, tendsto_nhds_unique hv bal, gram]
    ring]
  exact h.anchored.concentrate h.dim s t

end Focus

/-! ## Homogeneity transfer for basic estimates -/

public theorem nullTiny2
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] (f : ∀ n, Pair (ι n) → ℝ)
    (hom : ∀ n z (a : ℝ), f n (a • z) = a^2 * f n z)
    (slow : ∀ n, Slow (f n))
    (small : Tendsto (fun n => av (base _) (fun z => f n z ^ 2)) atTop (𝓝 0))
    {m : ℕ} (u : Tail) {s : Param m} (hs : J s s = 0) :
    (scope ι m u).Tiny2 (fun n F => f n (run F s)) := by
  apply tiny_of_nonneg (fun n => Slow.integrable (by fun_prop)) (fun _ _ => sq_nonneg _)
  let a := √(s.1 ⬝ᵥ s.1)
  have ha : s.1 ⬝ᵥ s.1 = a ^ 2 :=
    (Real.sq_sqrt (dotProduct_star_self_nonneg s.1)).symm
  have e : (scope ι m u).avg (fun n F => f n (run F s) ^ 2) =
      fun n => (a^2)^2 * av (base _) (fun z => f n z ^ 2) := by
    ext n
    change av (cols _ m) _ = _
    rw [av_identDistrib (run_scaled_same _ _ ha ((sub_eq_zero.mp hs).symm.trans ha))
      (fun z => f n z ^ 2)]
    simp only [hom,mul_pow,av_const_mul]
  rw [e]
  simpa only [mul_zero] using (small.mono_left u.late).const_mul ((a^2)^2)

private theorem cross_scale {ι : Type} (l : Lens ι) (a b : ℝ) (z : Pair ι) :
    l.c (a • z.1,b • z.2) = (a*b) • l.c z := by
  let x : Pair ι := (z.1,0)
  let y : Pair ι := (0,z.2)
  have e : y + x = z := by simp [y,x]
  have vx : l.c x = 0 := l.left _
  have vy : l.c y = 0 := l.right _
  rw [show (a • z.1,b • z.2) = a • x + b • y by simp [x,y],
    l.qc.line, add_comm (a • x) y, l.qc.line, l.qc.map_smul, e, vx, vy]
  simp [smul_smul,mul_comm b a]

public theorem Lens.fair
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] {l : ∀ n, Lens (ι n)}
    {C : ℝ} (h : ∀ᶠ n in atTop, av (base _) (fun z => ‖(l n).c z‖ ^ 2) ≤ C)
    {m : ℕ} (u : Tail) (s : Param m) :
    (scope ι m u).Fair2 (fun n F => ‖(l n).c (run F s)‖) := by
  have sl (n) := quadSlow (l n).qc
  let a := √(s.1 ⬝ᵥ s.1)
  let b := √(s.2 ⬝ᵥ s.2)
  refine fair_of_bounded (C := ‖a*b‖ ^ 2 * C)
    (fun _ => Slow.integrable (by fun_prop)) (fun _ _ => sq_nonneg _) ?_
  filter_upwards [u.late h] with n hn
  change av (cols _ m) _ ≤ _
  rw [av_identDistrib (run_law _ s) (fun z => ‖(l n).c z‖ ^ 2)]
  simp only [cross_scale,norm_smul,mul_pow,av_const_mul]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)

/-- Mixed reading on polarized values. -/
public theorem Lens.mixed {ι : Type} (l : Lens ι) {m : ℕ} (F : Frame ι m) (s t)
    (G : l.U) (C : l.V)
    (hg : l.g (run F s + run F t) - l.g (run F s - run F t) = (4:ℝ) • G)
    (hc : l.c (run F s + run F t) - l.c (run F s - run F t) = (4:ℝ) • C) :
    mixedRead (l.read F) s t = ‖G‖ ^ 2 - ‖C‖ ^ 2 := by
  have aux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {x y z : E} (h : x-y = (4:ℝ) • z) :
      ⟪x,x⟫ + ⟪y,y⟫ - ⟪x,y⟫ - ⟪y,x⟫ = 16 * ‖z‖ ^ 2 := by
    have := congrArg (fun w => ⟪w,w⟫) h
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right] at this
    rw [← real_inner_self_eq_norm_sq]
    linarith only [this]
  simp only [mixedRead, read, H, map_add, map_sub]
  linarith only [aux hg, aux hc]

end OAI.NumberTheory.BSD.GFrame.Cov
