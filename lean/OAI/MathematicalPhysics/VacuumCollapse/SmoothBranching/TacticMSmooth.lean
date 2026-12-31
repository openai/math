module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# Manifold smoothness and derivative tactics

See `msmooth` and `mtangent`.

```lean
sb_fix_matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {d : ℕ} {E : Mfd d}

example (f : E → ℝ) (hf : Cm E ∞ f) :
    Cd E line 1 (fun y => f y - Real.sin (f y)^2) := by
  msmooth; decide

example (f : E → ℝ) (hf : Cm E ∞ f) (x : E) (v : V d) :
    mderiv E (fun y => Real.sin (f y)) x v =
      Real.cos (f x) * mderiv E f x v := by
  mtangent
  · rfl
  msmooth; decide

example (f : E → Mat 2 2) (hf : Cm E 1 f) :
    Cm E 1 (fun y => ∑ i, (f y * (f y)ᵀ) i i) := by
  msmooth

example (f : E → Mat 2 2) (hf : Cm E 1 f) (x : E) (v : V d) :
    mderiv E (fun y => ∑ i, (f y * (f y)ᵀ) i i) x v =
      ∑ i, (mderiv E f x v * (f x)ᵀ + f x * (mderiv E f x v)ᵀ) i i := by
  mtangent (disch := msmooth)
  rfl

example (f : E → V 2) (hf : Cm E 1 f) :
    Cd E (line ×ᵐ flat 2) 1 (fun y => (f y 1, f y)) := by
  msmooth
```

### Extension

To make a domain-specific variant, reuse `evalSmooth` or `evalTangent` with a
modified configuration, e.g. extra rules for geometry of a particular manifold.
It's also possible to use the engine for judgments other than `CdAt` and
`CmAt`— e.g. to propagate estimates on a family of smooth functions.
Here is a toy example (arity 2 to match under two lambdas).

```lean
def Good (E : Mfd d) (f : ℕ → E → ℝ) : Prop := ∀ n, Cm E ∞ (f n)

lemma good_add (f g : ℕ → E → ℝ) (h : Good E f) (k : Good E g) :
    Good E (fun n x => f n x + g n x) :=
  fun n => (h n).add (k n)

lemma good_plain (f : E → ℝ) (h : Cm E ∞ f) :
    Good E (fun _ x => f x) :=
  fun _ => h

open MSmooth

meta def goodEngine : TangentTactic.Engine := {
  smoothEngine with
  judgments := {
    name := ``Good
    focus := 2
    arity := 2
    fallback := [``good_plain]
  } :: smoothEngine.judgments
  builtin := ``good_add :: smoothEngine.builtin
}

elab "good" opts:msOpts : tactic => evalSmooth goodEngine opts

example (f : E → ℝ) (g : ℕ → E → ℝ) (hf : Cm E ∞ f) (hg : Good E g) :
    Good E (fun n x => f x ^ 2 + g n x) := by good
```
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
open scoped Extensions.Matrix

sb_fix_matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {d : ℕ} {F G H : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! ### Manifold tangent rules upgrading the flat rules in `Tactic.Tangent` -/

/-- A step in an `mtangent` computation.
Certifies differentiability in the chart with directional derivative `a`. -/
@[expose] def HasMTan (E : Mfd d) (x : E) (v : V d) (f : E → F) (a : F) : Prop :=
  HasTan (E.chart x x) v (f ∘ (E.chart x).symm) a

variable {E : Mfd d} {x : E} {v : V d} {f g : E → F} {a b : F} {h : E → G} {c : G}

namespace HasMTan

lemma chart (hf : HasMTan E x v f a) :
    HasTan (E.chart x x) v (f ∘ (E.chart x).symm) a := hf

lemma hasMDerivAt (hf : HasMTan E x v f a) : HasMDerivAt E f (mderiv E f x) x := by
  rw [mderiv, hasMDerivAt_iff_chart]
  exact hf.chart.diff.hasFDerivAt

lemma eq (hf : HasMTan E x v f a) : mderiv E f x v = a := by
  rw [mderiv]
  exact hf.chart.eq

lemma of_hasMDerivAt {A : V d →L[ℝ] F} (hf : HasMDerivAt E f A x) (ha : A v = a) :
    HasMTan E x v f a := by
  rw [hasMDerivAt_iff_chart] at hf
  exact ⟨hf.differentiableAt, by rw [hf.fderiv]; exact ha⟩

lemma of_cm (hf : CmAt E 1 f x) : HasMTan E x v f (mderiv E f x v) :=
  of_hasMDerivAt (hf.hasMDerivAt le_rfl) rfl

lemma const (x : E) (v : V d) (a : F) : HasMTan E x v (fun _ => a) 0 := HasTan.const ..

lemma precomp {n : ℕ} {N : Mfd n} {u : E → N} {f : N → F}
    (hu : CdAt E N 1 u x) (hf : HasMTan N (u x) (jac E N u x *ᵥ v) f a) :
    HasMTan E x v (fun y => f (u y)) a :=
  of_hasMDerivAt (hf.hasMDerivAt.comp x (hu.hasJacAt le_rfl)) hf.eq

lemma comp {g : F → G} (hf : HasMTan E x v f a) (hg : HasTan (f x) a g c) :
    HasMTan E x v (fun y => g (f y)) c :=
  hf.chart.comp (by rwa [Function.comp_apply, (E.chart x).left_inv (E.mem x)])

lemma postcomp {g : F → G} (hf : HasMTan E x v f a) (hg : DifferentiableAt ℝ g (f x)) :
    HasMTan E x v (fun y => g (f y)) (fderiv ℝ g (f x) a) :=
  hf.comp (HasTan.of_diff hg)

lemma clm (L : F →L[ℝ] G) (hf : HasMTan E x v f a) :
    HasMTan E x v (fun y => L (f y)) (L a) :=
  hf.comp ⟨L.differentiableAt, by rw [L.fderiv]⟩

lemma add (hf : HasMTan E x v f a) (hg : HasMTan E x v g b) :
    HasMTan E x v (fun y => f y + g y) (a + b) :=
  hf.chart.add hg.chart

lemma neg (hf : HasMTan E x v f a) : HasMTan E x v (fun y => -f y) (-a) :=
  hf.chart.neg

lemma sub (hf : HasMTan E x v f a) (hg : HasMTan E x v g b) :
    HasMTan E x v (fun y => f y - g y) (a - b) :=
  hf.chart.sub hg.chart

lemma bilinear {B : F → G → H}
    (hB : IsBoundedBilinearMap ℝ (Function.uncurry B))
    (hf : HasMTan E x v f a) (hh : HasMTan E x v h c) :
    HasMTan E x v (fun y => B (f y) (h y)) (B a (h x) + B (f x) c) := by
  have res := HasTan.bilinear hB hf.chart hh.chart
  simp only [Function.comp_apply, (E.chart x).left_inv (E.mem x)] at res
  exact res

lemma smul {s : E → ℝ} {t : ℝ} (hs : HasMTan E x v s t) (hf : HasMTan E x v f a) :
    HasMTan E x v (fun y => s y • f y) (t • f x + s x • a) :=
  bilinear isBoundedBilinearMap_smul hs hf

variable {r s : E → ℝ} {t u : ℝ}

lemma mul (hr : HasMTan E x v r t) (hs : HasMTan E x v s u) :
    HasMTan E x v (fun y => r y * s y) (t * s x + r x * u) :=
  hr.smul hs

lemma sum {ι : Type*} {f : ι → E → F} {a : ι → F} (s : Finset ι)
    (hf : ∀ i, HasMTan E x v (f i) (a i)) :
    HasMTan E x v (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, a i) :=
  HasTan.sum s (fun i => (hf i).chart)

lemma chain {g : ℝ → ℝ} {c : ℝ} (hs : HasMTan E x v s u) (hg : HasDerivAt g c (s x)) :
    HasMTan E x v (fun y => g (s y)) (c * u) :=
  hs.comp ⟨hg.differentiableAt, by rw [hg.hasFDerivAt.fderiv, mul_comm]; rfl⟩

lemma pow (hs : HasMTan E x v s u) (n : ℕ) :
    HasMTan E x v (fun y => s y ^ n) (n * s x ^ (n - 1) * u) :=
  hs.chain (hasDerivAt_pow _ _)

lemma inv (hs : HasMTan E x v s u) (hn : s x ≠ 0) :
    HasMTan E x v (fun y => (s y)⁻¹) (-(s x ^ 2)⁻¹ * u) :=
  hs.chain (hasDerivAt_inv hn)

lemma div_const (hr : HasMTan E x v r t) (c : ℝ) :
    HasMTan E x v (fun y => r y / c) (t / c) := by
  simp only [div_eq_mul_inv]
  simpa only [mul_zero, add_zero] using hr.mul (const x v c⁻¹)

lemma div (hr : HasMTan E x v r t) (hs : HasMTan E x v s u) (hn : s x ≠ 0) :
    HasMTan E x v (fun y => r y / s y) (t * (s x)⁻¹ + r x * (-(s x ^ 2)⁻¹ * u)) := by
  simp only [div_eq_mul_inv]
  exact hr.mul (hs.inv hn)

lemma exp (hs : HasMTan E x v s u) :
    HasMTan E x v (fun y => Real.exp (s y)) (Real.exp (s x) * u) :=
  hs.chain (Real.hasDerivAt_exp _)

lemma sin (hs : HasMTan E x v s u) :
    HasMTan E x v (fun y => Real.sin (s y)) (Real.cos (s x) * u) :=
  hs.chain (Real.hasDerivAt_sin _)

lemma cos (hs : HasMTan E x v s u) :
    HasMTan E x v (fun y => Real.cos (s y)) (-Real.sin (s x) * u) :=
  hs.chain (Real.hasDerivAt_cos _)

lemma log (hs : HasMTan E x v s u) (hn : s x ≠ 0) :
    HasMTan E x v (fun y => Real.log (s y)) ((s x)⁻¹ * u) :=
  hs.chain (Real.hasDerivAt_log hn)

lemma sqrt (hs : HasMTan E x v s u) (hn : s x ≠ 0) :
    HasMTan E x v (fun y => Real.sqrt (s y)) ((1 / (2 * Real.sqrt (s x))) * u) :=
  hs.chain (Real.hasDerivAt_sqrt hn)

lemma prod (hf : HasMTan E x v f a) (hh : HasMTan E x v h c) :
    HasMTan E x v (fun y => (f y, h y)) (a, c) :=
  hf.chart.prod hh.chart

lemma fst {f : E → F × G} {a : F × G} (hf : HasMTan E x v f a) :
    HasMTan E x v (fun y => (f y).1) a.1 :=
  hf.clm (ContinuousLinearMap.fst ℝ F G)

lemma snd {f : E → F × G} {a : F × G} (hf : HasMTan E x v f a) :
    HasMTan E x v (fun y => (f y).2) a.2 :=
  hf.clm (ContinuousLinearMap.snd ℝ F G)

lemma tx {n : ℕ} {f : E → V n} {a : V n} (hs : HasMTan E x v s u) (hf : HasMTan E x v f a) :
    HasMTan E x v (fun y => tx (s y) (f y)) (tx u a) :=
  (hs.prod hf).clm (txCLE n).toContinuousLinearMap

lemma sp {n : ℕ} {f : E → V (n+1)} {a : V (n+1)} (hf : HasMTan E x v f a) :
    HasMTan E x v (fun y => sp (f y)) (sp a) :=
  hf.clm (spCLM n)

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

lemma pi {f : m → E → F} {a : m → F} (hf : ∀ i, HasMTan E x v (f i) (a i)) :
    HasMTan E x v (fun y i => f i y) a :=
  HasTan.pi (fun i => (hf i).chart)

lemma eval {f : E → m → F} {a : m → F} (hf : HasMTan E x v f a) (i : m) :
    HasMTan E x v (fun y => f y i) (a i) :=
  hf.clm (ContinuousLinearMap.proj i)

lemma matrix_of {f : E → m → n → ℝ} {a : m → n → ℝ} (hf : HasMTan E x v f a) :
    HasMTan E x v (fun y => Matrix.of (f y)) (Matrix.of a) :=
  hf

-- For a lambda explicitly returning a matrix.

lemma matrix_intro {f : m → E → n → ℝ} {a : Matrix m n ℝ}
    (hf : ∀ i, HasMTan E x v (f i) (a i)) :
    HasMTan E x v (fun y i => f i y : E → Matrix m n ℝ) a :=
  pi hf

variable {M : E → Matrix m n ℝ} {A : Matrix m n ℝ}

lemma matrix_eval (hf : HasMTan E x v M A) (i : m) :
    HasMTan E x v (fun y => M y i) (A i) :=
  eval hf i

lemma transpose (hf : HasMTan E x v M A) :
    HasMTan E x v (fun y => (M y)ᵀ) Aᵀ :=
  hf.clm transposeL

lemma matrix_mul {N : E → Matrix n p ℝ} {B : Matrix n p ℝ}
    (hf : HasMTan E x v M A) (hg : HasMTan E x v N B) :
    HasMTan E x v (fun y => M y * N y) (A * N x + M x * B) :=
  bilinear isBoundedBilinearMap_matrix_mul hf hg

lemma mulVec {f : E → n → ℝ} {a : n → ℝ}
    (hf : HasMTan E x v M A) (hg : HasMTan E x v f a) :
    HasMTan E x v (fun y => M y *ᵥ f y) (A *ᵥ f x + M x *ᵥ a) :=
  bilinear isBoundedBilinearMap_matrix_mulVec hf hg

lemma dot {f g : E → m → ℝ} {a b : m → ℝ}
    (hf : HasMTan E x v f a) (hg : HasMTan E x v g b) :
    HasMTan E x v (fun y => f y ⬝ᵥ g y) (a ⬝ᵥ g x + f x ⬝ᵥ b) :=
  bilinear isBoundedBilinearMap_dotProduct hf hg

variable {N : E → Matrix n n ℝ} {B : Matrix n n ℝ}

lemma trace (hf : HasMTan E x v N B) :
    HasMTan E x v (fun y => (N y).trace) B.trace :=
  hf.clm (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap

lemma matrix_inv [DecidableEq n] (hf : HasMTan E x v N B) (hn : (N x).det ≠ 0) :
    HasMTan E x v (fun y => (N y)⁻¹) (-((N x)⁻¹ * B * (N x)⁻¹)) :=
  hf.comp ⟨differentiableAt_matrix_inv hn, fderiv_matrix_inv hn _⟩

lemma det [DecidableEq n] (hf : HasMTan E x v N B) :
    HasMTan E x v (fun y => (N y).det) ((B * (N x).adjugate).trace) :=
  hf.comp ⟨differentiable_det _, fderiv_det_apply _ _⟩

lemma cle (L : F ≃L[ℝ] G) (hf : HasMTan E x v f a) :
    HasMTan E x v (fun y => L (f y)) (L a) :=
  hf.clm L.toContinuousLinearMap

lemma clm_apply {g : E → F →L[ℝ] G} {b : F →L[ℝ] G}
    (hg : HasMTan E x v g b) (hf : HasMTan E x v f a) :
    HasMTan E x v (fun y => g y (f y)) (b (f x) + g x a) :=
  bilinear (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).isBoundedBilinearMap hg hf

lemma clm_comp {g : E → G →L[ℝ] H} {f : E → F →L[ℝ] G}
    {b : G →L[ℝ] H} {a : F →L[ℝ] G}
    (hg : HasMTan E x v g b) (hf : HasMTan E x v f a) :
    HasMTan E x v (fun y => (g y).comp (f y)) (b.comp (f x) + (g x).comp a) :=
  bilinear (ContinuousLinearMap.compL ℝ F G H).isBoundedBilinearMap hg hf

lemma ite (p : Prop) [Decidable p] (hf : HasMTan E x v f a) (hg : HasMTan E x v g b) :
    HasMTan E x v (fun y => if p then f y else g y) (if p then a else b) := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using hf
  · simpa only [ite_eq_right hp] using hg

lemma add_pi (hf : HasMTan E x v f a) (hg : HasMTan E x v g b) :
    HasMTan E x v (f + g) (a + b) := hf.add hg

lemma sub_pi (hf : HasMTan E x v f a) (hg : HasMTan E x v g b) :
    HasMTan E x v (f - g) (a - b) := hf.sub hg

lemma neg_pi (hf : HasMTan E x v f a) :
    HasMTan E x v (-f) (-a) := hf.neg

lemma smul_pi (hs : HasMTan E x v s u) (hf : HasMTan E x v f a) :
    HasMTan E x v (s • f) (u • f x + s x • a) := hs.smul hf

lemma const_smul_pi (r : ℝ) (hf : HasMTan E x v f a) :
    HasMTan E x v (r • f) (r • a) := by
  change HasMTan E x v (fun y => r • f y) _
  simpa only [zero_smul, zero_add] using (const x v r).smul hf

lemma mul_pi (hr : HasMTan E x v r t) (hs : HasMTan E x v s u) :
    HasMTan E x v (r * s) (t * s x + r x * u) := hr.mul hs

lemma zero_pi (x : E) (v : V d) : HasMTan E x v (0 : E → F) 0 :=
  const x v 0

lemma certificate (h : HasMTan E x v f a) (w : F) :
    HasMTan E x v f w = (a = w) :=
  propext ⟨fun h' => h.eq.symm.trans h'.eq, fun he => he ▸ h⟩

end HasMTan

namespace MSmooth
open SmoothBranching.Extensions

variable {k : ℕ∞ω} {r s : E → ℝ}

lemma cd_weaken {d n : ℕ} {E : Mfd d} {N : Mfd n} {k : ℕ∞ω} {f : E → N} {x : E}
    {l : ℕ∞ω} (h : CdAt E N l f x) (hle : k ≤ l) : CdAt E N k f x :=
  h.of_le hle

lemma cm_weaken {d : ℕ} {E : Mfd d} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} {f : E → F} {x : E} {l : ℕ∞ω}
    (h : CmAt E l f x) (hle : k ≤ l) : CmAt E k f x :=
  h.of_le hle

section
attribute [-instance] Mfd.top
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearCharts (M := E)]

lemma cm_id : CmAt E k (fun y => y) x :=
  (cmAt_iff_contDiffAt E).mpr contDiffAt_id

lemma tan_id : HasMTan E x v (fun y => y) ((linChart E).symm v) := by
  have h : CmAt E 1 (fun y => y) x := cm_id
  apply HasMTan.of_hasMDerivAt (h.hasMDerivAt le_rfl)
  rw [mderiv_eq_fderiv, fderiv_fun_id]
  rfl

end

lemma time {n : ℕ} {M : Mfd n} {f : E → line ×ᵐ M}
    (h : CdAt E (line ×ᵐ M) k f x) :
    CmAt E k (fun y => (f y).1) x :=
  h.fst.cmAt

lemma zero : CmAt E k (0 : E → F) x := cmAt_const

lemma add_pi (hf : CmAt E k f x) (hg : CmAt E k g x) : CmAt E k (f + g) x :=
  hf.add hg

lemma neg_pi (hf : CmAt E k f x) : CmAt E k (-f) x := hf.neg

lemma sub_pi (hf : CmAt E k f x) (hg : CmAt E k g x) : CmAt E k (f - g) x :=
  hf.sub hg

lemma mul (hr : CmAt E k r x) (hs : CmAt E k s x) :
    CmAt E k (fun y => r y * s y) x := hr.mul hs

lemma mul_pi (hr : CmAt E k r x) (hs : CmAt E k s x) : CmAt E k (r * s) x :=
  mul hr hs

lemma smul (hr : CmAt E k r x) (hf : CmAt E k f x) :
    CmAt E k (fun y => r y • f y) x := hr.smul hf

lemma smul_pi (hr : CmAt E k r x) (hf : CmAt E k f x) : CmAt E k (r • f) x :=
  smul hr hf

lemma const_smul_pi (a : ℝ) (hf : CmAt E k f x) : CmAt E k (a • f) x :=
  smul cmAt_const hf

lemma div_const (a : ℝ) (hr : CmAt E k r x) :
    CmAt E k (fun y => r y / a) x :=
  hr.postcomp (contDiffAt_id.div_const a)

lemma div (hr : CmAt E k r x) (hs : CmAt E k s x) (hn : s x ≠ 0) :
    CmAt E k (fun y => r y / s y) x :=
  hr.div hs hn

lemma inv (hr : CmAt E k r x) (hn : r x ≠ 0) : CmAt E k (fun y => (r y)⁻¹) x :=
  hr.inv hn

lemma pow (hr : CmAt E k r x) (l : ℕ) : CmAt E k (fun y => r y ^ l) x := hr.pow l

lemma exp (hr : CmAt E k r x) :
    CmAt E k (fun y => Real.exp (r y)) x :=
  hr.postcomp contDiffAt_id.exp

lemma sin (hr : CmAt E k r x) :
    CmAt E k (fun y => Real.sin (r y)) x :=
  hr.postcomp contDiffAt_id.sin

lemma cos (hr : CmAt E k r x) :
    CmAt E k (fun y => Real.cos (r y)) x :=
  hr.postcomp contDiffAt_id.cos

lemma log (hr : CmAt E k r x) (hn : r x ≠ 0) :
    CmAt E k (fun y => Real.log (r y)) x :=
  hr.postcomp (contDiffAt_id.log hn)

lemma sqrt (hr : CmAt E k r x) (hn : r x ≠ 0) :
    CmAt E k (fun y => Real.sqrt (r y)) x :=
  hr.postcomp (contDiffAt_id.sqrt hn)

lemma ite_rule (p : Prop) [Decidable p] (hf : CmAt E k f x) (hg : CmAt E k g x) :
    CmAt E k (fun y => if p then f y else g y) x := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using hf
  · simpa only [ite_eq_right hp] using hg

lemma tx_rule {n : ℕ} {f : E → V n} (hr : CmAt E k r x) (hf : CmAt E k f x) :
    CmAt E k (fun y => tx (r y) (f y)) x :=
  (hr.prodMk hf).postcomp (contDiffAt_id.fst.tx contDiffAt_id.snd)

lemma sp_rule {n : ℕ} {f : E → V (n+1)} (hf : CmAt E k f x) :
    CmAt E k (fun y => sp (f y)) x :=
  hf.postcomp contDiffAt_id.sp

lemma cle (L : F ≃L[ℝ] G) (hf : CmAt E k f x) :
    CmAt E k (fun y => L (f y)) x :=
  hf.postcomp L.contDiff.contDiffAt

lemma clm_comp {g : E → G →L[ℝ] H} {f : E → F →L[ℝ] G}
    (hg : CmAt E k g x) (hf : CmAt E k f x) :
    CmAt E k (fun y => (g y).comp (f y)) x :=
  (hg.prodMk hf).postcomp (contDiffAt_id.fst.clm_comp contDiffAt_id.snd)

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

lemma pi {f : E → m → F} (hf : ∀ i, CmAt E k (fun y => f y i) x) :
    CmAt E k f x := cmAt_pi.mpr hf

lemma eval {f : E → m → F} (hf : CmAt E k f x) (i : m) :
    CmAt E k (fun y => f y i) x := hf.apply i

lemma matrix {f : E → Matrix m n F} (hf : ∀ i, CmAt E k (fun y => f y i) x) :
    CmAt E k f x := pi (f := f) hf

lemma matrix_eval {f : E → Matrix m n F} (hf : CmAt E k f x) (i : m) :
    CmAt E k (fun y => f y i) x := eval (f := f) hf i

lemma matrix_of {f : E → m → n → F} (hf : CmAt E k f x) :
    CmAt E k (fun y => Matrix.of (f y)) x := hf

lemma dot {f g : E → m → ℝ} (hf : CmAt E k f x) (hg : CmAt E k g x) :
    CmAt E k (fun y => f y ⬝ᵥ g y) x :=
  (hf.prodMk hg).postcomp (contDiffAt_id.fst.dotProduct contDiffAt_id.snd)

variable {M : E → Matrix m n ℝ} {N : E → Matrix n n ℝ}

lemma transpose (hM : CmAt E k M x) : CmAt E k (fun y => (M y)ᵀ) x :=
  hM.postcomp contDiffAt_id.matrix_transpose

lemma matrix_mul {N : E → Matrix n p ℝ} (hM : CmAt E k M x) (hN : CmAt E k N x) :
    CmAt E k (fun y => M y * N y) x :=
  (hM.prodMk hN).postcomp (contDiffAt_id.fst.matrix_mul contDiffAt_id.snd)

lemma mulVec {f : E → n → ℝ} (hM : CmAt E k M x) (hf : CmAt E k f x) :
    CmAt E k (fun y => M y *ᵥ f y) x :=
  (hM.prodMk hf).postcomp (contDiffAt_id.fst.matrix_mulVec contDiffAt_id.snd)

lemma trace (hN : CmAt E k N x) : CmAt E k (fun y => (N y).trace) x :=
  hN.postcomp (SmoothAt.matrix_trace contDiffAt_id)

lemma det [DecidableEq n] (hN : CmAt E k N x) : CmAt E k (fun y => (N y).det) x :=
  hN.postcomp contDiffAt_id.matrix_det

lemma matrix_inv [DecidableEq n] (hN : CmAt E k N x) (hn : (N x).det ≠ 0) :
    CmAt E k (fun y => (N y)⁻¹) x :=
  hN.postcomp (contDiffAt_id.matrix_inv hn)

meta section
open TangentTactic

def smoothEngine : Engine where
  judgments := [{
    name := ``CmAt
    focus := 6
    rigid := 3
    delay := 1
    constRule? := some ``cmAt_const
    weaken? := some ⟨5, ``cm_weaken⟩
    compHeadFirst := [``CmAt.comp]
    comp := [``CmAt.postcomp, ``CmAt.comp]
    array? := some {
      codomain := 2
      pi := ``pi
      eval := ``eval
      matrix := ``matrix
      matrixEval := ``matrix_eval
    }
  }, {
    name := ``CdAt
    focus := 5
    rigid := 4
    delay := 2
    constRule? := some ``cdAt_const
    weaken? := some ⟨4, ``cd_weaken⟩
    fallback := [``CmAt.cdAt]
    compHeadFirst := [``CdAt.comp]
    comp := [``CdAt.comp]
  }]
  expand := [``Reg, ``Cd, ``Cm]
  builtin := [
    ``Reg.prod, ``CdAt.fst, ``CdAt.snd, ``CdAt.prodMk,
    ``cm_id, ``CmAt.add, ``CmAt.sub, ``CmAt.neg, ``CmAt.sum, ``CmAt.prodMk,
    ``CmAt.fst, ``CmAt.snd, ``time, ``CmAt.clm_apply, ``clm_comp, ``cle,
    ``zero, ``add_pi, ``sub_pi, ``neg_pi, ``smul_pi, ``const_smul_pi, ``mul_pi,
    ``tx_rule, ``sp_rule, ``ite_rule,
    ``mul, ``smul, ``pow, ``div_const, ``div, ``inv,
    ``exp, ``sin, ``cos, ``log, ``sqrt,
    ``matrix_of, ``dot, ``transpose, ``matrix_mul, ``mulVec,
    ``trace, ``det, ``matrix_inv,
    ``CmAt.mul, ``CmAt.smul, ``CmAt.inv, ``CmAt.pow, ``CmAt.div]

def tangentEngine : Engine where
  judgments := [{
    name := ``HasMTan
    focus := 7
    rigid := 2
    delay := 1
    constRule? := some ``HasMTan.const
    compHeadFirst := [``HasMTan.precomp]
    comp := [``HasMTan.postcomp, ``HasMTan.precomp]
    array? := some {
      codomain := 1
      pi := ``HasMTan.pi
      eval := ``HasMTan.eval
      matrix := ``HasMTan.matrix_intro
      matrixEval := ``HasMTan.matrix_eval
    }
  }]
  builtin := [``tan_id,
    ``HasMTan.add, ``HasMTan.sub, ``HasMTan.neg, ``HasMTan.mul,
    ``HasMTan.matrix_mul, ``HasMTan.div_const, ``HasMTan.div, ``HasMTan.inv,
    ``HasMTan.matrix_inv, ``HasMTan.smul, ``HasMTan.pow, ``HasMTan.sum,
    ``HasMTan.exp, ``HasMTan.log, ``HasMTan.sqrt, ``HasMTan.sin,
    ``HasMTan.cos, ``HasMTan.prod, ``HasMTan.fst, ``HasMTan.snd,
    ``HasMTan.tx, ``HasMTan.sp, ``HasMTan.matrix_of, ``HasMTan.transpose,
    ``HasMTan.mulVec, ``HasMTan.dot, ``HasMTan.trace, ``HasMTan.det,
    ``HasMTan.clm, ``HasMTan.clm_apply, ``HasMTan.clm_comp, ``HasMTan.cle,
    ``HasMTan.ite, ``HasMTan.add_pi, ``HasMTan.sub_pi, ``HasMTan.neg_pi,
    ``HasMTan.const_smul_pi, ``HasMTan.smul_pi, ``HasMTan.mul_pi, ``HasMTan.zero_pi]

def derivative : Derivative where
  atom := ``HasMTan.of_cm
  equality := ``HasMTan.eq
  certificate := ``HasMTan.certificate
  base := ``mderiv
  parameter? := some 1

open Lean Elab Tactic

syntax msOpts := (&" semireducible")? (&" with_hyps")? (&" only")? (" [" ident,* "]")?

syntax mtOpts := (&" semireducible")? (&" with_hyps")?
  (atomic(" (" &"also") " := " (ident ppSpace num),+ ")")?
  (" (" &"disch" " := " tacticSeq ")")?
  (" [" ident,* "]")? (&" at " ident)?

def evalSmooth (engine : Engine) (opts : TSyntax ``msOpts) : TacticM Unit := do
  let `(msOpts| $[semireducible%$semi]? $[with_hyps%$keep]? $[only%$only]? $[[$rules,*]]?) := opts
    | throwUnsupportedSyntax
  evalSatisfy { engine with keepHyps := keep.isSome }
    ((rules.map (·.getElems)).getD #[]) semi.isSome only.isNone

def evalTangent (engine : Engine) (d : Derivative) (opts : TSyntax ``mtOpts) : TacticM Unit := do
  let `(mtOpts| $[semireducible%$semi]? $[with_hyps%$keep]?
      $[(also := $[$name $n],*)]? $[(disch := $tac)]? $[[$rules,*]]? $[at $h]?) := opts
    | throwUnsupportedSyntax
  let extra ← (name.getD #[] |>.zip (n.getD #[])).mapM fun (nm, k) => do
    return { name := ← realizeGlobalConstNoOverloadWithInfo nm, keep := k.getNat : Alias }
  evalDerivative { engine with keepHyps := keep.isSome }
    { d with aliases := d.aliases ++ extra.toList }
    ((rules.map (·.getElems)).getD #[]) semi.isSome (tac.map (·.raw)) h

/--
Like `smooth_at`, for `CmAt` and `CdAt` goals.

* Accepts these judgments (possibly under binders) as goals and rules.
  Also accepts `Cm`, `Cd`, `Reg` (by unfolding).
* Full syntax: `msmooth semireducible with_hyps only [rules]` (options independent).
* Order: syntactic constants; user rules (identifiers); unless `only`, local hypotheses
  (before entering any binders), newest first; builtin rules; fallback decompositions.
  Fails if it can't apply a rule at the root; no backtracking.
* Uses head/arity of function applied to one argument as key (after head
  reduction of beta, let, id, composition). Matches with unification,
  usually instances transparency (or `semireducible`). Allows different
  smoothness order by weakening from higher to lower (returns inequality as
  side goal whether true or not).
* Returns unsolved premises (smoothness of factors; nonzero hypotheses;
  order inequalities; etc.). These are shared and abstracted over used
  binders; this may strengthen the goal. Option `with_hyps` keeps proof binders.
* For ordinary goals without metavariables; as usual, use moderately sized
  terms and coherent instances; after matching a rule only independent proof
  premises should be left.
* `CmAt`: arithmetic, real vector space operations, sums, pairs, CLM evaluation,
  real matrices; fallback lambda construction of vectors and matrices,
  evaluation at constant index, composition (through normed space, leaving
  a `ContDiffAt` premise, or through manifold if inferred by unification).
* `CdAt`: pairs; fallback convert to `CmAt` for linear target, or compose.
  Use `CmAt` hypotheses for real-valued etc. functions; conversion is one way.
-/
scoped syntax &"msmooth" msOpts : tactic

elab_rules : tactic
| `(tactic| msmooth $opts) => evalSmooth smoothEngine opts

/--
Like `tangent_deriv`, for rewriting `mderiv E f x v`.

* Full syntax: `mtangent semireducible with_hyps (also := D 1, ...) (disch := tac) [rules] at h`
  (options independent).
* Rewrites outermost derivatives in target or hypothesis. Returns side goals
  (typically `CmAt E 1 f x` for opaque functions), abstracting used binders
  (`with_hyps` like `msmooth`). Discharger tactics operate on side goals.
* Rules like `tangent_deriv` but using `HasMTan E x v f a`. Accepts this
  judgment also as a goal (reduces to equality).
  Order: syntactic constant, extra rules, builtins, fallback decomposition.
* Operations similar to `msmooth`. Composition through normed space uses
  applied `fderiv` of outer function (side goal differentiability);
  through manifold uses `jac` of inner (`CdAt` at order one).
* `also`: aliases to rewrite as well. Each should unfold to applied `mderiv`
  (or to an earlier alias). Last two arguments: function and point;
  general in codomain like `mderiv`. Supply a number: how many arguments
  just before those two to keep (earlier ones inferred, to restore the
  notation for a computation at the same point and direction).
* Otherwise as `tangent_deriv`; similar limitations.
-/
scoped syntax &"mtangent" mtOpts : tactic

elab_rules : tactic
| `(tactic| mtangent $opts) => evalTangent tangentEngine derivative opts

end
end MSmooth

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
