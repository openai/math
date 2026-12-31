module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Press.Title
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.PressPillar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cut
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube.RenderPush
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Local station laws

Part of our variant of PRS I.K, reusing the periodic solve
analogous to I.I.3.

For joining two outputs drawn from Gaussian ensembles we rotate on a circle.
We also use paths polynomial in a real variable on the interval.
In both cases we need the good estimates along the path. Finite interpolation
lets us bootstrap estimates at fixed parameters to observations along the
path at *arbitrary* parameters. We also obtain Lipschitz estimates.

Here we develop this device and apply it to the short segment tests
and to splitting the moderate residual. Then we construct paths
of metrics, starting with paths allowing comparison with roots other
than those provided by our particular contraction solve. For this
we appeal to the offset-shift API. Combining gives paths joining
roots across all the station steps in the local laws.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl Set Filter

section Arc

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
variable {n m : ℕ} {f g : ℝ → E}

/-- An arc is a rational function with specified denominator.
Allows polynomial and circle coordinates at once. -/
def Arc (n : ℕ) (f : ℝ → E) : Prop :=
  Curve (3*n) (fun t => (1+t^2)^n • f t)

namespace Arc

lemma numerator (hf : Arc n f) : Curve (3*n) (fun t => (1+t^2)^n • f t) := hf

lemma congr (hf : Arc n f) (e : ∀ t, f t = g t) : Arc n g := funext e ▸ hf

lemma curve_denominator (n : ℕ) : Curve (2*n) (fun t : ℝ => (1+t^2)^n) := by
  have h : Curve 2 (fun t : ℝ => 1+t^2) := by
    simpa only [smul_eq_mul, mul_one] using
      (Curve.const (1 : ℝ)).add (.pow 2 le_rfl (1 : ℝ))
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [pow_succ]
    exact ih.smul h

lemma of_curve (hf : Curve n f) : Arc n f :=
  ((curve_denominator n).smul hf).mono (by omega)

lemma const (x : E) : Arc n (fun _ => x) := of_curve (.const x)

lemma add (hf : Arc n f) (hg : Arc n g) : Arc n (fun t => f t + g t) := by
  simp only [Arc, smul_add]
  exact hf.numerator.add hg.numerator

lemma map (hf : Arc n f) (L : E →ₗ[ℝ] F) : Arc n (fun t => L (f t)) :=
  (hf.numerator.map L).congr fun _ => map_smul _ _ _

lemma neg (hf : Arc n f) : Arc n (fun t => - f t) := hf.map (-LinearMap.id)

lemma sub (hf : Arc n f) (hg : Arc n g) : Arc n (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma map₂ (hf : Arc n f) {g : ℝ → F} (hg : Arc m g) (L : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    Arc (n+m) (fun t => L (f t) (g t)) := by
  rw [Arc, Nat.mul_add]
  refine (hf.numerator.map₂ hg.numerator L).congr fun t => ?_
  rw [map_smul L, LinearMap.smul_apply, map_smul, pow_add, mul_smul]

lemma smul {x : ℝ → ℝ} (hx : Arc n x) (hf : Arc m f) : Arc (n+m) (fun t => x t • f t) :=
  hx.map₂ hf (LinearMap.lsmul ℝ E)

lemma mul {x y : ℝ → ℝ} (hx : Arc n x) (hy : Arc m y) : Arc (n+m) (fun t => x t * y t) :=
  hx.smul hy

lemma prodMk (hf : Arc n f) {g : ℝ → F} (hg : Arc n g) :
    Arc n (fun t => (f t, g t)) :=
  hf.numerator.prodMk hg.numerator

lemma pi {ι : Type*} {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℝ (H i)]
    {f : ℝ → ∀ i, H i} (hf : ∀ i, Arc n (fun t => f t i)) : Arc n f :=
  Curve.pi hf

lemma apply {ι : Type*} {f : ℝ → ι → E} (hf : Arc n f) (i : ι) :
    Arc n (fun t => f t i) := hf.map (LinearMap.proj i)

/-- Composition by radial expansion, with a generous (but explicit) degree. -/
lemma poly (hf : Arc n f) {g : E → F} (hg : LinePoly m g) :
    Arc (3*m*n) (fun t => g (f t)) := by
  let p (t r : ℝ) := g (r • ((1+t^2)^n • f t))
  have hr (t : ℝ) : Curve m (p t) := by
    simpa only [p, zero_add] using hg.line 0 ((1+t^2)^n • f t)
  have hp : Curve (m*(3*n)) p :=
    Curve.pi fun r => hg (hf.numerator.const_smul r)
  unfold Arc
  have hle (j : Fin (m+1)) : n*j.val ≤ 3*m*n := by
    rw [Nat.mul_comm n]
    exact Nat.mul_le_mul_right n (by omega)
  have hc : Curve (3*(3*m*n)) (fun t =>
      ∑ j : Fin (m+1), (1+t^2)^(3*m*n-n*j.val) • Curve.coeff j (p t)) :=
    Curve.sum _ fun j _ => ((curve_denominator _).smul (hp.map (Curve.coeff j))).mono (by
      rw [show m*(3*n) = 3*m*n by ring]; omega)
  refine hc.congr fun t => ?_
  have hpos : 1+t^2 ≠ 0 := by positivity
  dsimp only
  rw [show g (f t) = p t ((1+t^2)^n)⁻¹ by
        unfold p; rw [inv_smul_smul₀ (pow_ne_zero _ hpos)],
    (hr t).eval, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, inv_pow, ← pow_mul, pow_sub₀ _ hpos (hle j)]

lemma linePoly_pow (k : ℕ) : LinePoly k (fun t : ℝ => t^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact .const _
  | succ k ih =>
    simp only [pow_succ]
    exact ih.smul LinePoly.id

lemma linePoly_curve (hf : Curve n f) : LinePoly n f := by
  induction hf with
  | add _ _ hf hg => exact hf.add hg
  | pow k hk x => exact ((linePoly_pow k).smul (.const (n := 0) x)).mono hk

end Arc

end Arc

/-! ## The circle -/

/-- The parameter interval [0,1] rotates through a quarter turn. -/
def turn (t : ℝ) : ℝ × ℝ := ((1-t^2)/(1+t^2), 2*t/(1+t^2))

@[simp] theorem turn_zero : turn 0 = (1,0) := by norm_num [turn]
@[simp] theorem turn_one : turn 1 = (0,1) := by norm_num [turn]

theorem turn_unit (t : ℝ) : (turn t).1^2 + (turn t).2^2 = 1 := by
  simp only [turn, div_pow, ← add_div]
  rw [div_eq_one_iff_eq (by positivity)]
  ring

theorem turn_arc_fst : Arc 1 (fun t => (turn t).1) := by
  simp only [Arc, turn, pow_one, smul_eq_mul]
  refine ((Curve.const 1).add (.pow 2 (by decide) (-1))).congr fun t => ?_
  rw [mul_div_cancel₀ _ (by positivity), smul_eq_mul, mul_neg_one, sub_eq_add_neg]

theorem turn_arc_snd : Arc 1 (fun t => (turn t).2) := by
  simp only [Arc, turn, pow_one, smul_eq_mul]
  refine (Curve.pow 1 (by decide) 2).congr fun t => ?_
  rw [mul_div_cancel₀ _ (by positivity), pow_one, smul_eq_mul, mul_comm]

theorem turn_arc : Arc 1 turn := turn_arc_fst.prodMk turn_arc_snd

/-! ## Evaluation and difference estimates -/

namespace Arc

variable {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    {n : ℕ} {f : Family (ℝ → E)} {P : Family E → Prop} {b : Budget} {a t : Hy ℝ}

private lemma eval_numerator (h : Stable b P) (hf : Ev (Arc n f))
    (hp : ∀ k : ℕ, P (f k)) (ha : a ≲[b] 1) :
    P ((1+a^2)^n • f a) := by
  refine h.congr ?_ (hf.mono fun hi => (hi.numerator.eval a).symm)
  refine h.sum fun j _ => h.smul (by simpa only [one_pow] using ha.pow j.val) ?_
  refine h.congr ?_ (hf.mono fun hi => (hi.numerator.interp (Curve.grid_injective _) j).symm)
  exact h.sum fun i _ => h.const_smul _ (h.const_smul _ (hp i))

private lemma inv_bound : ((1+a^2)^n)⁻¹ ≲[b] 1 := by
  refine .of_le (.of_forall (by intro; positivity)) ?_
  exact .of_forall (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))))

/-- A stable estimate on natural samples propagates to all bounded arguments. -/
lemma eval (h : Stable b P) (hf : Ev (Arc n f))
    (hp : ∀ k : ℕ, P (f k)) (ha : a ≲[b] 1) :
    P (f a) := by
  refine h.congr (h.smul (inv_bound (a := a) (n := n)) (eval_numerator h hf hp ha)) ?_
  exact .of_forall (inv_smul_smul₀ (by positivity) _)

/-- Difference estimate without any assumption on the step size. -/
lemma step (h : Stable b P) (hf : Ev (Arc n f))
    (hp : ∀ k : ℕ, P (f k)) (ha : a ≲[b] 1) (ht : t ≲[b] 1) :
    ∃ x : Family E, P x ∧ Ev (f t - f a = (t-a) • x) := by
  let g : Family (ℝ → E) := fun r => f r - f a
  have hg : Ev (Arc n g) := hf.mono fun hi => hi.sub (.const _)
  have hgp (k : ℕ) : P (g k) := h.sub (hp k) (eval h hf hp ha)
  let q : Family (ℝ → E) := fun r => (1+(a+r)^2)^n • g (a+r)
  have hq : Ev (Curve (3*n) q) := hg.mono fun hi => by
    simpa only [smul_eq_mul, mul_one] using (linePoly_curve hi.numerator).line a 1
  obtain ⟨x, hx, e⟩ := h.step hq (fun r =>
    eval_numerator h hg hgp (ha.add (b.bound_one.mpr (b.const r)))) (ht.sub ha)
  refine ⟨_, h.smul (inv_bound (a := t) (n := n)) hx, e.mono fun e => ?_⟩
  simp only [q, g, add_sub_cancel, add_zero, sub_self, smul_zero, zero_add] at e
  rw [smul_comm, ← e, inv_smul_smul₀ (by positivity)]

end Arc

/-! ## Short segment tests

Use a total linear extension of integration; it agrees on our nice fields.
This allows us to do interpolation without side conditions at the parameters
where we aren't evaluating the estimates.
-/

namespace Arc

open MeasureTheory

private def MB (f : V 4 → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, ‖f x‖ ≤ C

private lemma mb_mul {f g : V 4 → ℝ} (hf : MB f) (hg : MB g) (b : V 4) :
    MB (fun z => f z * g (z+b)) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.mul (hg.comp (measurable_id.add_const b)), C*D,
    fun x => (norm_mul_le ..).trans (mul_le_mul (hC _) (hD _) (norm_nonneg _)
      ((norm_nonneg _).trans (hC x)))⟩

local notation "N" => Freq.N

private lemma mb_cnice [Freq] {A : Hy ℝ} {f : Hy (V 4 → ℝ)}
    (h : CNice subpow N A f) : Ev (MB f) := by
  obtain ⟨r, hr, -⟩ := h.scC (Freq.huge.one_lt.mono fun hn => hn.le) 0
  refine hr.mono fun hr => ?_
  have hc : CdBall 0 f _ := (hr.2 0).2
  have hcont : ContinuousOn f {x | x ≠ 0} :=
    fun _ hx => (hc.isCd.contDiffAt hx).continuousAt.continuousWithinAt
  exact ⟨measurable_of_measurable_on_compl_singleton _ hcont.domRestrict.measurable, _, hc.eval⟩

private lemma mb_read [Freq] {a : Hy Tensor} (h : CNice subpow N N⁻¹ a) (i : JetIx) :
    Ev (MB (Music.read N a i)) := by
  have hn : 1 ≲ₛ N := .of_le (.of_forall zero_le_one)
    (Freq.huge.one_lt.mono fun hn => hn.le)
  exact mb_cnice ((((h.jPhys hn).map (ContinuousLinearMap.proj i)).const_smul
    (.refl (N⁻¹ ^ i.1.order))).const_smul (.refl N))

private def line (v x : V 4) : (V 4 → ℝ) →ₗ[ℝ] ℝ :=
  (Tube.hamInt (volume.restrict (Ioc (0:ℝ) 1))).comp
    (LinearMap.pi fun t => LinearMap.proj (x+t • v))

private lemma line_eq (v x : V 4) {f : V 4 → ℝ} (hf : MB f) :
    line v x f = Music.line f v x := by
  obtain ⟨hf,C,hC⟩ := hf
  have hi : IntegrableOn (fun t : ℝ => f (x+t • v)) (Ioc 0 1) :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      (hf.comp (by fun_prop)).aestronglyMeasurable C (.of_forall fun _ => hC _)
  exact Tube.hamInt_of_integrable _ hi

variable {n : ℕ}

private lemma read {a : ℝ → Tensor} (ha : Arc n a) (r : ℝ) (i : JetIx) :
    Arc n (fun t => Music.read r (a t) i) := by
  refine pi fun x => ?_
  have h := ((ha.map (jPhysL ℝ)).apply x).apply i
  exact (h.map (LinearMap.lsmul ℝ ℝ (r⁻¹ ^ i.1.order))).map (LinearMap.lsmul ℝ ℝ r)

variable [Freq]

private lemma stable : Stable (E := ℝ) subpow (fun x => x ≺ₛ 1) where
  zero := by dgrow []
  add hx hy := by dgrow [hx, hy]
  congr hx e := by dgrow [hx, e]
  smul ha hx := by simp only [smul_eq_mul]; dgrow [ha, hx]

private lemma test {a : Hy (ℝ → Tensor)} {f g : Hy (Tensor → ℝ)}
    {t : Hy ℝ} (ht : t ≲ₛ 1)
    (hn : CNice subpow N N⁻¹ (a t))
    (hp : ∀ k : ℕ, Music (a k))
    (he : ∀ b : Hy Tensor, CNice subpow N N⁻¹ b → Ev (g b = f b))
    (hg : Ev (Arc n (fun r => g (a r))))
    (hf : ∀ k : ℕ, f (a k) ≺ₛ 1) : f (a t) ≺ₛ 1 :=
  stable.congr (eval stable hg
    (fun k => stable.congr (hf k) ((he _ (hp k).nice).mono Eq.symm)) ht)
    (he _ hn)

/-- Interpolation of the short segment tests. -/
theorem music {a : Hy (ℝ → Tensor)} (ha : Ev (Arc n a))
    (hp : ∀ k : ℕ, Music (a k)) {t : Hy ℝ} (ht : t ≲ₛ 1) :
    Music (a t) := by
  have hn := eval stable_cnice ha (fun k => (hp k).nice) ht
  refine ⟨hn, ?_, ?_⟩
  · intro i x v hx
    exact test (f := fun u => Music.line (Music.read N u i) v x)
      (g := fun u => line v x (Music.read N u i)) ht hn hp
      (fun _ hu => (mb_read hu i).mono (line_eq _ _))
      (ha.mono fun ha => (ha.read N i).map _) (fun k => (hp k).cancel i hx)
  · intro i j x v y b hx hy hb
    let G : Hy (Tensor → V 4 → ℝ) :=
      fun u z => Music.read N u i z * Music.read N u j (z+b)
    have harc : Ev (Arc (n+n) (fun r => G (a r))) := ha.mono fun ha =>
      pi fun z => ((ha.read N i).apply z).mul ((ha.read N j).apply _)
    refine test (f := fun u => Music.pair N u i j b v x - Music.pair N u i j b v y)
      (g := fun u => (line v x - line v y) (G u)) ht hn hp ?_
      (harc.mono fun h => h.map _) (fun k => (hp k).stable i j hx hy hb)
    intro u hu
    filter_upwards [mb_read hu i, mb_read hu j] with _ hi hj
    have h : MB (G u) := mb_mul hi hj b
    rw [LinearMap.sub_apply, line_eq _ _ h, line_eq _ _ h]
    rfl

end Arc

/-! ## Paths of green pages

`Walk` records the continuity estimates needed to join solved metrics.
We first produce it by sampling a rational family of waves at a fixed
macro datum.
-/

open scoped unitInterval Topology Render.ModuleShortcut

/-- A path with quantitative drift control. -/
structure Walk [Freq] (C : Hy Calendar) (t : Tune) (P : Hy ℕ) (g : Hy (I → Page)) : Prop where
  green (s : Hy I) : Page.Green C t (g s) P
  base : Ev (∀ s, C.macroG.Tendsto (fun r => (g r).d) (𝓝 s) (g s).d)
  drift {s r : Hy I} {τ : Hy ℝ} :
    Ev (0 < τ) → Tiny τ → ((s:ℝ) - r ≲ₛ τ) →
    ((g s).d - (g r).d ≺₀g[poly, C.macroG] τ) →
    Page.Drift C t (g s) (g r) τ

private theorem poly_residue (n ag : ℝ) (d : Core) (p : Parts) :
    LinePoly 3 (residue n ag d p) := by
  have h : LinePoly 1 (fun x => Parts.v n p + x) := (LinePoly.const _).add .id
  exact (((LinePoly.const _).add ((poly_lhs d .id).mono (by decide))).add
    ((poly_quadOp d h h).mono (by decide))).add (poly_cubicOp d h h h)

section

variable [Freq]

local notation "N" => Freq.N

private theorem unit_bound (s : Hy I) : s.1 ≲ₛ 1 :=
  .of_le (.of_forall s.2.1) (.of_forall s.2.2)

private theorem stable_poly :
    Stable subpow (fun x : Hy (Y → Tensor) => ∃ n : ℕ, Ev (LinePoly n (x : Y → Tensor))) where
  zero := ⟨0, .of_forall (by intro; exact LinePoly.const _)⟩
  congr := by
    rintro x y ⟨m,hx⟩ e
    exact ⟨m, (hx.and e).mono fun ⟨h,e⟩ => (congrArg (LinePoly m) e).mp h⟩
  add := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    exact ⟨max m n, (hx.and hy).mono fun ⟨h,k⟩ =>
      (h.mono (le_max_left ..)).add (k.mono (le_max_right ..))⟩
  smul := by
    rintro a x _ ⟨m,hx⟩
    exact ⟨m, hx.mono fun h => h.const_smul _⟩

private theorem stable_loops (P : Hy ℕ) :
    Stable subpow (fun x : Hy Tensor => Ev (Loops P (x : Tensor))) where
  zero := .of_forall (map_zero _)
  congr hx e := (hx.and e).mono fun ⟨h,e⟩ => (congrArg (Loops P) e).mp h
  add hx hy := (hx.and hy).mono fun ⟨h,k⟩ => h.add k
  smul _ hx := hx.mono fun h => h.smul _

private theorem stable_wave (d : Hy Core) : Stable subpow (MainWave d) where
  zero := ⟨0, .null, stable_cnice.zero,
    stable_cnice.congr stable_cnice.zero (.of_forall (lhs_zero _).symm),
    stable_cnice.congr stable_cnice.zero (.of_forall (sub_self _).symm)⟩
  congr := by
    rintro x y ⟨a,h₁,h₂,h₃,h₄⟩ e
    exact ⟨a,h₁,h₂,h₃,h₄.congr (e.mono fun e => congrArg (· - a) e)⟩
  add := by
    rintro x y ⟨a,h₁,h₂,h₃,h₄⟩ ⟨b,k₁,k₂,k₃,k₄⟩
    exact ⟨_, h₁.add k₁, h₂.add k₂,
      (h₃.add k₃).congr (.of_forall (lhs_add ..).symm),
      (h₄.add k₄).congr (.of_forall (add_sub_add_comm ..).symm)⟩
  smul := by
    rintro r x hr ⟨a,h₁,h₂,h₃,h₄⟩
    exact ⟨_, h₁.const_smul (hr.mono subpow_le_poly), stable_cnice.smul hr h₂,
      stable_cnice.congr (stable_cnice.smul hr h₃) (.of_forall (lhs_smul ..).symm),
      stable_cnice.congr (stable_cnice.smul hr h₄) (.of_forall (smul_sub ..))⟩

/-- Sampling a rational arc of waves at a fixed datum.
The auxiliary leading wave is used for the short segment tests. -/
def Sampled (C : Hy Calendar) (t : Tune) (d : Hy Core) (P : Hy ℕ)
    (X : Hy (ℝ → Y → Tensor)) : Prop :=
  ∃ (a : Hy (ℝ → Tensor)) (n : ℕ), Ev (Arc n X ∧ Arc n a) ∧
    ∀ k : ℕ, Signal C t d P (X k) (a k)

namespace Sampled

variable {C : Hy Calendar} {t : Tune} {d : Hy Core} {P : Hy ℕ} {L : Hy Splitter}
    {X : Hy (ℝ → Y → Tensor)} {y : Hy Y}

private theorem split_arc (hl : GoodSplitter C t L)
    (hd : Ev (d ∈ C.K)) {n : ℕ} (hx : Ev (Arc n X)) (hy : BudgetY C t d bottomLevel y) :
    Ev (Arc (3*3*n) (fun r => L d (X r) y)) := by
  obtain ⟨π, -, h⟩ := hl.localize d hd
  have he : Ev (∀ r, L d (X r) y =
      π (residue N t.ag d (crop (cropFreq N t.beta) y) (X r y))) :=
    ev_forall.mpr fun r => h _ y hy
  exact (hx.and he).mono fun ⟨hx,he⟩ =>
    (((hx.apply y).poly (poly_residue ..)).map π).congr fun r => (he r).symm

variable [MusicAPI]

theorem green (h : Sampled C t d P X)
    (ht : t.Good) (hp : Ev (C.p ∣ P)) (hl : GoodSplitter C t L)
    {s : Hy ℝ} (hs : s ≲ₛ 1) :
    Page.Green C t (pageAt L d (X s)) P := by
  obtain ⟨a,n,hx,w⟩ := h
  have ha := hx.right
  replace hx := hx.left
  have hd := (w 0).mem
  refine hl.green ht hp hd (Arc.eval stable_poly hx (fun k => (w k).polynomial) hs)
    (fun y hy ey => Arc.eval (stable_loops _) (hx.mono fun hx => hx.apply y)
      (fun k => (w k).loops hy ey) hs) ?_
  intro y hy
  have hv := split_arc hl hd hx hy
  have hu (k : ℕ) := ((w k).green ht hp hl).ready
  replace hx := hx.mono fun hx => hx.apply y
  refine ⟨⟨_, Arc.music ha (fun k => (w k).music) hs, ?_⟩,
    Arc.eval (stable_wave d) hx (fun k => (hu k).wave hy) hs,
    (Arc.eval (stable_gbound vG_evValid _) hv (fun k => ((hu k).paid hy).cost) hs : _), ?_⟩
  · exact Arc.eval stable_cnice ((hx.and ha).mono fun p => p.1.sub p.2)
      (fun k => (w k).jump ht hy) hs
  · exact (Arc.eval (stable_gbound twoG_evValid _) ((hx.and hv).mono fun p =>
      (p.1.poly (poly_residue ..)).sub (p.2.map (lhsL ℝ d)))
      (fun k => ((hu k).paid hy).err) hs : _)

/-- Interpolate a path from the samples. -/
theorem walk (h : Sampled C t d P X)
    (ht : t.Good) (hp : Ev (C.p ∣ P)) (hl : GoodSplitter C t L) :
    Walk C t P (fun s => pageAt L d (X s)) where
  green s := h.green ht hp hl (unit_bound s)
  base := .of_forall fun _ _ he => .of_forall fun _ => by
    change C.macroG (d - d) _
    rw [sub_self]
    exact Calendar.macroG_valid.mono Calendar.macroG_valid.zero he.le
  drift := by
    intro s r τ hτ he hsr em
    obtain ⟨_,_,hx,w⟩ := h
    replace hx := hx.left
    have hu (k : ℕ) := ((w k).green ht hp hl).ready
    refine ⟨hτ, he, em, ?_, ?_⟩
    · intro y hy
      obtain ⟨_, hz, e⟩ := Arc.step stable_cnice (hx.mono fun hx => hx.apply y)
        (fun k => ((hu k).wave hy).nice) (unit_bound r) (unit_bound s)
      exact ((hz.const_smul hsr).congr (e.mono Eq.symm)).mono
        (.of_ev_eq (.of_forall (mul_comm ..)))
    · intro y hy
      obtain ⟨_, hz, e⟩ := Arc.step (stable_gbound vG_evValid _)
        (split_arc hl (w 0).mem hx hy)
        (fun k => ((hu k).paid hy).cost) (unit_bound r) (unit_bound s)
      exact (vG_evValid.smul hsr hz).congr (e.mono Eq.symm)

end Sampled

/-! ## Interpolating also in the macro datum

Here we assume agreement of the two endpoint waves, up to
negligible error, on the budget. Interpolate linearly and
keep the splitting prescription from the first endpoint fixed.
-/

def chord (d : I → Core) (X X' V : Y → Tensor) (s : I) : Page :=
  ⟨d s, fun y => X y + s.1 • (X' y - X y), V⟩

private theorem chord_fuzz {x z : Hy Tensor} (h : x ≋ z) (s : Hy I) :
    (x + s.1 • (z - x)) ≋ x := by
  intro t
  have hz := h.symm t
  have e : Ev (dist (x t + s.1 • (z t - x t)) (x t) = s.1 * dist (z t) (x t)) :=
    .of_forall (by
      intro
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg s.2.1, dist_eq_norm])
  change Tiny (dist (x t + s.1 • (z t - x t)) (x t))
  dgrow [hz,e,(unit_bound s).mono subpow_le_poly]

theorem chord_walk [Later] [ProjectionAPI] [MusicAPI] [YSpaceAPI]
    {C : Hy Calendar} {t : Tune} {d : Hy (I → Core)} {P : Hy ℕ}
    {X X' V V' : Hy (Y → Tensor)}
    (hc : Calendar.Good C) (ht : t.Good)
    (hd : ∀ s : Hy I, Ev (d s ∈ C.K))
    (hcont : Ev (∀ s, C.macroG.Tendsto d (𝓝 s) (d s)))
    (hn : ∀ s : Hy I, Nearby C (d s) (d 0))
    (h : Page.Green C t ⟨d 0, X, V⟩ P)
    (h' : Page.Green C t ⟨d 1, X', V'⟩ P)
    (sync : ∀ y : Hy Y, BudgetY C t (d 0) bottomLevel y → X y ≋ X' y) :
    Walk C t P (chord d X X' V) := by
  let g : Hy (I → Page) := chord d X X' V
  have move {s : Hy I} {y : Hy Y} (hy : BudgetY C t (d s) bottomLevel y) (r : Hy I) :=
    hy.move ((hn s).trans (hn r).symm) hc ht (hd _) (hd _) ht.bot_run
  have nice {s : Hy I} {y : Hy Y} (hy : BudgetY C t (d s) bottomLevel y) :
      CNice subpow N N⁻¹ (X' y - X y) :=
    (h'.ready.wave (move hy 1)).nice.sub (h.ready.wave (move hy 0)).nice
  refine ⟨fun s => ?_, hcont, ?_⟩
  · have ok {y : Hy Y} (hy : BudgetY C t (d s) bottomLevel y) :
        Spoken t ((g s).X y) ∧ MainWave (d s) ((g s).X y) ∧
          PaidSplit t (d s) y ((g s).X y) (V y) := by
      have hx := h.ready.wave (move hy 0)
      have hz := hx.nice.add (stable_cnice.smul (unit_bound s) (nice hy))
      have e := chord_fuzz (sync y (move hy 0)) s
      exact ⟨(h.hear (move hy 0)).move hx.nice hz e,
        ProjectionAPI.move hc ht (hd _) (hd _) (hn s).symm (move hy 0)
          hx (h.ready.paid (move hy 0)) hz e.symm⟩
    refine ⟨hd s, ⟨?_, fun _ hy => (ok hy).2.1, fun _ hy => (ok hy).1.fade ht,
      fun _ hy => (ok hy).2.2⟩, ?_, fun hy => (ok hy).1⟩
    · obtain ⟨m,hm⟩ := h.ready.polynomial
      obtain ⟨n,hn⟩ := h'.ready.polynomial
      refine ⟨max m n, (hm.and hn).mono fun ⟨⟨hx,hv⟩, hx', _⟩ => ?_⟩
      replace hx := hx.mono (le_max_left m n)
      exact ⟨hx.add (((hx'.mono (le_max_right ..)).sub hx).const_smul _),
        hv.mono (le_max_left ..)⟩
    · intro y hy ey
      exact ((h.loops y (move hy 0) ey).and (h'.loops y (move hy 1) ey)).mono
        fun ⟨⟨x,v⟩,x',_⟩ => ⟨x.add ((x'.sub x).smul _), v⟩
  · intro s r τ hτ he hsr em
    refine ⟨hτ, he, em, ?_, ?_⟩
    · intro y hy
      refine (((nice hy).const_smul hsr).congr ?_).mono
        (.of_ev_eq (.of_forall (mul_comm ..)))
      exact .of_forall (by intro; rw [sub_smul]; simp [chord])
    · exact fun _ _ => vG_evValid.zero.congr (.of_forall (sub_self _).symm)

/-- Internal continuity by testing when both parameter and
macro increments are tiny. -/
theorem continuous_of_drift {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    {g : Hy (I → E)} {p : Hy (Gauge E)} {f : Hy (I → F)} {q : Hy (Gauge F)}
    (hp : EvValid p) (hq : EvValid q) (hg : Ev (∀ s, p.Tendsto g (𝓝 s) (g s)))
    (h : ∀ (s r : Hy I) (τ : Hy ℝ), Ev (0 < τ) → Tiny τ → ((s:ℝ) - r ≲ₛ τ) →
      (g s - g r ≺₀g[poly, p] τ) → f r - f s ≲g[poly, q] τ) :
    Ev (∀ s, q.Tendsto f (𝓝 s) (f s)) := by
  have u : Ev (∀ (s r : I) (e : ℝ), 0 < e → e ≤ pitch N → |(s:ℝ) - r| ≤ e^2 →
      p (g s - g r) (e^3) → q (f r - f s) e) := by
    simp only [ev_forall, ev_imp]
    intro s r e he hs d pg
    have ht : Tiny e := by dgrow [pitch_tiny,he,hs]
    have hd : (s:ℝ) - r ≲ₛ e^2 := by dgrow [d]
    have hf := h s r _ (he.mono fun he => pow_pos he _) (by dgrow [ht]) hd ⟨_,pg,by dgrow [ht]⟩
    simpa only [div_one] using Page.cash hq hf (by dgrow [ht]) (he.mono fun e => e.le)
      zero_lt_one
  filter_upwards [hp, hq, hg, u] with _ hp hq hg u s ε hε
  let e := min ε (pitch N)
  have he : 0 < e := lt_min hε (pitch_pos N)
  filter_upwards [hg s _ (pow_pos he 3), Metric.ball_mem_nhds s (pow_pos he 2)] with r pg d
  refine hq.mono (u s r e he (min_le_right ..) ?_ ?_) (min_le_left ..)
  · rw [← Real.dist_eq, dist_comm]
    exact (Metric.mem_ball.mp d).le
  · simpa only [neg_sub] using hp.neg pg

end

/-! ## Rotating two independent ensembles -/

section

open MeasureTheory ProbabilityTheory

private theorem normal : gaussOne = gaussianReal 0 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  simp only [gaussOne, gaussianPDF_def, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]

private theorem spin₁ (a b : ℝ) (h : a^2 + b^2 = 1) :
    MeasurePreserving (fun z : ℝ × ℝ => a*z.1 + b*z.2) (gaussOne.prod gaussOne) gaussOne := by
  rw [normal]
  let s (c : ℝ) : NNReal := ⟨c^2, sq_nonneg _⟩
  have hp (c : ℝ) :
      MeasurePreserving (fun x => c*x) (gaussianReal 0 1) (gaussianReal 0 (s c)) :=
    ⟨by fun_prop, by rw [gaussianReal_map_const_mul, mul_zero, mul_one]; rfl⟩
  have hj : MeasurePreserving (fun z : ℝ × ℝ => z.1 + z.2)
      ((gaussianReal 0 (s a)).prod (gaussianReal 0 (s b))) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← Measure.conv, gaussianReal_conv_gaussianReal, add_zero,
      show s a + s b = 1 from Subtype.ext h]
  exact hj.comp ((hp a).prod (hp b))

variable {K : Type}

/-- Two-roll circular interpolation. -/
def spin (s : ℝ) (ω : Bool × K → ℝ) (i : K) :=
  (turn s).1 * ω (false,i) + (turn s).2 * ω (true,i)

@[simp] theorem spin_zero (ω : Bool × K → ℝ) : spin 0 ω = fun i => ω (false,i) := by
  ext; simp [spin]

@[simp] theorem spin_one (ω : Bool × K → ℝ) : spin 1 ω = fun i => ω (true,i) := by
  ext; simp [spin]

theorem spin_arc (ω : Bool × K → ℝ) : Arc 1 (fun s => spin s ω) :=
  Arc.pi fun _ => (turn_arc_fst.mul (Arc.const (n := 0) _)).add
    (turn_arc_snd.mul (Arc.const (n := 0) _))

theorem spin_law [Fintype K] (s : ℝ) :
    MeasurePreserving (spin s) (gaussLaw (Bool × K)) (gaussLaw K) :=
  (measurePreserving_pi _ _ fun _ : K => spin₁ _ _ (turn_unit s)).comp <|
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ K (fun _ => gaussOne)
      (fun _ => gaussOne)).symm _).comp <|
    (measurePreserving_sumPiEquivProdPi (fun _ => gaussOne)).comp <|
    ((measurePreserving_piCongrLeft (fun _ => gaussOne) (Equiv.boolProdEquivSum K).symm).symm _)

private theorem poly_prod {E : Type} [AddCommGroup E] [Module ℝ E]
    (s : Finset K) {d : K → ℕ} {f : K → E → ℝ} (h : ∀ i, LinePoly (d i) (f i)) :
    LinePoly (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact LinePoly.const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).smul ih

private theorem poly_eval (p : Polynomial ℝ) (i : K) :
    LinePoly p.natDegree (fun g : K → ℝ => p.eval (g i)) := by
  simp only [Polynomial.eval_eq_sum_range]
  refine LinePoly.sum _ fun j hj => ?_
  have h := (Arc.linePoly_pow j).comp (.linear (LinearMap.proj i : (K → ℝ) →ₗ[ℝ] ℝ))
  rw [mul_one] at h
  exact (h.const_smul _).mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

variable [Fintype K]

private theorem poly_weight {d : ℕ} (l : Fin d → K) :
    LinePoly d (fun g => wickWeight g l) := by
  classical
  let m (i : K) := (Finset.univ.filter fun j => l j = i).card
  have h : ∑ i, m i = d := by
    unfold m; rw [Finset.sum_card_fiberwise_eq_card_filter _ _ l]; simp
  refine (poly_prod (d := m) Finset.univ fun i => (poly_eval _ i).mono
    (Polynomial.natDegree_map_le.trans Polynomial.natDegree_hermite.le)).mono h.le

theorem poly_wick {J E : Type} [Fintype J] [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (e : J ≃ (Fin d → K)) (f : J → E) : LinePoly d (fun g => wickEval e g f) := by
  simp only [wickEval_apply]
  exact LinePoly.sum _ fun i _ => (poly_weight _).smul (.const (n := 0) _)

theorem poly_read (p : Pieces K) : LinePoly 5 p.readA :=
  (poly_wick slots1 _).mono (by decide)

theorem poly_X (p : Pieces K) (n : ℝ) : LinePoly 5 (p.X n) := by
  have h (a b) : LinePoly 5 (fun g : K → ℝ => (wick1 g a : Tensor) + wick3 g b) :=
    ((poly_wick slots1 _).mono (by decide)).add ((poly_wick slots3 _).mono (by decide))
  exact ((poly_read p).add ((h ..).add ((h ..).add (poly_wick slots5 _)))).add
    (LinePoly.sum _ fun _ _ => ((poly_wick slots2 _).mono (by decide)).add (h ..))

end

/-! ## Joining any station roots

Fix a proposal for the calendar, and a green page. First we get
a root from the central solve, with an improved price thanks to
its zero right hand side. Then join to it from any loose root, by
varying the offset in the Picard solve.
-/

open Studio Stat.D.Page

local notation "N" => Freq.N

variable [Tape] [Freq]
    {C : Hy Calendar} {t : D.Tune} {k : ℕ} {M : Hy ℝ} {P : Hy ℕ}
    {D : Hy Page} {p : Hy Proposal} {pipe : Hy Pipe} {y : Hy Y}

structure Booth (C : Hy Calendar) (t : Stat.D.Tune) (k : ℕ) (M : Hy ℝ) (P : Hy ℕ)
    (p : Hy Proposal) (pipe : Hy Pipe) : Prop extends Frame C t k M P where
  prop : GoodProposal C t p pipe

namespace Frame

variable (h : Frame C t k M P)
include h

theorem penultimate : RunLevel t (t.k-1) ∧ auxLevel ≤ t.k-1 := by
  have h₁ := h.tune.k
  have h₂ := bottom_lt_aux
  exact ⟨⟨by omega, Nat.sub_le ..⟩, by omega⟩

theorem margin : ∃ j, RunLevel t j ∧ j + 100 ≤ t.k ∧ k+5 ≤ j := by
  have h₁ := h.tune.k
  have h₂ := bottom_lt_aux
  have h₃ := h.level
  exact ⟨t.k-100, ⟨by omega, Nat.sub_le ..⟩, by omega, by omega⟩

private theorem finish [Later] [SealAPI] {a : Hy Pair} {z : Hy Y}
    (g : Green C t D P)
    (ha : Solved C t p pipe D (.flat z) (t.k-1) 0 a)
    (hz : Ev (Loops P z)) :
    Finished C D P (t.k-1) a.1 := by
  refine SealAPI.finish h.cal ha h.penultimate.2 h.dvd hz ?_ g.loops
  filter_upwards [ha.offset.mem, h.cap] with _ hz e
  obtain ⟨_,hz⟩ := hz
  obtain ⟨hc,hm⟩ := (yG_ball.mp hz).2.2.1
  rw [e] at hc
  exact hc.eq_zero_two hm.1.1

theorem goal [Later] [MusicAPI] {i : ℕ} (g : Green C t D P)
    (hy : BudgetY C t D.d bottomLevel y) (hf : Finished C D P i y)
    (hi : t.k-1 ≤ i) (m : ℕ) :
    Ev (Goal k m P M D.d.g (D.metric y)) := by
  have hk : k + 5 ≤ i := by have := h.level; omega
  have u := g.tuned h.cal.toGood h.tune hy hf
  have ht := MusicAPI.tests (K := fun [UIdx] => (univ : Set Unit)) (d := fun _ => D.d)
    (h := fun _ => D.metric y) (fun _ _ => u) m M h.high h.low
  filter_upwards [hf.good, hf.echo, hf.vac, hf.intrinsic, hf.reg hk, h.cap, ht]
    with _ hg he hv hx hr hc ht
  rw [hc] at hv hx
  obtain ⟨s,hs,hK,hm,ht⟩ := ht
  exact ⟨⟨hg, hv, he, hr, hx⟩, s, hs, hK, hm, ht () trivial⟩

end Frame

section

variable [Later] [YSpaceAPI] [DefectAPI] [ModelAPI]

namespace Booth

variable (h : Booth C t k M P p pipe) (g : Green C t D P)

include h g

local notation "YG" => yG N C t.beta D.d
local notation "FG" => forceG N C.α

theorem good : Page.Good C t p pipe D Form.plain t.k :=
  good_plain h.cal h.tune h.prop g.mem g.ready

local notation "a" => D.central N C t p

section

variable [CageAPI]

theorem center : Solved C t p pipe D Form.plain t.k 0 a :=
  (h.good g).central_solved

theorem improved : a.1 ≲g[subpow, YG t.k] defectRate t := by
  let r : Hy ℝ := (FG t.k).norm a.2
  have ha := h.center g
  have hf : Ev (FG t.k a.2 r) := ha.inside.f.mono fun hf => forceG_valid.self ⟨_,hf⟩
  obtain ⟨hp, he, -⟩ := ha.prop.bound g.mem ha.level (ha.ansatz ha.level le_rfl ha.inside.y) hf
  have hd : Form.plain.defect D a.1 ≲g[subpow, FG t.k] defectRate t := by
    simp only [Form.plain_defect]
    exact DefectAPI.small h.cal.toGood h.tune g.mem g.ready ha.level ha.inside.y
  have hr : r ≲ₛ defectRate t := by
    obtain ⟨s, hs, hb⟩ := hd
    have b : Ev (0 ≤ r ∧ r ≤ 2*s) := by
      filter_upwards [ha.fixed, he, hf, hs] with _ eq he hf hs
      have b : FG t.k a.2 (r/8 + s) := by
        conv => lhs; rw [← eq]
        simp only [step, zero_sub]
        exact forceG_valid.sub (forceG_valid.neg he) hs
      have h₁ := forceG_valid.nonneg hf
      have h₂ : r ≤ r/8 + s := forceG_valid.norm_le b
      exact ⟨h₁, by linarith only [h₁,h₂]⟩
    dgrow [b,hb]
  have hs : Form.plain.split D a.1 ≲g[subpow, YG t.k] defectRate t := by
    simp only [Form.plain_split]
    exact (cost_low ha.level (g.ready.paid (ha.inside.y.bot ha.level)).cost).trans
      (split_vs_defectRate h.tune).bound
  exact (yG_evValid.sub (hp.trans hr) hs).congr (ha.fixed.mono fun he => by
    unfold step at he
    exact congrArg Prod.fst he)

theorem imprint : Ev (Imprint N t C.l D.d P D.X a.1) := by
  have hs : defectRate t ≺ₛ salary N t := by
    dgrow [h.tune.powers] unfolding [defectRate, salary]
  have hb := cash yG_evValid (h.improved g) hs.little (salary_pos.mono fun h => h.le) zero_lt_one
  simp only [div_one] at hb
  have ha := h.center g
  have hl := ha.inherit_loops h.cal (.of_forall .zero) (bottom_lt_aux.trans_le h.tune.aux_le)
    h.dvd g.loops (.of_forall .zero)
  filter_upwards [ha.equation, hl, hb, h.cap] with _ he hl hb hc
  exact (printed hc).mpr ⟨he, hl.fst, hb⟩

end

local notation "j" => t.k-1
local notation "R" => stipend N t

theorem prev : Page.Good C t p pipe D Form.plain (t.k-1) :=
  (h.good g).weaken h.penultimate.1 (Nat.sub_le ..)

variable (hy : Loose C t D.d P D.X y)
include hy

local notation "z" => y + Form.plain.split D y
local notation "L" => Form.plain.matrix D

theorem offset : z ≲g[subpow, YG t.k] R :=
  yG_evValid.add
    (hy.fee.trans (by dgrow [h.tune.powers] unfolding [salary, stipend]))
    ((h.good g).split (hy.budget h.tune))

variable [PillarAPI]

theorem seat (s : Hy I) :
    Page.Good C t p pipe D (.flat (s.1 • z)) j := by
  have h₁ := h.prev g
  have hj : j+1 = t.k := by have := h.tune.k; omega
  have hb := (hy.budget h.tune).weaken h₁.level.pos h₁.level.2
  have hz := h.offset g hy
  refine PillarAPI.seat (f := Form.plain) h₁ hb (by omega) ?_ ?_
  · simp only [hj]
    simpa only [one_mul] using yG_evValid.smul (unit_bound s) hz
  · have hm : L y z ≲g[subpow, FG j] R :=
      (forceG_evValid.neg (h₁.small h₁.level le_rfl hb)).congr <| hy.vac.mono fun e => by
        change -(vacuum _ _ _ - _) = _
        rw [e, zero_sub, neg_neg]
    have hs := forceG_evValid.smul (unit_bound s) hm
    simp only [one_mul] at hs
    exact hs.congr (((ModelAPI.law h.cal h.tune g.mem h.tune.top_run).and hz.mem).mono
      fun ⟨l,u⟩ => ((l _ _ _ u).2.1 _).symm)

theorem seat_end : Page.Good C t p pipe D (.flat z) j := by
  simpa only [show (1:I).1 = 1 by rfl, one_smul] using h.seat g hy 1

theorem attach : Solved C t p pipe D (.flat z) j 0 (y,0) := by
  refine ⟨h.seat_end g hy, .zero, ?_, ?_⟩
  · refine In.weaken (i := t.k) ?_ h.penultimate.1.pos (Nat.sub_le ..)
    filter_upwards [hy.ball h.tune, demand_pos (t := t)] with _ hb hs
    exact ⟨hb, forceG_valid.zero_of_nonneg hs.le⟩
  · filter_upwards [hy.vac] with _ e
    have hs : (Form.flat z).split D y = -y := by
      change Y.low _ - z = _
      rw [Form.plain_split]
      abel
    rw [step]
    simp only [Form.defect, errorWith, map_zero, hs, add_neg_cancel, sub_zero, zero_sub, neg_neg]
    congr 1
    change -L y 0 - (vacuum _ _ _ - L y 0) = 0
    rw [e, zero_sub, sub_self]

omit [PillarAPI] [Later] [YSpaceAPI] [DefectAPI] [ModelAPI] in
theorem loops : Ev (Loops P z) := by
  filter_upwards [hy.loops, g.loops y ((hy.budget h.tune).bot h.tune.top_run) hy.loops]
    with _ hl hv
  rw [Form.plain_split]
  exact hl.add (hv.2.prod .zero)

theorem finished [SealAPI] : Finished C D P j y :=
  h.finish g (h.attach g hy) (h.loops g hy)

theorem goal [SealAPI] [MusicAPI] (m : ℕ) : Ev (Goal k m P M D.d.g (D.metric y)) :=
  h.toFrame.goal g ((hy.budget h.tune).bot h.tune.top_run) (h.finished g hy) le_rfl m

theorem gap {s r : Hy I} {b : Hy Pair} {τ : Hy ℝ} {i : ℕ}
    (hi : RunLevel t i) (hij : i ≤ t.k-1)
    (hd : (s:ℝ) - r ≲ₛ τ)
    (hb : Solved C t p pipe D (.flat (r.1 • z)) j 0 b) :
    b - D.step p (.flat (s.1 • z)) 0 b ≲g[poly, D.pairG N C t i] τ := by
  have hz : z ≲g[subpow, YG i] R :=
    (h.offset g hy).map (Freq.huge.pos.mono fun hn _ => yG_mono hn hi.pos hi.2)
  have hm : L b.1 z ≲g[subpow, FG i] R := by
    have by' := (hb.weaken hi hij).inside.y
    refine (forceG_evValid.sub ((h.seat_end g hy).small hi hij by')
      ((h.good g).small hi hi.2 by')).congr ?_
    filter_upwards [defect_slide Form.plain ((h.good g).weaken hi hi.2) by' hz.mem] with _ e
    exact sub_eq_iff_eq_add'.mpr e
  have eq : Ev (b.1 - (D.step p (.flat (s.1 • z)) 0 b).1 = -((s.1-r.1) • z)) := by
    filter_upwards [hb.fixed] with _ e
    conv => lhs; lhs; rw [← e]
    simp only [step, Form.split, Form.flat, sub_smul]
    abel
  refine gbound_pairG.mpr ⟨?_,?_⟩
  · exact (((yG_evValid.neg (yG_evValid.smul hd hz)).congr (eq.mono Eq.symm)).trans
      (by dgrow [h.tune.powers] unfolding [stipend])).mono subpow_le_poly
  · refine (((forceG_evValid.smul hd hm).congr ?_).trans
      (by dgrow [h.tune.powers] unfolding [stipend, weight])).mono subpow_le_poly
    filter_upwards [eq, (h.seat g hy s).force_gap (q := 0) hb.inside, hb.equation,
      ModelAPI.law h.cal h.tune g.mem hi, hz.mem] with _ e hf he l hm
    rw [Prod.snd_sub, hf, e, sub_zero, ← neg_smul]
    change _ = (Form.flat (r.1 • z)).vac _ _ _ - model _ _ _ _
    rw [he, (l _ _ _ hm).2.1, neg_smul, zero_sub, neg_neg]
    rfl

variable [CageAPI] [CrudeAPI] [SealAPI] [MusicAPI]

theorem join (m : ℕ) :
    Ev ((cdGauge k).Links (Goal k m P M D.d.g) (D.metric a.1) (D.metric y)) := by
  have hj := bottom_lt_aux.trans_le h.penultimate.2
  let path : Hy (I → Pair) := fun s => D.solve N C t p (.flat (s.1 • z)) j 0
  have sol (s : Hy I) : Solved C t p pipe D (.flat (s.1 • z)) j 0 (path s) :=
    (h.seat g hy s).solved hj .zero
  have e₀ : Ev (path 0 = a) := by
    have hs := sol 0
    simp only [show (0:I).1 = 0 by rfl, zero_smul] at hs
    exact Solved.unique hs ((h.center g).weaken h.penultimate.1 (Nat.sub_le ..)) hj
  have e₁ : Ev (path 1 = (y,0)) := by
    have hs := sol 1
    simp only [show (1:I).1 = 1 by rfl, one_smul] at hs
    exact Solved.unique hs (h.attach g hy) hj
  let f : Hy (I → Tensor) := fun s => D.metric (path s).1
  have points : Ev (∀ s, Goal k m P M D.d.g (f s)) := by
    refine ev_forall.mpr fun s => ?_
    exact h.toFrame.goal g ((sol s).inside.y.bot (sol s).level)
      (h.finish g (sol s) ((h.loops g hy).mono fun l => l.smul _)) le_rfl m
  have cont : Ev (∀ s, (cdGauge k).Tendsto f (𝓝 s) (f s)) := by
    obtain ⟨i,hi,hij,hk⟩ := h.margin
    have hi' : i < t.k-1 := by omega
    refine continuous_of_drift (g := fun _ => f 0) (p := cdGauge k)
      cd_evValid cd_evValid (.of_forall fun _ _ hc => .of_forall fun _ => by
        rw [sub_self]
        exact (cdGauge_valid _).zero_of_nonneg hc.le) ?_
    intro s r τ hp ht hd _
    exact (cdGauge_drop (show k ≤ i-5 by omega)).gbound <|
      (sol s).metric_gap hi hi' (sol r).inside hp ht
        (h.gap g hy hi hi'.le hd (sol r))
  filter_upwards [points, cont, e₀, e₁] with _ pts cont e₀ e₁
  exact ⟨f, congrArg (fun b => D.metric b.1) e₀, congrArg (fun b => D.metric b.1) e₁,
    pts, fun s => (pts s).base.mem, cont⟩

end Booth

variable [PillarAPI] [CageAPI] [CrudeAPI] [SealAPI] [MusicAPI]

theorem Walk.join {g : Hy (I → Page)} (w : Walk C t P g)
    (h : Booth C t k M P p pipe) {S : Hy (Tensor → Prop)} {m : ℕ}
    (hs : Ev (∀ s u, Goal k m P M (g s).d.g u → S u))
    {y' : Hy Y} (hl : Loose C t (g 0).d P (g 0).X y) (hr : Loose C t (g 1).d P (g 1).X y') :
    Ev ((cdGauge k).Links S ((g 0).metric y) ((g 1).metric y')) := by
  let f : Hy (I → Tensor) := fun s => (g s).metric ((g s).central N C t p).1
  have points : Ev (∀ s, Goal k m P M (g s).d.g (f s)) :=
    ev_forall.mpr fun s =>
      h.goal (w.green s) (loose h.cap (h.imprint (w.green s))) m
  have cont : Ev (∀ s, (cdGauge k).Tendsto f (𝓝 s) (f s)) := by
    obtain ⟨i,hi,hik,hk⟩ := h.margin
    refine continuous_of_drift (.of_forall Calendar.macroG_valid) cd_evValid w.base
      (fun s r τ hp ht hd hm => ?_)
    exact (cdGauge_drop (show k ≤ i-5 by omega)).gbound <|
      (w.drift hp ht hd hm).metric_diff (h.center (w.green r)) hi hik (h.center (w.green s))
  filter_upwards [h.join (w.green 0) hl m, h.join (w.green 1) hr m, points, cont, hs]
    with _ l r pts con sub
  have mid : (cdGauge k).Links S (f 0) (f 1) :=
    ⟨f, rfl, rfl, fun s => sub s _ (pts s),
      fun s => (pts s).base.mem, con⟩
  exact (l.symm.mono (fun _ => sub 0 _)).trans (cdGauge_valid _)
    (mid.trans (cdGauge_valid _) (r.mono (fun _ => sub 1 _)))

end

/-! ## Ports for joining one or two arcs -/

/-- Every metric in a set comes from a loose root. -/
def Port (C : Hy Calendar) (t : Stat.D.Tune) (d : Hy Core) (P : Hy ℕ)
    (X : Hy (Y → Tensor)) (R : Hy (Tensor → Prop)) : Prop :=
  ∀ x : Hy Tensor, Ev (R x) →
    ∃ y : Hy Y, Loose C t d P X y ∧ Ev (readPrint d X y = x)

def sheet (n : ℝ) (t : Stat.D.Tune) (l : ℕ) (d : Core) (P : ℕ)
    (X : Y → Tensor) (x : Tensor) :=
  ∃ y, Imprint n t l d P X y ∧ readPrint d X y = x

variable {d : Hy Core} {R R' : Hy (Tensor → Prop)}

namespace Frame

variable {X X' : Hy (Y → Tensor)}
    (h : Frame C t k M P)
include h

theorem port_across {n : Hy ℝ} {Q : Hy ℕ}
    (he : Ev (X = X')) (hl : Ev (N ≤ n)) (hc : N ≐ₛ n) (hp : Ev (Q ∣ P)) :
    Port C t d P X (sheet n t C.l d Q X') := by
  intro x hx
  obtain ⟨y,hy⟩ := ev_exists.mp hx
  have hy : Ev (Imprint n t C.l d Q X y ∧ readPrint d X y = x) :=
    (he.and hy).mono fun ⟨e,hy⟩ => e ▸ hy
  exact ⟨_, (loose_across h.cap h.tune hl hc hy.left).dvd hp, hy.right⟩

theorem port_period {Q : Hy ℕ} (he : Ev (X = X')) (hp : Ev (Q ∣ P)) :
    Port C t d P X (sheet N t C.l d Q X') :=
  h.port_across he (.of_forall le_rfl) ⟨.refl _, .refl _⟩ hp

theorem port (he : Ev (X = X')) :
    Port C t d P X (sheet N t C.l d P X') :=
  h.port_period he (.of_forall (dvd_refl _))

theorem booth [Later] [ProposalAPI] :
    ∃ q : Hy Proposal, ∃ s : Hy Pipe, Booth C t k M P q s :=
  let ⟨_,_,hp⟩ := ProposalAPI.make h.cal h.tune
  ⟨_,_,h,hp⟩

end Frame

section

variable [Later] [ProposalAPI] [YSpaceAPI] [DefectAPI] [ModelAPI]
    [PillarAPI] [CageAPI] [CrudeAPI] [SealAPI] [MusicAPI]

theorem Walk.bridge {g : Hy (I → Page)} (w : Walk C t P g)
    (h : Frame C t k M P) {S : Hy (Tensor → Prop)} {m : ℕ}
    (hs : Ev (∀ s u, Goal k m P M (g s).d.g u → S u))
    (hl : Port C t (g 0).d P (g 0).X R) (hr : Port C t (g 1).d P (g 1).X R') :
    Ev (Bridge k S R R') := by
  simp only [Bridge, ev_forall, ev_imp]
  intro x hx x' hx'
  obtain ⟨_,l,e⟩ := hl x hx
  obtain ⟨_,r,e'⟩ := hr x' hx'
  obtain ⟨_,_,b⟩ := h.booth
  filter_upwards [e, e', w.join b hs l r] with _ e e' u
  rw [← e, ← e']
  exact u

namespace Sampled

variable [ProjectionAPI] {X X' : Hy (ℝ → Y → Tensor)}

theorem bridge (a : Sampled C t d P X) (h : Frame C t k M P)
    (hl : Port C t d P (X 0) R) (hr : Port C t d P (X 1) R') (m : ℕ) :
    Ev (Bridge k (Goal k m P M d.g) R R') :=
  let ⟨_,s⟩ := ProjectionAPI.plan h.cal.toGood h.tune
  (a.walk h.tune h.dvd s).bridge h (m := m) (.of_forall fun _ _ => id) hl hr

theorem chain (a : Sampled C t d P X) (a' : Sampled C t d P X') (h : Frame C t k M P)
    (hl : Port C t d P (X 0) R) (he : Ev (X 1 = X' 0)) (hr : Port C t d P (X' 1) R') (m : ℕ) :
    Ev (Bridge k (Goal k m P M d.g) R R') := by
  obtain ⟨_,s⟩ := ProjectionAPI.plan h.cal.toGood h.tune
  obtain ⟨_,_,b⟩ := h.booth
  have g := (a'.walk h.tune h.dvd s).green 0
  filter_upwards [a.bridge h hl (h.port he) m, a'.bridge h (h.port (.of_forall rfl)) hr m,
    b.imprint g] with _ l r y x hx x' hx'
  exact (l x hx _ ⟨_,y,rfl⟩).trans (cdGauge_valid _) (r _ ⟨_,y,rfl⟩ x' hx')

end Sampled
end

/-! ## From station data to signals and samples -/

open Micro

variable {c : Hy Chart}

namespace Frame

variable (h : Frame C t k M P)
    {e : Family (Err.Engine NoiseSlot)}

include h

theorem doubled : Frame C t k M (2*P) :=
  { h with dvd := h.dvd.mono fun u => dvd_mul_of_dvd_right u 2 }

theorem quiet (he : Ad C.K P e) :
    Quiet C.K P t.ag t.δ (fun d => (e.troupe d).wave) (e.master N) := by
  rw [h.ag, h.delta]
  exact he.quiet

variable [Later] [MusicAPI] [WickTheory] [YSpaceAPI]

theorem signal (hr : Regime C.K P) (he : Ad C.K P e) (hd : Ev (d ∈ C.K)) :
    ∀ᶠ (ω : Family Dice) in odds,
      Signal C t d P (Stat.D.act N t (e.master N) ω d) (((e.master N) d 0).readA ω) := by
  filter_upwards [(h.quiet he).signals h.cal.toGood h.tune hr h.dvd (.singleton _ d)
    (fun _ hm => he.spectral hm) (fun _ hm => he.loops hm)] with ω hw
  exact hw d (.of_forall (Finset.mem_singleton_self _)) hd

variable [Play]

theorem one (hg : Guard C.K c P) (hd : Ev (d ∈ C.K)) :
    ∀ᶠ (ω : Family Dice) in odds,
      Signal C t d P (poster N t c d P ω) (((Tape.master N c P) d 0).readA ω) :=
  h.signal hg.reg (Play.ad hg) hd

theorem rotated (hg : Guard C.K c P) (hd : Ev (d ∈ C.K)) :
    ∀ᶠ (ω : Family (Bool × NoiseSlot → ℝ)) in gauss (Bool × NoiseSlot) 1,
      Sampled C t d P (fun s => poster N t c d P (spin s ω)) := by
  have hs : ∀ᶠ (ω : Family (Bool × NoiseSlot → ℝ)) in gauss (Bool × NoiseSlot) 1, ∀ n : ℕ,
      Signal C t d P (poster N t c d P (spin n ω))
        (((Tape.master N c P) d 0).readA (spin n ω)) :=
    eventually_countable_forall.mpr fun n =>
      (Cross.tendsto_gauss (.of_forall (spin_law n))).eventually (h.one hg hd)
  filter_upwards [hs] with ω hw
  exact ⟨fun s => ((Tape.master N c P) d 0).readA (spin s ω), _, .of_forall
    ⟨Arc.pi fun y => (spin_arc ω).poly (poly_X _ _), (spin_arc ω).poly (poly_read _)⟩, hw⟩

theorem two (hg : Guard C.K c P) (hr : Guard C.K c (2*P)) (hd : Ev (d ∈ C.K)) :
    ∀ᶠ (ω : Family Dice) in odds, ∃ X : Hy (ℝ → Y → Tensor),
      Sampled C t d (2*P) X ∧ Ev (X 0 = poster N t c d P ω) ∧
      Ev (X 1 = poster N t c d (2*P) ω) := by
  obtain ⟨a,ha,hp,he⟩ := Play.double hg hr.reg
  let e : Family (ℝ → Master NoiseSlot) := fun s => (a (turn s)).master N
  have hs : ∀ᶠ (ω : Family Dice) in odds, ∀ n : ℕ,
      Signal C t d (2*P) (Stat.D.act N t (e n) ω d) ((e n d 0).readA ω) :=
    eventually_countable_forall.mpr fun n =>
      h.doubled.signal hr.reg (he _ (.of_forall (turn_unit n))) hd
  filter_upwards [hs] with ω hw
  refine ⟨fun s => Stat.D.act N t (e s) ω d,
    ⟨fun s => (e s d 0).readA ω, 3*5*1, ?_, hw⟩, ?_, ?_⟩
  · filter_upwards [hp,hd] with _ hp hd
    obtain ⟨gx,gy⟩ := hp _ hd ω
    exact ⟨Arc.pi fun _ => (turn_arc.poly gx).apply _, turn_arc.poly gy⟩
  · exact ha.mono fun a => by dsimp only [e]; rw [turn_zero, a.1]; rfl
  · exact ha.mono fun a => by dsimp only [e]; rw [turn_one, a.2]; rfl

end Frame

omit [Tape] in
theorem Sampled.of_segment {X : Hy (ℝ → Y → Tensor)} {a : Hy Tensor}
    (hd : Ev (d ∈ C.K)) (hx : Cross.Segment C t d P a X) (ha : Music a) :
    Sampled C t d P X := by
  obtain ⟨n, hn⟩ := hx.curve
  obtain ⟨l, hl⟩ := hx.poly
  refine ⟨(fun _ => a), n, hn.mono (fun h =>
    ⟨Arc.pi fun y => .of_curve (h y), Arc.const _⟩), fun k =>
    ⟨hd, ⟨l, hl.mono fun h => h _⟩, ?_, ha, hx.yield (.const (k:ℝ))⟩⟩
  intro y _ hy
  filter_upwards [hx.echo, hy] with _ e h
  rw [Loops, ← e P (dvd_refl _), h.eq]

/-! ## Station laws -/

namespace Frame

variable [Later] [ProposalAPI] [YSpaceAPI] [DefectAPI] [ModelAPI]
    [PillarAPI] [CageAPI] [CrudeAPI] [SealAPI] [MusicAPI]
    [WickTheory] [Play] [ProjectionAPI]
    (h : Frame C t k M P)

include h

omit [CrudeAPI] in
theorem station (hc : Guard C.K c P) (hd : Ev (d ∈ C.K)) (m i : ℕ) (hi : 2*i+1 ≤ t.k) :
    ∀ᶠ (ω : Family Dice) in odds, Ev (
      (∃ x, Reads N t C.l c d P ω x) ∧
      (∀ x, Reads N t C.l c d P ω x → Goal k m P M d.g x ∧
          Anchorage N i d C.l t.δ (Tape.master N c P) ω x) ∧
      ∀ y, Imprint N t C.l d P (poster N t c d P ω) y →
        (cdGauge (t.k + 20)).mem (poster N t c d P ω y)) := by
  obtain ⟨_,_,b⟩ := h.booth
  obtain ⟨L,s⟩ := ProjectionAPI.plan h.cal.toGood h.tune
  filter_upwards [h.one hc hd] with ω sig
  have g := sig.green h.tune h.dvd s
  let A : Hy Page := pageAt L d (poster N t c d P ω)
  have u : Ev (∀ y, Imprint N t C.l d P A.X y →
      (Goal k m P M d.g (A.metric y) ∧
        Anchorage N i d C.l t.δ (Tape.master N c P) ω (A.metric y)) ∧
      (cdGauge (t.k + 20)).mem (A.X y)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have l := loose h.cap hy
    have w := l.budget h.tune
    exact ((b.goal g l m).and ((b.finished g l).anchorage h.tune w (.of_forall rfl) hi)).and
      (nice_cost (g.ready.wave (w.bot h.tune.top_run)).nice _).mem
  filter_upwards [u, b.imprint g] with _ u e
  refine ⟨⟨_,_,e,rfl⟩, ?_, fun y hy => (u y hy).2⟩
  rintro _ ⟨y,h,rfl⟩
  exact (u y h).1

theorem pair (hc : Guard C.K c P) (hd : Ev (d ∈ C.K)) (m : ℕ) :
    ∀ᶠ ω in gauss (Bool × NoiseSlot) 1, Ev (Bridge k (Goal k m P M d.g)
      (Reads N t C.l c d P (fun i => ω (false,i)))
      (Reads N t C.l c d P (fun i => ω (true,i)))) := by
  filter_upwards [h.rotated hc hd] with ω a
  exact a.bridge h
    (h.port (.of_forall (congrArg _ (spin_zero ω))))
    (h.port (.of_forall (congrArg _ (spin_one ω)))) m

theorem double (hc : Guard C.K c P) (hc' : Guard C.K c (2*P)) (hd : Ev (d ∈ C.K)) (m : ℕ) :
    ∀ᶠ (ω : Family Dice) in odds, Ev (Bridge k (Goal k m (2*P) M d.g)
      (Reads N t C.l c d P ω)
      (Reads N t C.l c d (2*P) ω)) := by
  filter_upwards [h.two hc hc' hd] with ω u
  obtain ⟨_,a,l,r⟩ := u
  exact a.bridge h.doubled (h.doubled.port_period l (.of_forall (dvd_mul_left ..)))
    (h.doubled.port r) m

theorem interval [MaskTheory] {d : Hy (I → Core)} (hc : Guard C.K c P)
    (hd : Ev (∀ s, d s ∈ C.K)) (ht : Ev (∀ s, C.macroG.Tendsto d (𝓝 s) (d s)))
    (hn : ∀ s : Hy I, Nearby C (d s) (d 0)) (m : ℕ) :
    ∀ᶠ (ω : Family Dice) in odds, Ev (Bridge k (fun x => ∃ s, Goal k m P M (d s).g x)
      (Reads N t C.l c (d 0) P ω)
      (Reads N t C.l c (d 1) P ω)) := by
  replace hd := ev_forall.mp hd
  obtain ⟨L,s⟩ := ProjectionAPI.plan h.cal.toGood h.tune
  filter_upwards [h.one hc (hd 0), h.one hc (hd 1), Catalog.noise] with ω l r cost
  have w := chord_walk h.cal.toGood h.tune hd ht hn (l.green h.tune h.dvd s) (r.green h.tune h.dvd s)
    (fun _ => (h.quiet (Play.ad hc)).sync h.cal.toGood h.tune cost (hd _) (hd _) (hn 1).symm)
  refine w.bridge h (m := m) (.of_forall fun s _ u => ⟨s,u⟩)
    (h.port ?_) (h.port ?_) <;>
    exact .of_forall (by intro; funext y; simp [chord])

end Frame

omit [Freq] in
public theorem makeTitle [ProposalAPI] [YSpaceAPI] [DefectAPI] [ModelAPI]
    [PillarAPI] [CageAPI] [CrudeAPI] [SealAPI] [MusicAPI]
    [MaskTheory] [WickTheory] [ProjectionAPI] [Play] [Align] [Cross.API] :
    Title where
  station := Frame.station
  pair := Frame.pair
  double := Frame.double
  interval h := Frame.interval h
  cross := by
    intro g f _ C t k M P d c c' h hc hc' hd hl ht hb hm m
    have hlg := @Later.mk g (Later.huge.mono hl)
    obtain ⟨ρ, hi, ha⟩ := Align.pair _ g inferInstance hlg hc hc' hd ht hl hb (hm.mono Eq.symm)
    refine ⟨ρ, hi, ?_⟩
    have hN : Ev (g.«N» ≤ 2*N) := by
      have hs := (Budget.StrictBound.strict ht).lt
      filter_upwards [hs, Freq.huge.one_lt] with _ hs hn
      rw [abs_one] at hs
      linarith only [le_abs_self (g.«N» - N), hs, hn]
    have co : N ≐ₛ g.«N» :=
      ⟨.of_le (Freq.huge.pos.mono fun x => x.le) hl,
        (Budget.Bound.of_le (g.huge.pos.mono fun x => x.le) hN).trans (by dgrow [])⟩
    have l := (Play.ad hc).stationed hd
    have r := letI : Freq := g; (Play.ad hc').stationed hd
    rw [← h.ag, ← h.delta] at l r
    rw [← h.delta] at ha
    filter_upwards [Cross.API.mix inferInstance h.cal.toGood h.tune hd h.dvd (hl.and hN) l r hi ha,
      (Cross.tendsto_gauss_inj hi).eventually (h.one hc hd)] with ω mix u
    obtain ⟨_,_,a,b,e⟩ := mix
    exact (Sampled.of_segment hd a u.music).chain (.of_segment hd b u.music) h
      (h.port e.left) e.right.left (h.port_across e.right.right hl co (.of_forall (dvd_refl _))) m

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Vacuum.Press.makeTitle

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Press
