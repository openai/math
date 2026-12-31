module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM

/-!
# Algebraic operations on plots

After additivity (`Basic`):

* `map_on` for a `LinearOn` operator (linearity in powers, just on one disk);
  in particular, closure under moderate linear maps
* `bilinear` for a moderate bilinear operator: approximate just the first input,
  then use linearity in the second, and monomials-times-plots are plots
* `comp`: substitution into arc plots
* Specializations to seminormed spaces, including many `est` rules
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

open scoped Est

variable {K : Scale} {m : PlotKind} {a b : ℝ} {s : ℋ ℝ} {j : ℤ}

namespace PowerBall

variable {A : ℋ (Type*)} [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A]
variable {B : PowerBall K A}
variable {C : ℋ (Type*)} [∀ [Cur], AddCommGroup C] [∀ [Cur], Module ℝ C]
variable {B' : PowerBall K C}
variable {D : ℋ (Type*)} [∀ [Cur], AddCommGroup D] [∀ [Cur], Module ℝ D]
variable {B'' : PowerBall K D}
variable {f : ℋ (ℝ → A)}

/-- Linear in powers on a disk, with a bound. -/
structure LinearOn (B : PowerBall K A) (B' : PowerBall K C) (a b : ℝ)
    (L : ℋ (A → C)) : Prop where
  bd {x : ℋ A} : B.Bd a x → B'.Bd b (L x)
  add {x y : ℋ A} : B.Bd a x → B.Bd a y → B'.Negl (L (x + y) - (L x + L y))
  smul {t : ℋ ℝ} {x : ℋ A} : K.Bd 0 t → B.Bd a x → B'.Negl (L (t • x) - t • L x)

theorem Bd.rescale {x : ℋ A} (hx : B.Bd (a + b) x) :
    ∃ (s : ℋ ℝ) (y : ℋ A), K.Bd b s ∧ B.Bd a y ∧ ∀ [Cur], s • y = x := by
  let s : ℋ ℝ := K.val ^ b
  refine ⟨s, s⁻¹ • x, (K.pow_mag b).bd, ?_, ?_⟩
  · exact (hx.smul (K.pow_mag b).inv.bd).mono (by linarith)
  · intro
    exact smul_inv_smul₀ (Real.rpow_pos_of_pos K.pos b).ne' _

theorem Bd.rescale_zero {x : ℋ A} (hx : B.Bd b x) :
    ∃ (s : ℋ ℝ) (y : ℋ A), K.Bd b s ∧ B.Bd 0 y ∧ ∀ [Cur], s • y = x :=
  Bd.rescale (by simpa)

theorem LinearOn.lip {L : ℋ (A → C)} (hL : B.LinearOn B' a b L)
    {x y : ℋ A} (hx : B.Bd a x) (hy : B.Bd a y)
    {r : ℝ} (h : B.Bd (a + r) (x - y)) : B'.Bd (b + r) (L x - L y) := by
  rcases le_total 0 r with hr | hr
  · exact ((hL.bd hx).sub (hL.bd hy)).mono (by linarith)
  obtain ⟨s, z, hs, hz, e⟩ := h.rescale
  have hs' := hs.mono hr
  have h₁ := hL.smul hs' hz (b + r)
  have h₂ := hL.add (hz.smul_zero hs') hy (b + r)
  have h₃ := ((hL.bd hz).smul hs).mono (show _ ≤ b + r by rw [add_comm])
  apply ((h₁.add h₂).add h₃).congr
  evt []
  rw [e, sub_add_cancel]
  abel

theorem LinearOn.sum {L : ℋ (A → C)} (hL : B.LinearOn B' a b L)
    {ι : Type*} {s : Finset ι} {f : ℋ (ι → A)} (h : ∀ i ∈ s, B.Bd a (f i)) :
    B'.Negl (L (∑ i ∈ s, f i) - ∑ i ∈ s, L (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hL.smul (K.const_bd (0 : ℝ)) Bd.zero
  | @insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := h j (by simp [hj])
    apply ((hL.add (h i (by simp)) (Bd.sum s hs)).add (ih hs)).congr
    evt []
    simp only [Finset.sum_insert hi]
    abel

namespace Plot

theorem mono_smul (hf : B.Plot m f) (hj : m.adm j) :
    B.Plot m (fun t => m.mono j t • f t) := by
  apply of_approx
  intro a
  obtain ⟨b, hb⟩ := hf.bound
  obtain ⟨n, c, hc, e⟩ := hf.approx_bd hb a
  refine ⟨fun t => m.mono j t • m.part n c t, ?_, fun t ht => ?_⟩
  · simp only [PlotKind.part, Finset.smul_sum]
    apply sum (f := fun i t => m.mono j t • (m.mono i t • c i))
    intro i hi
    have hi' := (PlotKind.mem_range.mp hi).1
    refine (mono (hj.add hi') (hc i hi).modt).congr fun _ ht => ?_
    evt [ht.mono_add hj hi'] with h
    rw [h, smul_smul]
  · simpa only [← smul_sub] using (e t ht).smul_zero (ht.mono hj)

theorem map_on (hf : B.Plot m f) {L : ℋ (A → C)}
    (hb : ∀ t : ℋ ℝ, K.PlotDom m t → B.Bd a (f t))
    (hL : B.LinearOn B' a b L) : B'.Plot m (fun t => L (f t)) := by
  apply of_approx
  intro d
  obtain ⟨n, c, hc, e⟩ := hf.approx_bd hb (a + (d - b))
  refine ⟨fun t => L (m.part n c t), ?_, fun t ht => ?_⟩
  · have h (j) (hj : j ∈ m.range n) : B'.Plot m (fun t => L (m.mono j t • c j)) := by
      have hj' := (PlotKind.mem_range.mp hj).1
      apply (mono hj' (hL.bd (hc j hj)).modt).congr_negl
      intro _ ht
      simpa using (hL.smul (ht.mono hj') (hc j hj)).neg
    apply (sum (f := fun j t => L (m.mono j t • c j)) _ h).congr_negl
    intro _ ht
    simpa [PlotKind.part] using (hL.sum (fun j hj =>
      (hc j hj).smul_zero (ht.mono (PlotKind.mem_range.mp hj).1))).neg
  · exact (hL.lip (hb t ht) (part_bd hc ht) (e t ht)).mono (by linarith only)

theorem map_linear (hf : B.Plot m f) (L : ℋ (A → C))
    (hadd : ∀ x y : ℋ A, B.Modt x → B.Modt y → B'.Negl (L (x + y) - (L x + L y)))
    (hsmul : ∀ (t : ℋ ℝ) (x : ℋ A), K.Modt t → B.Modt x → B'.Negl (L (t • x) - t • L x))
    (hbd : ∀ x : ℋ A, B.Bd 0 x → B'.Bd b (L x)) :
    B'.Plot m (fun t => L (f t)) := by
  obtain ⟨a, ha⟩ := hf.bound
  apply hf.map_on (b := a + b) ha
  refine ⟨?_, fun hx hy => hadd _ _ hx.modt hy.modt, fun hr hx => hsmul _ _ hr.modt hx.modt⟩
  intro x hx
  obtain ⟨s, y, hs, hy, e⟩ := hx.rescale_zero
  apply ((hsmul _ _ hs.modt hy.modt (a + b)).add ((hbd _ hy).smul hs)).congr
  evt []
  rw [sub_add_cancel, e]

theorem map (hf : B.Plot m f) (L : ℋ (A →ₗ[ℝ] C))
    (hL : ∀ x : ℋ A, B.Bd 0 x → B'.Bd b (L x)) : B'.Plot m (fun t => L (f t)) := by
  refine hf.map_linear _ ?_ ?_ hL <;> intros
  · simp only [map_add, sub_self]; exact Negl.zero
  · simp only [map_smul, sub_self]; exact Negl.zero

theorem bilinear {g : ℋ (ℝ → C)} (hf : B.Plot m f) (hg : B'.Plot m g)
    (L : ℋ (A →ₗ[ℝ] C →ₗ[ℝ] D))
    (hL : ∀ (x : ℋ A) (y : ℋ C), B.Bd 0 x → B'.Bd 0 y → B''.Bd b (L x y)) :
    B''.Plot m (fun t => L (f t) (g t)) := by
  have hm {a d : ℝ} {x : ℋ A} {y : ℋ C} (hx : B.Bd a x) (hy : B'.Bd d y) :
      B''.Bd (a + (d + b)) (L x y) := by
    obtain ⟨_, _, hs, hx, e⟩ := hx.rescale_zero
    obtain ⟨_, _, ht, hy, e'⟩ := hy.rescale_zero
    apply (((hL _ _ hx hy).smul ht).smul hs).congr
    evt []
    rw [← e, ← e', map_smul L, LinearMap.smul_apply, map_smul]
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨d, hd⟩ := hg.bound
  apply of_approx
  intro r
  obtain ⟨n, c, hc, e⟩ := hf.approx_bd ha (r - (d + b))
  refine ⟨fun t => L (m.part n c t) (g t), ?_, fun t ht => ?_⟩
  · simp only [PlotKind.part, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    apply sum (f := fun j t => m.mono j t • L (c j) (g t))
    intro j hj
    apply mono_smul _ (PlotKind.mem_range.mp hj).1
    exact hg.map (L (c j)) fun _ hy => hm (hc j hj) hy
  · simpa using hm (e t ht) (hd t ht)

@[est] theorem smul (hf : B.Plot m f) {g : ℋ (ℝ → ℝ)} (hg : K.Plot m g) :
    B.Plot m (fun t => g t • f t) := by
  exact hg.ball.bilinear hf (LinearMap.lsmul ℝ A) fun _ _ hx hy => hy.smul_zero hx

theorem prodMk {g : ℋ (ℝ → C)} (hf : B.Plot m f) (hg : B'.Plot m g) :
    (B.prod B').Plot m (fun t => (f t, g t)) := by
  have h₁ := hf.map (B' := B.prod B') (LinearMap.inl ℝ A C)
    (b := 0) fun _ hx => ⟨hx, Bd.zero⟩
  have h₂ := hg.map (B' := B.prod B') (LinearMap.inr ℝ A C)
    (b := 0) fun _ hx => ⟨Bd.zero, hx⟩
  apply (h₁.add h₂).congr
  intros
  evt []
  simp

theorem fst {f : ℋ (ℝ → A × C)} (hf : (B.prod B').Plot m f) :
    B.Plot m (fun t => (f t).1) := by
  exact hf.map (LinearMap.fst ℝ A C) fun _ hx => hx.1

theorem snd {f : ℋ (ℝ → A × C)} (hf : (B.prod B').Plot m f) :
    B'.Plot m (fun t => (f t).2) := by
  exact hf.map (LinearMap.snd ℝ A C) fun _ hx => hx.2

theorem comp (hf : B.Plot .arc f) {g : ℋ (ℝ → ℝ)} (hg : K.Plot m g)
    (hb : ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd 0 (g t)) : B.Plot m (fun t => f (g t)) := by
  have hp (n : ℕ) : K.Plot m (fun t => (g t) ^ n) := by
    induction n with
    | zero => simpa using K.plot_const m (1 : ℝ)
    | succ n ih =>
      simpa only [smul_eq_mul, pow_succ'] using (ih.ball.smul hg).normed
  apply of_approx
  intro a
  obtain ⟨b, h⟩ := hf.bound
  obtain ⟨n, c, hc, e⟩ := hf.approx_bd h a
  refine ⟨fun t => PlotKind.arc.part n c (g t), ?_, fun t ht => e (g t) (hb t ht)⟩
  apply sum (f := fun j t => PlotKind.arc.mono j (g t) • c j)
  intro j hj
  apply (const_bd (hc _ hj)).smul
  lift j to ℕ using (PlotKind.mem_range.mp hj).1.nonneg
  simp only [PlotKind.arc_mono]
  exact hp _

end Plot
end PowerBall

namespace Scale.Plot

variable {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
variable {F : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup F] [∀ [Cur], NormedSpace ℝ F]
variable {G : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup G] [∀ [Cur], NormedSpace ℝ G]
variable {f : ℋ (ℝ → E)}

/-- A moderate linear operator preserves plots. -/
theorem linear_map (hf : K.Plot m f) (L : ℋ (E →ₗ[ℝ] F))
    (h : ∀ x : ℋ E, K.Bd 0 x → K.Bd b (L x)) :
    K.Plot m (fun t => L (f t)) :=
  (hf.ball.map (B' := K.ball F) (b := b) L h).normed

theorem bilinear_map {g : ℋ (ℝ → F)} (hf : K.Plot m f) (hg : K.Plot m g)
    (L : ℋ (E →ₗ[ℝ] F →ₗ[ℝ] G))
    (h : ∀ (x : ℋ E) (y : ℋ F), K.Bd 0 x → K.Bd 0 y → K.Bd b (L x y)) :
    K.Plot m (fun t => L (f t) (g t)) :=
  (hf.ball.bilinear hg.ball (B'' := K.ball G) (b := b) L h).normed

/-! ### Continuous linear and bilinear maps -/

theorem clm (hf : K.Plot m f) {L : ℋ (E →L[ℝ] F)} (hL : K.Modt L) :
    K.Plot m (fun t => L (f t)) := by
  obtain ⟨_, h⟩ := hL
  exact hf.linear_map L.toLinearMap fun _ hx => h.clm_apply hx

theorem bilinear {g : ℋ (ℝ → F)} (hf : K.Plot m f) (hg : K.Plot m g)
    {L : ℋ (E →L[ℝ] F →L[ℝ] G)} (hL : K.Modt L) :
    K.Plot m (fun t => L (f t) (g t)) := by
  obtain ⟨_, h⟩ := hL
  exact hf.bilinear_map hg L.toLinearMap₁₂ fun _ _ hx hy => (h.clm_apply hx).clm_apply hy

section Fixed

variable {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem map {f : ℋ (ℝ → X)} (hf : K.Plot m f) (L : X →L[ℝ] Y) :
    K.Plot m (fun t => L (f t)) := by
  exact hf.clm (K.const_bd L).modt

theorem bilin {f : ℋ (ℝ → X)} {g : ℋ (ℝ → Y)}
    (hf : K.Plot m f) (hg : K.Plot m g) (L : X →L[ℝ] Y →L[ℝ] Z) :
    K.Plot m (fun t => L (f t) (g t)) := by
  exact hf.bilinear hg (K.const_bd L).modt

end Fixed

@[est] theorem clm_apply {L : ℋ (ℝ → E →L[ℝ] F)}
    (hL : K.Plot m L) (hf : K.Plot m f) : K.Plot m (fun t => L t (f t)) := by
  exact hL.bilinear_map hf (ContinuousLinearMap.id ℝ _).toLinearMap₁₂
    fun _ _ hx hy => hx.clm_apply hy

/-! ### Products -/

@[est] theorem prodMk {g : ℋ (ℝ → F)} (hf : K.Plot m f) (hg : K.Plot m g) :
    K.Plot m (fun t => (f t, g t)) := by
  have h₁ := hf.linear_map (LinearMap.inl ℝ E F) fun _ hx =>
    hx.mono_left (by evt []; simp)
  have h₂ := hg.linear_map (LinearMap.inr ℝ E F) fun _ hx =>
    hx.mono_left (by evt []; simp)
  apply (h₁.add h₂).congr
  intros
  evt []
  simp

@[est] theorem fst {f : ℋ (ℝ → E × F)} (hf : K.Plot m f) : K.Plot m (fun t => (f t).1) := by
  exact hf.linear_map (LinearMap.fst ℝ E F) fun _ hx =>
    hx.mono_left (by evt []; exact norm_fst_le _)

@[est] theorem snd {f : ℋ (ℝ → E × F)} (hf : K.Plot m f) : K.Plot m (fun t => (f t).2) := by
  exact hf.linear_map (LinearMap.snd ℝ E F) fun _ hx =>
    hx.mono_left (by evt []; exact norm_snd_le _)

/-! ### Multiplication -/

section

variable {A : ℋ (Type*)} [∀ [Cur], NormedRing A] [∀ [Cur], NormedAlgebra ℝ A]

@[est] theorem mul {f g : ℋ (ℝ → A)} (hf : K.Plot m f) (hg : K.Plot m g) :
    K.Plot m (fun t => f t * g t) := by
  exact hf.bilinear_map hg (LinearMap.mul ℝ A) fun _ _ hx hy => hx.mul hy

@[est] theorem smul [∀ [Cur], Module A E] [∀ [Cur], IsBoundedSMul A E]
    [∀ [Cur], IsScalarTower ℝ A E] {g : ℋ (ℝ → A)} (hg : K.Plot m g) (hf : K.Plot m f) :
    K.Plot m (fun t => g t • f t) := by
  exact hg.bilinear_map hf (Algebra.lsmul ℝ ℝ E).toLinearMap fun _ _ hx hy => hx.smul hy

end

@[est] theorem pow {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f : ℋ (ℝ → R)}
    (hf : K.Plot m f) (n : ℕ) : K.Plot m (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using K.plot_const m (1 : R)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

@[est] theorem prod {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]
    {ι : Type*} (s : Finset ι) {f : ℋ (ι → ℝ → R)}
    (h : ∀ i ∈ s, K.Plot m (f i)) : K.Plot m (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using K.plot_const m (1 : R)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

@[est] theorem div_const {R : Type*} [NormedField R] [NormedAlgebra ℝ R]
    {f : ℋ (ℝ → R)} (hf : K.Plot m f) (x : R) : K.Plot m (fun t => f t / x) := by
  simpa only [div_eq_mul_inv] using hf.mul (K.plot_const m x⁻¹)

/-! ### Complex values -/

@[est] theorem ofReal {f : ℋ (ℝ → ℝ)} (hf : K.Plot m f) :
    K.Plot m (fun t => (f t : ℂ)) := by
  exact hf.map Complex.ofRealCLM

@[est] theorem re {f : ℋ (ℝ → ℂ)} (hf : K.Plot m f) : K.Plot m (fun t => (f t).re) := by
  exact hf.map Complex.reCLM

@[est] theorem im {f : ℋ (ℝ → ℂ)} (hf : K.Plot m f) : K.Plot m (fun t => (f t).im) := by
  exact hf.map Complex.imCLM

@[est] theorem conj {f : ℋ (ℝ → ℂ)} (hf : K.Plot m f) :
    K.Plot m (fun t => (starRingEnd ℂ) (f t)) := by
  exact hf.map Complex.conjCLE.toContinuousLinearMap

@[est] theorem star [∀ [Cur], StarAddMonoid E] [∀ [Cur], StarModule ℝ E]
    [∀ [Cur], NormedStarGroup E] (hf : K.Plot m f) :
    K.Plot m (fun t => star (f t)) := by
  let L : ℋ (E →ₗ[ℝ] E) :=
    { toFun := Star.star
      map_add' := star_add
      map_smul' := by simp }
  exact hf.linear_map L fun _ hx => hx.mono_left (by evt []; simp [L])

/-! ### Precomposition -/

theorem comp (hf : K.Plot .arc f) {g : ℋ (ℝ → ℝ)} (hg : K.Plot m g)
    (hb : ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd 0 (g t)) : K.Plot m (fun t => f (g t)) := by
  exact (hf.ball.comp hg hb).normed

theorem comp_mul (hf : K.Plot .arc f) (hs : K.Bd 0 s) :
    K.Plot .arc (fun t => f (s * t)) := by
  exact hf.comp ((const_bd hs).mul (K.plot_id .arc)) fun t ht => by simpa using hs.mul ht.bd

theorem comp_add (hf : K.Plot .arc f) (hs : K.Bd 0 s) :
    K.Plot .arc (fun t => f (s + t)) := by
  exact hf.comp ((const_bd hs).add (K.plot_id .arc)) fun t ht => hs.add ht.bd

theorem laur (hf : K.Plot .arc f) : K.Plot .laur f := by
  exact hf.comp (K.plot_id .laur) fun _ ht => ht.bd

end Scale.Plot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
