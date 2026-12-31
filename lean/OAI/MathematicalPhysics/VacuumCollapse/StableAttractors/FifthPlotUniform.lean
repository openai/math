module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds

/-!
# Uniformity of plots and pointwise criteria

On any `Sat` locus, pointwise plot convergence is automatically uniform
in the index. Curves controlled linearly by such a family inherit plot
behavior (`plot_of_control`). Applications to abstract power balls, sums
and coordinate families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

variable {K : Scale} {m : PlotKind} {n : ℕ} {a b : ℝ}
variable {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
variable {ι : ℋ (Type*)} {D : (ℋ ι) → Prop}

namespace Scale
open scoped Sat.Tactic

variable {f : ℋ (ι → ℝ → E)}

theorem plot_uniform_bound (hD : Sat D) (hf : ∀ i : ℋ ι, D i → K.Plot m (f i)) :
    ∃ b, ∀ i : ℋ ι, D i → ∀ t : ℋ ℝ, K.PlotDom m t → K.Bd b (f i t) := by
  obtain ⟨b, hb⟩ := Modt.uniform (K := K) (f := fun x : ι × ℝ => f x.1 x.2)
    ((hD.comp Prod.fst).and (sat_plotDom.comp Prod.snd)) (fun x hx => (hf _ hx.1).modt hx.2)
  refine ⟨b, fun i hi t ht => (K.pow_mag b).bd.mono_left ?_⟩
  exact (hb (i, t) ⟨hi, ht⟩).mono fun h => h.trans (le_abs_self _)

/-- Uniform series convergence on a `Sat` family. -/
theorem plot_uniform_series (hD : Sat D) (hf : ∀ i : ℋ ι, D i → K.Plot m (f i)) (a : ℝ) :
    ∃ N, ∀ n ≥ N, ∀ i : ℋ ι, D i → ∀ t : ℋ ℝ, K.PlotDom m t →
      K.Bd a (f i t - m.part n (K.pcoeff m (f i)) t) := by
  let P (n : ℕ) (i : ℋ ι) := ∃ t : ℋ ℝ, K.PlotDom m t ∧
    K.Lo a (f i t - m.part n (K.pcoeff m (f i)) t)
  have hP (n) : Sat (P n) := by unfold P; sati
  obtain ⟨N, hN⟩ := hD.finite_stage hP (by
    intro i hi h
    obtain ⟨n, hn⟩ := (hf _ hi).series (a - 1)
    obtain ⟨t, ht, e⟩ := h n
    linarith only [e.le (hn n le_rfl t ht)])
  refine ⟨N, fun n hn i hi => ?_⟩
  have hp := hN _ hi
  push Not at hp
  obtain ⟨k, hk, hp⟩ := hp
  have ha : (K.ball E).Approx m a k (f i) := by
    refine ⟨K.pcoeff m (f i), fun t ht => ?_⟩
    obtain ⟨_, hc, h⟩ := not_lo_iff.mp (fun h => hp ⟨t, ht, h⟩)
    exact h.mono hc.le
  exact fun _ => (ha.pad (hk.trans hn)).pcoeff (K.handles_ball _)

end Scale

-- Fixed-degree interpolation uses only a fixed finite stencil of standard nodes plus t.

private def stencil (m : PlotKind) (n : ℕ) {N : ℕ} (w : ℤ → Fin N → ℝ) (t : ℝ) :
    Fin (N + 1) → ℝ :=
  Fin.cons 1 (fun i => -(m.part n (fun j => w j i) t))

private theorem sum_stencil {U : Type*} [AddCommGroup U] [Module ℝ U]
    (m : PlotKind) (n : ℕ) {N : ℕ} (w : ℤ → Fin N → ℝ) (z : Fin N → ℝ)
    (f : ℝ → U) (t : ℝ) :
    ∑ i, stencil m n w t i • f (Fin.cons (α := fun _ => ℝ) t z i) =
      f t - m.part n (fun j => ∑ k, w j k • f (z k)) t := by
  rw [Fin.sum_univ_succ]
  simp only [stencil, Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul, PlotKind.part,
    Finset.sum_neg_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul, smul_eq_mul]
  rw [Finset.sum_comm, sub_eq_add_neg]

private theorem stencil_cancel {U : Type*} [AddCommGroup U] [Module ℝ U]
    {N : ℕ} {w : ℤ → Fin N → ℝ} {z : Fin N → ℝ}
    (hw : ∀ k ∈ m.range n, ∀ j : ℤ, ∑ i, w j i * m.mono k (z i) = if k = j then 1 else 0)
    (c : ℤ → U) (t : ℝ) :
    ∑ i, stencil m n w t i • m.part n c (Fin.cons (α := fun _ => ℝ) t z i) = 0 := by
  rw [sum_stencil, sub_eq_zero]
  symm
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg _ (PowerBall.sum_dual_part hw c hj)

namespace PowerBall

variable {A : ℋ (Type*)} [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A]
variable {B : PowerBall K A} {f : ℋ (ℝ → A)}

/-- Control by pointwise plots: it suffices to test comparison on finite
linear combinations (with subpower scalars). -/
theorem plot_of_control (hD : Sat D) (g : ℋ (ι → ℝ → E))
    (hg : ∀ i : ℋ ι, D i → K.Plot m (g i))
    (h : ∀ b, ∃ a, ∀ (n : ℕ) (t r : ℋ (Fin n → ℝ)),
      (∀ k, K.PlotDom m (t k)) → (∀ k, K.Bd 0 (r k)) →
      (∀ i : ℋ ι, D i → K.Bd a (∑ k, r k • g i (t k))) →
      B.Bd b (∑ k, r k • f (t k))) :
    B.Plot m f := by
  rw [plot_iff]
  constructor
  · -- Moderation by testing a scaled single sample.
    obtain ⟨c, hc⟩ := Scale.plot_uniform_bound hD hg
    obtain ⟨a, ha⟩ := h 0
    let d := min 0 (a - c)
    refine ⟨0 - d, fun t ht => Bd.of_smul (K.pow_mag d).lo ?_⟩
    have hb := (K.pow_mag d).bd
    have h1 := ha 1 (fun _ => t) (fun _ => K.val ^ d) (fun _ => ht)
      (fun _ => hb.mono (min_le_left ..))
    simp only [Fin.sum_univ_one] at h1
    exact h1 fun i hi => (hb.smul (hc i hi t ht)).mono
      (by linarith only [show d ≤ a - c from min_le_right ..])
  · -- Approximation by interpolation. Its residual is a linear combination
    -- cancelling on degree n polynomials: small for g and thus for f.
    intro b
    obtain ⟨a, ha⟩ := h b
    obtain ⟨n, hn⟩ := Scale.plot_uniform_series hD hg a
    have hS : ∀ x ∈ Set.Icc (0.8 : ℝ) 1.2, K.PlotDom m x :=
      fun x hx => .of_mem (by evt []; exact hx)
    obtain ⟨N, z, w, hz, hw⟩ := interpolation_dual n Scale.plot_interval_infinite hS
    refine ⟨n, fun j => ∑ i, w j i • f (z i), fun t ht => ?_⟩
    simp only [← sum_stencil]
    let t' : ℋ (Fin (N + 1) → ℝ) := Fin.cons t z
    have ht' (i) : K.PlotDom m (t' i) := by
      cases i using Fin.cases with
      | zero => simpa [t']
      | succ i => simpa [t'] using hS _ (hz i)
    have hr (i) : K.Bd 0 (stencil m n w t i) := by
      cases i using Fin.cases with
      | zero => simpa [stencil] using K.const_bd (1 : ℝ)
      | succ i =>
        simp only [stencil, Fin.cons_succ]
        exact Scale.Bd.neg (part_bd (B := K.ball ℝ) (fun j _ => K.const_bd (w j i)) ht)
    apply ha _ t' _ ht' hr
    intro i hi
    have hb := Scale.Bd.sum Finset.univ fun k _ =>
      (hr k).smul (hn n le_rfl i hi _ (ht' k))
    simpa only [t', zero_add, smul_sub, Finset.sum_sub_distrib, stencil_cancel hw, sub_zero]
      using hb

private theorem modt_sum {J : Type*} (s : Finset J) {f : ℋ (J → A)}
    (h : ∀ i, B.Modt (f i)) : B.Modt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Modt.zero (B := B))
  | @insert i s hi ih => simpa [hi] using (h i).add ih

/-- A bounded curve is a plot if so under every readout of
a detecting family. Only backwards detection needed, not forwards
bounds on observations. -/
theorem plot_of_observer (hD : Sat D) (L : ℋ (ι → A →ₗ[ℝ] E))
    (hd : ∀ b, ∃ a, ∀ x : ℋ A, B.Modt x →
      (∀ i : ℋ ι, D i → K.Bd a (L i x)) → B.Bd b x)
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → B.Modt (f t))
    (hp : ∀ i : ℋ ι, D i → K.Plot m (fun t => L i (f t))) :
    B.Plot m f := by
  apply plot_of_control hD (fun i t => L i (f t)) hp
  intro b
  obtain ⟨a, ha⟩ := hd b
  exact ⟨a, fun _ _ _ ht hr h => ha _
    (modt_sum _ fun k => (hf _ (ht k)).smul (hr k).modt)
    (fun i hi => by simpa using h i hi)⟩

end PowerBall

omit [∀ [Cur], NormedSpace ℝ E] in
private theorem hsum_bd_dep [∀ [Cur], Nonempty ι] {s : ℋ (Finset ι)} {f : ℋ (ι → E)}
    (hs : K.Bd a (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → K.Bd b (f i)) :
    K.Bd (a + b) (∑ i ∈ s, f i) := by
  intro c hc
  obtain ⟨d, hb, hd⟩ := exists_between (show b < c - a by linarith)
  have hi : Ev (∀ i ∈ s, ‖f i‖ ≤ K.val ^ d) :=
    Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => h i hi d hb
  evt [hi, hs (c - d) (by linarith)] with hi hs
  refine (norm_sum_le_of_le (n := fun _ => K.val ^ d) s hi).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ K.val ^ (c - d) * K.val ^ d :=
      mul_le_mul_of_nonneg_right (by simpa using hs) (Real.rpow_nonneg K.pos.le _)
    _ = _ := by rw [← Real.rpow_add K.pos, sub_add_cancel]

namespace Scale.Plot
open scoped Est

/-- Plot closure under hyperfinite sums of moderate cardinality. -/
theorem hsum_dep [∀ [Cur], Nonempty ι] {s : ℋ (Finset ι)} {f : ℋ (ι → ℝ → E)}
    (hs : K.Bd a (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → K.Plot m (f i)) :
    K.Plot m (fun t => ∑ i ∈ s, f i t) := by
  apply PowerBall.Plot.normed
  apply PowerBall.plot_of_control (Sat.ev fun i => i ∈ s) f h
  intro b
  refine ⟨b - a, fun n t r _ _ h => ?_⟩
  have hb := hsum_bd_dep (f := fun i => ∑ k, r k • f i (t k)) hs h
  apply Scale.Bd.congr (hb.mono (by linarith only))
  evt []
  simp only [Finset.smul_sum]
  exact Finset.sum_comm

@[est low] theorem hsum {J : Type*} {s : ℋ (Finset J)} {f : ℋ (J → ℝ → E)}
    (hs : K.Bd a (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ J, Ev (i ∈ s) → K.Plot m (f i)) :
    K.Plot m (fun t => ∑ i ∈ s, f i t) := by
  cases isEmpty_or_nonempty J
  · apply zero.congr
    intros
    evt []
    exact (Finset.sum_eq_zero (fun i => isEmptyElim i)).symm
  · exact hsum_dep hs h

@[est] theorem pcoeff_right {m' : PlotKind} {f : ℋ (ℝ → ℝ → E)}
    (h : ∀ s : ℋ ℝ, K.PlotDom m' s → K.Plot m (fun t => f t s))
    (j : ℋ ℤ) :
    K.Plot m (fun t => K.pcoeff m' (f t) j) := by
  exact hsum (f := fun s t => K.plotWeight m' j s • f t s) K.plotNodes_card
    fun s hs => (const_bd (K.plotWeight_bd _ _ _)).smul (h _ (plotNodes_dom hs))

theorem eval_dep [∀ [Cur], Fintype ι] {F : ℋ (ι → Type*)}
    [∀ [Cur] (i : ι), SeminormedAddCommGroup (F i)]
    [∀ [Cur] (i : ι), NormedSpace ℝ (F i)]
    {f : ℋ (ℝ → ∀ i, F i)} (hf : K.Plot m f) (i : ℋ ι) :
    K.Plot m (fun t => f t i) := by
  exact hf.linear_map (LinearMap.proj i) fun x hx =>
    hx.mono_left (by evt []; exact norm_le_pi_norm x i)

theorem pi_uniform [∀ [Cur], Fintype ι] [∀ [Cur], Nonempty ι] {f : ℋ (ℝ → ι → E)}
    (h : ∀ i : ℋ ι, K.Plot m (fun t => f t i)) : K.Plot m f := by
  apply PowerBall.Plot.normed
  apply PowerBall.plot_of_control (Sat.const True) (fun i t => f t i) (fun i _ => h i)
  intro b
  refine ⟨b, fun n t r _ _ h c hc => ?_⟩
  have hb : Ev (∀ i, ‖∑ k, r k • f (t k) i‖ ≤ K.val ^ c) :=
    Ev.forall_dep.mpr fun i => h i trivial c hc
  evt [hb] with hb
  rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg K.pos.le _)]
  simpa

@[est 10] theorem eval [∀ [Cur], Fintype ι] {f : ℋ (ℝ → ι → E)}
    (hf : K.Plot m f) (i : ℋ ι) : K.Plot m (fun t => f t i) := by
  exact hf.eval_dep i

@[est low] theorem pi {J : Type*} [Fintype J] {F : ℋ (J → Type*)}
    [∀ [Cur] (i : J), SeminormedAddCommGroup (F i)]
    [∀ [Cur] (i : J), NormedSpace ℝ (F i)] {f : ℋ (∀ i, ℝ → F i)}
    (h : ∀ i : J, K.Plot m (f i)) :
    K.Plot m (fun t i => f i t) := by
  classical
  have hp (i : J) : K.Plot m (fun t => (Pi.single i (f i t) : ∀ j, F j)) :=
    (h i).linear_map (LinearMap.single _ _ i) fun x hx => hx.mono_left (by
      evt []
      exact ((Isometry.single i).norm_map_of_map_zero (by simp) x).le)
  apply (sum (f := fun i t => (Pi.single i (f i t) : ∀ j, F j)) Finset.univ
    (fun i _ => hp i)).congr
  intro t _
  evt []
  exact Finset.univ_sum_single (fun i => f i t)

end Scale.Plot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
