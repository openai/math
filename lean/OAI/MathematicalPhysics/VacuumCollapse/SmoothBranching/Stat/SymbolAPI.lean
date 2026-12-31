module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierSupport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOOp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Symbol calculus at packet scales (V.D1)

See `SymbolDefs` for notions of symbol and `SymbolBasic` for their
elementary algebra.

* Smoothness with time parameters. Exact identities with hard cutoffs.
* `HardAPI` deals with quantization with a distant hard truncation
  on both sides; spectral estimates, including composition via the
  symbol `mixed`; and the symbolic Taylor estimates.
* `SymbolAPI`: kernel estimates, operator bounds and absolute estimates
  on packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Micro Filter Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section
open scoped Ultra.Grow
open Set MeasureTheory
open scoped ContDiff

variable {n : ℕ} {I J : Type}

/-! ## Smooth Fourier coefficients -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → V n → ℂ} {p : X}

private theorem eventually_analyze
    (hf : ∀ x ∈ Icc 0 1, ContDiffAt ℝ 0 (Function.uncurry f) (p, x))
    (k : Λ n) :
    (fun u => analyze (f u) k) =ᶠ[𝓝 p]
      fun u => ∫ x in Icc 0 1, osc (-k) x * f u x := by
  have h : ∀ᶠ u in 𝓝 p, ∀ x ∈ Icc 0 1, ContDiffAt ℝ 0 (Function.uncurry f) (u, x) :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      fun x hx => (hf x hx).eventually (by simp)
  filter_upwards [h] with u hu
  refine analyze_eq (ContinuousOn.integrableOn_compact isCompact_Icc fun x hx => ?_) k
  exact ((hu x hx).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem osc_cd {d : ℕ∞ω} {x : V n}
    (hf : ContDiffAt ℝ d (Function.uncurry f) (p, x)) (k : Λ n) :
    ContDiffAt ℝ d (Function.uncurry fun u y => osc k y * f u y) (p, x) :=
  ((contDiff_osc k).comp contDiff_snd).contDiffAt.mul hf

theorem contDiffAt_analyze {d : ℕ∞ω} (hd : d ≠ ω)
    (hf : ∀ x ∈ Icc 0 1, ContDiffAt ℝ d (Function.uncurry f) (p, x))
    (k : Λ n) :
    ContDiffAt ℝ d (fun u => analyze (f u) k) p :=
  (contDiffAt_setIntegral_compact isCompact_Icc
    (fun x hx => osc_cd (hf x hx) (-k)) hd).congr_of_eventuallyEq
    (eventually_analyze (fun x hx => (hf x hx).of_le bot_le) k)

end

theorem hasDerivAt_analyze {f : ℝ → V n → ℂ} {g : V n → ℂ} {t : ℝ}
    (hf : ∀ x ∈ Icc 0 1, ContDiffAt ℝ 1 (Function.uncurry f) (t, x))
    (hg : ContinuousOn g (Icc 0 1))
    (hd : ∀ x ∈ Icc 0 1, HasDerivAt (fun u => f u x) (g x) t)
    (k : Λ n) :
    HasDerivAt (fun u => analyze (f u) k) (analyze g k) t := by
  rw [analyze_eq (hg.integrableOn_compact isCompact_Icc)]
  have h := hasDerivAt_setIntegral_compact (μ := volume)
    (f := fun u x => osc (-k) x * f u x) isCompact_Icc
    (fun x hx => osc_cd (hf x hx) (-k))
  refine (h.congr_of_eventuallyEq
    (eventually_analyze (fun x hx => (hf x hx).of_le bot_le) k)).congr_deriv ?_
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => ((hd x hx).const_mul _).deriv

theorem allJetAt_analyze {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Hy (X → V n → ℂ)} {b : Budget} {A : Hy ℝ} {p : Hy X}
    (hc : ∀ x : Hy (V n), Ev (x ∈ Icc 0 1) →
      ∀ d : ℕ, Ev (ContDiffAt ℝ d (Function.uncurry f) (p, x)))
    (hf : ∀ x : Hy (V n), Ev (x ∈ Icc 0 1) →
      AllJetAt b A (fun u => f u x) p)
    (k : Hy (Λ n)) :
    AllJetAt b A (fun u => analyze (f u) k) p := by
  have he : Ev ((fun u => analyze (f u) k) =ᶠ[𝓝 p]
      fun u => ∫ x in Icc 0 1, osc (-k) x * f u x) := by
    have hc0 : Ev (∀ x ∈ Icc 0 1, ContDiffAt ℝ 0 (Function.uncurry f) (p, x)) :=
      ev_forall.mpr fun x => ev_imp.mpr fun hx => hc x hx 0
    exact hc0.mono fun h => eventually_analyze h _
  intro d
  have hosc (x : Hy (V n)) : AllJetAt b 1 (fun _ : X => osc (-k) x) p :=
    .const (by simp_rw [norm_osc]; exact .refl _)
  have h := JetAt.setIntegral_compact' (μ := volume)
    (f := fun u x => osc (-k) x * f u x)
    (K := Icc 0 1) (.of_forall fun [_] => isCompact_Icc)
    (fun x hx => (hc x hx d).mono fun h => osc_cd h _)
    (fun x hx => ((hosc x).mul (hf x hx)) d)
  exact (h.mono (by ugrow [])).congr he

/-- Spatial Fourier transform of a slice. -/
def sliceHat {n : ℕ} {I : Type} (f : V (n + 1) → I → ℂ) (t : ℝ) : Arr (Λ n × I) :=
  vanalyze (fun x => f (tx t x))

section
open SmoothBranching.Extensions

variable {b : Budget} {p A : Hy ℝ}

theorem Nice.slice_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V (n + 1) → E)}
    (hf : Nice b p A f) (x : Hy (V n)) :
    Nice b p A (fun t => f (tx t x)) := by
  have h := ((hf.comp_clm (txCLE n).toContinuousLinearMap).comp_add_left (0, x)).comp_clm
    (ContinuousLinearMap.inl ℝ ℝ (V n))
  refine h.congr (.of_forall (fun [_] => funext fun t => ?_))
  change f (tx (0+t) (x+0)) = _
  rw [zero_add, add_zero]

theorem Nice.analyze_slice {f : Hy (V (n + 1) → ℂ)}
    (hf : Nice b p A f) (hp : Ev (p ≠ 0)) (k : Hy (Λ n)) :
    Nice b p A (fun t => analyze (fun x => f (tx t x)) k) := by
  intro t
  refine allJetAt_analyze (f := fun v x => f (tx (t + p⁻¹ • v) x))
    ?_ (fun x _ => hf.slice_time x t) _
  intro x _ d
  filter_upwards [hf.cd hp d] with i h
  exact (h.comp ((contDiff_const.add
    (contDiff_const.mul contDiff_fst)).tx contDiff_snd)).contDiffAt

theorem ev_eq_const_finite {α : Type*} [Finite α] (x : Hy α) :
    ∃ y : α, Ev (x = y) := by
  by_contra! h
  have h' : Ev (∀ y, x ≠ y) := eventually_all.mpr fun y => ev_not.mpr (h y)
  exact (ev_const.mp (h'.mono fun h => h x rfl) : False)

variable [Fintype I]

protected theorem Nice.sliceHat {f : Hy (V (n + 1) → I → ℂ)}
    (hf : Nice b p A f) (hp : Ev (p ≠ 0)) (k : Hy (Λ n × I)) :
    Nice b p A (fun t => sliceHat f t k) := by
  obtain ⟨i, hi⟩ := ev_eq_const_finite k.2
  refine ((hf.apply i).analyze_slice hp k.1).congr ?_
  filter_upwards [hi] with _ h
  rw [← h]
  rfl

theorem hasDerivAt_sliceHat {f : V (n + 1) → I → ℂ}
    (hf : ContDiff ℝ 1 f) (t : ℝ) (k : Λ n × I) :
    HasDerivAt (fun s => sliceHat f s k) (sliceHat (pd 0 f) t k) t :=
  hasDerivAt_analyze (t := t) (f := fun s x => f (tx s x) k.2)
    (g := fun x => pd 0 f (tx t x) k.2)
    (fun _ _ => ((contDiff_pi.mp hf k.2).comp (contDiff_fst.tx contDiff_snd)).contDiffAt)
    (((continuous_pi_iff.mp (hf.pd (m := 0) 0 le_rfl).continuous) k.2).comp
      (continuous_const.tx continuous_id)).continuousOn
    (fun x _ => (hasDerivAt_pi (φ' := pd 0 f (tx t x))).mp (hasDerivAt_tx_left
      (hf.differentiable one_ne_zero _)) k.2) k.1

theorem TReg.sliceHat_deriv [Freq] {f : Hy (V (n + 1) → I → ℂ)}
    (hf : TReg f) :
    Ev (∀ t k, HasDerivAt (fun s => sliceHat f s k) (sliceHat (pd 0 f) t k) t) := by
  filter_upwards [hf.cd 1] with i h
  exact hasDerivAt_sliceHat h

end

/-! ## Finite spectral boxes -/

theorem portBox_finite [Finite I] (R : ℝ) :
    (portBox R : Set (Λ n × I)).Finite :=
  ((freqBall n R).finite_toSet.prod (finite_univ (α := I))).subset
    fun _ h => ⟨mem_freqBall.mpr h, trivial⟩

theorem vanalyze_vsynth_finite {v : FSeq n I} (hv : FinSupp v) :
    vanalyze (vsynth v) = v := vanalyze_vsynth (summable_pr hv.summable)

theorem vsynth_box_eq {R : ℝ} {v : FSeq n I}
    (hv : Supported (portBox R) v) (x : V n) (i : I) :
    vsynth v x i = ∑ k ∈ freqBall n R, osc k x * v (k, i) :=
  synth_sum (a := pr i v) _ (fun k hk => hv (k, i) (fun h => hk (mem_freqBall.mpr h))) x

theorem hasDerivAt_vsynth_box [Fintype I] {R t : ℝ} {v : ℝ → FSeq n I}
    {v' : FSeq n I}
    (hv : ∀ s, Supported (portBox R) (v s))
    (hd : ∀ k, HasDerivAt (fun s => v s k) (v' k) t)
    (x : V n) :
    HasDerivAt (fun s => vsynth (v s) x) (vsynth v' x) t := by
  have hv' : Supported (portBox R) v' := fun k hk =>
    (hd k).unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
      (.of_forall fun s => hv s k hk))
  apply hasDerivAt_pi.mpr
  intro i
  simp only [vsynth_box_eq (hv _), vsynth_box_eq hv']
  exact HasDerivAt.fun_sum (fun _ _ => (hd _).const_mul _)

theorem box_sandwich (T : Set J) (S : Set I) (A : Op I J) :
    Box S T (sandwich (projOp T) (projOp S) A) :=
  ⟨inSupp_projOp.comp (projOp T ∘ₗ A), outSupp_projOp.comp (A ∘ₗ projOp S)⟩

theorem mat_sandwich {T : Set J} {S : Set I} (A : Op I J)
    {j : J} {i : I} (hj : j ∈ T) (hi : i ∈ S) :
    mat (sandwich (projOp T) (projOp S) A) j i = mat A j i := by
  change projOp T (A (projOp S (unit i))) j = _
  rw [projOp_mem _ hj, (supported_unit hi).proj]
  rfl

theorem hard_eq (R : ℝ) : (hard R : FOp n I I) = projOp (portBox R) := by rw [hard]

theorem realize_apply (T : FOp n I J) (f : V n → I → ℂ) :
    realize T f = vsynth (T (vanalyze f)) := by rw [realize]; rfl

theorem vanalyze_realize {T : FOp n I J} {S : Set (Λ n × J)}
    (hT : OutSupp S T) (hS : S.Finite) (f : V n → I → ℂ) :
    vanalyze (realize T f) = T (vanalyze f) := by
  rw [realize_apply]
  exact vanalyze_vsynth_finite ((hT.write _).finSupp hS)

section

variable [Fintype I]

theorem op_eq (R θ : ℝ) (a : MSym n I J) :
    op R θ a = sandwich (projOp (portBox R)) (projOp (portBox R)) (qt θ a) := by
  simp only [op, hard_eq, LinearMap.comp_apply]

theorem box_op (R θ : ℝ) (a : MSym n I J) :
    Box (portBox R) (portBox R) (op R θ a) := by
  rw [op_eq]
  exact box_sandwich ..

theorem boxed_op [Finite J] (R θ : ℝ) (a : MSym n I J) :
    Boxed (op R θ a) :=
  (box_op ..).boxed (portBox_finite _) (portBox_finite _)

theorem mat_op_eq {R : ℝ} (θ : ℝ) (a : MSym n I J)
    {k : Λ n × J} {l : Λ n × I} (hk : k ∈ portBox R) (hl : l ∈ portBox R) :
    mat (op R θ a) k l = mat (qt θ a) k l := by
  rw [op_eq]
  exact mat_sandwich _ hk hl

theorem mat_op {R : ℝ} (θ : ℝ) (a : MSym n I J)
    {k l : Λ n} (hk : ‖freq k‖ ≤ R) (hl : ‖freq l‖ ≤ R) (j : J) (i : I) :
    mat (op R θ a) (k, j) (l, i) =
      xhat a (k-l) (qtCenter θ k l) j i := by
  rw [mat_op_eq, mat_qt]
  · exact hk
  · exact hl

theorem adj_op [Fintype J] (R θ : ℝ) (a : MSym n I J) :
    adj (op R θ a) = op R (1-θ) (fun z => (a z)ᴴ) := by
  refine (box_op ..).adjoint.ext (box_op ..) (portBox_finite _) fun k hk l hl => ?_
  rw [mat_adj, mat_op_eq _ _ hl hk, mat_op_eq _ _ hk hl, ← mat_adjoint_qt, mat_adj]

theorem adj_op_half [Fintype J] (R : ℝ) (a : MSym n I J) :
    adj (op R (1/2) a) = op R (1/2) (fun z => (a z)ᴴ) := by
  rw [adj_op, show (1:ℝ)-1/2=1/2 by norm_num]

theorem act_eq (R θ : ℝ) (a : MSym n I J) :
    act R θ a = realize (op R θ a) := by rw [act]; rfl

theorem act_apply (R θ : ℝ) (a : MSym n I J) (f : V n → I → ℂ) :
    act R θ a f = vsynth (op R θ a (vanalyze f)) := by
  rw [act_eq, realize_apply]

theorem vanalyze_act [Finite J] (R θ : ℝ) (a : MSym n I J) (f : V n → I → ℂ) :
    vanalyze (act R θ a f) = op R θ a (vanalyze f) := by
  rw [act_eq]
  exact vanalyze_realize (box_op ..).out (portBox_finite _) f

end

/-! ## Evolution of a family of symbols -/

section
open Micro.Extensions

variable [Fintype I] [Fintype J]

private def AtCenters (d : ℕ) (R θ : ℝ) (a : ℝ → MSym n I J) (t : ℝ) : Prop :=
  ∀ (k l : Λ n), ‖freq k‖ ≤ R → ‖freq l‖ ≤ R →
    ∀ x : V n, ContDiffAt ℝ d (Function.uncurry a) (t, x, qtCenter θ k l)

variable {R θ t : ℝ} {a : ℝ → MSym n I J}

private theorem AtCenters.cd {d : ℕ} (ha : AtCenters d R θ a t)
    (k : Λ n × J) (l : Λ n × I) :
    ContDiffAt ℝ d (fun s => mat (op R θ (a s)) k l) t := by
  by_cases hk : k ∈ portBox R; swap
  · simp only [(box_op ..).out.mat_eq_zero hk]
    exact contDiffAt_const
  by_cases hl : l ∈ portBox R; swap
  · simp only [(box_op ..).inp.mat_eq_zero _ hl]
    exact contDiffAt_const
  obtain ⟨k, j⟩ := k
  obtain ⟨l, i⟩ := l
  simp only [mat_op_eq _ _ hk hl, mat_qt, xhat_entry]
  exact contDiffAt_analyze (f := fun s x => a s (x, qtCenter θ k l) j i) (by simp)
    (fun x _ => ((ha k l hk hl x).cmat_entry j i).comp (t, x)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))) _

private theorem AtCenters.deriv (ha : AtCenters 1 R θ a t)
    (hb : AtCenters 0 R θ (hTime a) t)
    (k : Λ n × J) (l : Λ n × I) :
    HasDerivAt (fun s => mat (op R θ (a s)) k l)
      (mat (op R θ (hTime a t)) k l) t := by
  by_cases hk : k ∈ portBox R; swap
  · simp only [(box_op ..).out.mat_eq_zero hk]
    exact hasDerivAt_const _ _
  by_cases hl : l ∈ portBox R; swap
  · simp only [(box_op ..).inp.mat_eq_zero _ hl]
    exact hasDerivAt_const _ _
  obtain ⟨k, j⟩ := k
  obtain ⟨l, i⟩ := l
  simp only [mat_op_eq _ _ hk hl, mat_qt, xhat_entry]
  refine hasDerivAt_analyze (f := fun s x => a s (x, qtCenter θ k l) j i)
    (fun x _ => ((ha k l hk hl x).cmat_entry j i).comp (t, x)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)))
    (fun x _ => (((hb k l hk hl x).cmat_entry j i).continuousAt.comp
      (f := fun x : V n => (t, x, qtCenter θ k l))
      (continuousAt_const.prodMk
        (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt)
    ?_ _
  intro x _
  have h : ContDiffAt ℝ 1 (fun s => a s (x, qtCenter θ k l)) t :=
    (ha k l hk hl x).comp t (contDiffAt_id.prodMk contDiffAt_const)
  exact (h.differentiableAt one_ne_zero).hasDerivAt.cmat_entry j i

end

theorem qtCenter_bound {k l : Hy (Λ n)} {R : Hy ℝ} (θ : ℝ)
    (hk : Ev (‖freq k‖ ≤ R)) (hl : Ev (‖freq l‖ ≤ R)) :
    ‖qtCenter θ k l‖ ≲ R := by
  refine ⟨1 + 2 * ‖θ‖, by positivity, ?_⟩
  filter_upwards [hk, hl] with _ hk hl
  rw [abs_norm, abs_of_nonneg ((norm_nonneg _).trans hk), qtCenter, freq_sub]
  calc
    _ ≤ _ := norm_add_le ..
    _ ≤ R + ‖θ‖ * (R + R) := add_le_add hl ((norm_smul_le ..).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add hk hl)) (norm_nonneg _)))
    _ = _ := by ring

section

variable [Fintype I] [Fintype J] [Freq]
  {q t : Hy ℝ} {a : Hy (ℝ → MSym n I J)}

private theorem TSymReg.atCenters
    (ha : TSymReg q a t) (hq : Scale q) (θ : ℝ) (d : ℕ) :
    Ev (AtCenters d capFreq θ a t) := by
  refine ev_forall.mpr fun k => ev_forall.mpr fun l => ev_imp.mpr fun hk => ev_imp.mpr fun hl =>
    ev_forall.mpr fun x => ?_
  obtain ⟨A, -, h⟩ := ha.reg
  exact (h x _ (qtCenter_bound θ hk hl)).cd hq.tame.nz (.of_forall one_ne_zero) hq.tame.nz d

theorem TSymReg.mat_op_cd
    (ha : TSymReg q a t) (hq : Scale q) (θ : ℝ) (d : ℕ) :
    Ev (∀ k l, ContDiffAt ℝ d (fun s => mat (op capFreq θ (a s)) k l) t) := by
  filter_upwards [ha.atCenters hq θ d] with _ h
  exact h.cd

theorem TSymReg.mat_op_deriv
    (ha : TSymReg q a t) (hq : Scale q) (θ : ℝ) :
    Ev (∀ k l, HasDerivAt (fun s => mat (op capFreq θ (a s)) k l)
      (mat (op capFreq θ (Micro.hTime a t)) k l) t) := by
  filter_upwards [ha.atCenters hq θ 1, (ha.hTime hq).atCenters hq θ 0] with _ h h'
  exact h.deriv h'

end

theorem hasDerivAt_operator {S : Set I} {A : ℝ → Op I J} {A' : Op I J}
    {f : ℝ → Arr I} {f' : Arr I} {t : ℝ}
    (hs : S.Finite) (ha : ∀ s, InSupp S (A s)) (ha' : InSupp S A')
    (hd : ∀ j i, HasDerivAt (fun s => mat (A s) j i) (mat A' j i) t)
    (hf : ∀ i, HasDerivAt (fun s => f s i) (f' i) t)
    (j : J) :
    HasDerivAt (fun s => A s (f s) j) (A' (f t) j + A t f' j) t := by
  let := hs.fintype
  simp only [(ha _).apply_eq_sum, ha'.apply_eq_sum, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun _ _ => (hd _ _).mul (hf _))

theorem TSymReg.act_deriv [Fintype I] [Fintype J] [Freq]
    {q t : Hy ℝ} {a : Hy (ℝ → MSym n I J)}
    {f : Hy (V (n + 1) → I → ℂ)}
    (ha : TSymReg q a t) (hq : Scale q) (θ : ℝ) (hf : TReg f) :
    Ev (∀ x, HasDerivAt
      (fun s => act capFreq θ (a s) (fun y => f (tx s y)) x)
      (act capFreq θ (Micro.hTime a t) (fun y => f (tx t y)) x +
        act capFreq θ (a t) (fun y => pd 0 f (tx t y)) x) t) := by
  filter_upwards [ha.mat_op_deriv hq θ, hf.sliceHat_deriv] with _ hd hf x
  simp only [act_apply]
  rw [← Pi.add_apply, ← map_add]
  refine hasDerivAt_vsynth_box (R := capFreq)
    (fun _ => (box_op ..).out.write _) ?_ x
  exact hasDerivAt_operator (portBox_finite _)
    (fun _ => (box_op ..).inp) (box_op ..).inp hd (hf t)

end

/-! ## Exact rules: multipliers and reflection -/

section
variable {n : ℕ} {I J : Type}
open scoped ComplexConjugate

theorem vflipConj_box (R : ℝ) (v : FSeq n I) :
    vflipConj (projOp (portBox R) v) = projOp (portBox R) (vflipConj v) := by
  classical
  funext ⟨k, i⟩
  by_cases h : ‖freq k‖ ≤ R <;> simp [h, vflipConj_apply, projOp_apply, portBox]

variable [Fintype I]

theorem vflipConj_op (R θ : ℝ) (a : MSym n I J) (v : FSeq n I) :
    vflipConj (op R θ a v) =
      op R θ (fun z => (a (z.1, -z.2)).map conj) (vflipConj v) := by
  rw [op_eq, op_eq]
  change vflipConj (projOp _ (qt θ a (projOp _ v))) = _
  rw [vflipConj_box, vflipConj_qt, vflipConj_box]
  rfl

theorem act_star (R θ : ℝ) (a : MSym n I J) (f : V n → I → ℂ) :
    star (act R θ a f) = act R θ (fun z => (a (z.1, -z.2)).map conj) (star f) := by
  rw [act_apply, act_apply, ← vsynth_vflipConj, vflipConj_op, vflipConj_vanalyze]

theorem op_one [DecidableEq I] (R θ : ℝ) :
    op R θ (1 : MSym n I I) = hard R := by
  rw [op_eq, qt_one, hard_eq]
  exact LinearMap.ext fun v => projOp_idem _ v

theorem op_diag [DecidableEq I] (R θ : ℝ) (a : V n → ℂ) :
    op R θ (fun z => a z.2 • (1 : Matrix I I ℂ)) =
      diagOp (fun p => if ‖freq p.1‖ ≤ R then a (freq p.1) else 0) := by
  classical
  rw [op_eq, qt_diag]
  refine LinearMap.ext fun v => funext fun p => ?_
  change projOp (portBox R) (diagOp (fun k => a (freq k.1)) (projOp (portBox R) v)) p = _
  by_cases h : ‖freq p.1‖ ≤ R <;> simp [projOp_apply, diagOp_apply, portBox, h]

theorem op_diag_of_supported [DecidableEq I] {R : ℝ} (θ : ℝ) {a : V n → ℂ}
    (ha : ∀ ξ, a ξ ≠ 0 → ‖ξ‖ ≤ R) :
    op R θ (fun z => a z.2 • (1 : Matrix I I ℂ)) = diagOp (fun p => a (freq p.1)) := by
  rw [op_diag]
  exact congrArg _ (funext fun _ => by
    split
    · rfl
    · exact (not_ne_iff.mp (mt (ha _) ‹_›)).symm)

omit [Fintype I] in
theorem vecAt_proj_box (R : ℝ) (v : FSeq n I) (k : Λ n) :
    vecAt k (projOp (portBox R) v) = if ‖freq k‖ ≤ R then vecAt k v else 0 := by
  classical
  funext i
  change projOp (portBox R) v (k, i) = _
  rw [projOp_apply]
  change (if ‖freq k‖ ≤ R then v _ else 0) = _
  split <;> rfl

theorem op_freq (R θ : ℝ) (a : V n → Matrix J I ℂ) :
    op R θ (fun z => a z.2) =
      mmulOp (fun k => if ‖freq k‖ ≤ R then a (freq k) else 0) := by
  rw [op_eq, qt_freq]
  refine LinearMap.ext fun v => vecAt_ext fun k => ?_
  change vecAt k (projOp _ (mmulOp _ (projOp _ v))) = _
  rw [vecAt_proj_box, vecAt_mmulOp, vecAt_mmulOp, vecAt_proj_box]
  split
  · rfl
  · rw [Matrix.zero_mulVec]

variable {b : Budget} {p q A : Hy ℝ} {x ξ : Hy (V n)}

omit [Fintype I] in
theorem GoodAt.reflect_freq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (PS n → E)} (ha : GoodAt b p q A a x (-ξ)) :
    GoodAt b p q A (fun z => a (z.1, -z.2)) x ξ := by
  have hi : AllJetAt b 1 (fun z : PS n => z) 0 := .id (.const _)
  have hi' : AllJetAt b 1 (fun z : PS n => (z.1, -z.2)) 0 :=
    hi.fst.prodMk hi.snd.neg
  have h := hi'.comp_left (g := fun z => a (x + q⁻¹ • z.1, -ξ + p • z.2)) (by
    simp only [Prod.fst_zero, Prod.snd_zero, neg_zero]
    exact ha)
  simpa only [GoodAt, neg_add, smul_neg] using h

variable [Fintype J] {a : Hy (MSym n I J)}

theorem GoodAt.reflect_conj (ha : GoodAt b p q A a x (-ξ)) :
    GoodAt b p q A (fun z => (a (z.1, -z.2)).map conj) x ξ :=
  .matrix fun j i => (ha.reflect_freq.entry j i).map Complex.conjCLE.toContinuousLinearMap

variable [Freq]

theorem SymReg.reflect_conj (ha : SymReg q a) :
    SymReg q (fun z => (a (z.1, -z.2)).map conj) := by
  obtain ⟨hp, A, hA, h⟩ := ha
  exact ⟨hp.mono (fun h ξ x k => congrArg (fun M => Matrix.map M conj) (h (-ξ) x k)),
    A, hA, fun x ξ hξ => (h x (-ξ) (by simpa only [norm_neg])).reflect_conj⟩

theorem Band.reflect_conj (ha : Band p q A a) :
    Band p q A (fun z => (a (z.1, -z.2)).map conj) :=
  ⟨ha.reg.reflect_conj, fun x ξ h => (ha.good x (-ξ) (by simpa only [norm_neg])).reflect_conj⟩

end

local notation "K" => capFreq

/-! ## Composing symbols -/

section
variable {n : ℕ} {I J L : Type}

def mixedAt [Fintype J] (R : ℝ) (σ : Mix) (h : ℝ)
    (a : MSym n J L) (g : MSym n I J) (z : PS n) : Matrix L I ℂ :=
  ∑ α ∈ freqBall n (2 * R), ∑ β ∈ freqBall n (2 * R),
    osc (α + β) z.1 • mixEntry σ α β z.2 h a g

/-- Bilinear symbol. In particular,
`mixed K (.comp r t h) a g` in quantization `h` represents
the composition with quantizations `r, t` (away from the far cutoff). -/
def mixed [Fintype J] (R : ℝ) (σ : Mix)
    (a : MSym n J L) (g : MSym n I J) : MSym n I L :=
  mixedAt R σ 1 a g

/-- Convert quantization parameter `s` to `s + θ`. -/
def reorder [Fintype I] [DecidableEq I] (R θ : ℝ) (a : MSym n I J) : MSym n I J :=
  mixed R ⟨-θ, 0, 0, 0⟩ a (fun _ => 1)

variable [Fintype I] [Fintype J] [Fintype L]

def mixTaylor (σ : Mix) (m : ℕ) (a : MSym n J L) (g : MSym n I J) : MSym n I L :=
  ∑ j ∈ Finset.range m, mixTerm σ j a g

def mixError (R : ℝ) (σ : Mix) (m : ℕ) (a : MSym n J L) (g : MSym n I J) : MSym n I L :=
  mixed R σ a g - mixTaylor σ m a g

attribute [irreducible] mixed

end

/-! ## Scale hypotheses -/

section
variable [Freq] {n : ℕ}

/-- Scale separation in symbol classes. -/
structure Gap (p q : Hy ℝ) : Prop where
  freq : Scale p
  slow : Scale q
  gap : q ≺ₛ p

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A frequency-localized hypothesis with time derivatives. -/
def TBandNear (p q A : Hy ℝ) (a : Hy (ℝ → PS n → E)) (t : Hy ℝ) (ξ : Hy (V n)) : Prop :=
  ∀ x η : Hy (V n), ‖η - ξ‖ ≺ₛ p → TGoodAt subpow q p q A a t x η

/-- Little-o below the cutoff, with power to spare. -/
structure Safe (f : Hy (V n → E)) : Prop where
  reg : TReg f
  spect ⦃k : Hy (Λ n)⦄ : Spect f k → ‖freq k‖ ≺ₛ K

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Input-compatible with a symbol estimate: only require the estimate
near active frequencies. Cf. the Low and Concentrated cases below. -/
structure BandOn (p q A : Hy ℝ) (a : Hy (PS n → E)) (f : Hy (V n → F)) : Prop where
  safe : Safe f
  active ⦃k : Hy (Λ n)⦄ ⦃x ξ : Hy (V n)⦄ :
    Spect f k → ‖ξ - freq k‖ ≺ₛ p → ¬ Tiny ‖a (x, ξ)‖ →
      ‖freq k‖ ≲ₛ p ∧ BandNear p q A a (freq k)

end

/-! ## Left symbols for sharper bounds -/

section
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Full bounds and exact support in a ball.
For left quantization this gives estimates even with no separation of `q` and `p`.
-/
structure BallSym (b : Budget) (p q A : Hy ℝ) (a : Hy (PS n → E)) : Prop where
  per : Ev (∀ ξ, TPer (fun x => a (x, ξ)))
  good (x ξ : Hy (V n)) : GoodAt b p q A a x ξ
  supp ⦃x ξ : Hy (V n)⦄ : Ev (a (x, ξ) ≠ 0) → ‖ξ‖ ≲[b] p

theorem atom_tper {I J : Type} {a : MSym n I J}
    (ha : ∀ ξ, TPer (fun x => a (x, ξ))) (D : ℝ) (k : Λ n) :
    TPer (atom D a k) := by
  intro x l
  have ha' (ξ) : a (x + grid l, ξ) = a (x, ξ) := ha ξ x l
  simp only [atom, ha']

/-- A cost envelope for Fourier atoms. -/
def atomWeight (p R L : ℝ) (d : ℕ) (k : Λ n) : ℝ :=
  (R / L) ^ n / (1 + ‖freq k‖ * (p / L)) ^ d

end

/-! ## Hard quantization -/

/-- Negligible operator norm. -/
abbrev DustOp [Freq] {I J : Hy Type} (T : Family (Op I J)) : Prop :=
  RBd poly.Little 1 1 T 1

class HardAPI : Prop where
  /- Frequency control -/

  op_crude [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {a : Hy (MSym n I J)} (ha : SymReg q a) (hq : Scale q) (θ : ℝ) :
    OBd poly 1 1 (op K θ a) 1

  mat_visible [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {a : Hy (MSym n I J)}
      (ha : SymReg q a) (hq : Scale q) (θ : ℝ)
      {k l : Hy (Λ n)} {j : J} {i : I}
      (h : ¬ Tiny ‖mat (op K θ a) (k, j) (l, i)‖) :
    ‖freq k - freq l‖ ≲ₛ q ∧
    ∃ x : Hy (V n), ¬ Tiny ‖a (x, qtCenter θ k l)‖

  act_reg [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}
      (ha : SymReg q a) (hq : Scale q) (θ : ℝ) (hf : TReg f) :
    TReg (act K θ a f)

  act_spect [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}
      (ha : SymReg q a) (hq : Scale q) (θ : ℝ) (hf : TReg f)
      {k : Hy (Λ n)} (h : Spect (act K θ a f) k) :
    ∃ l : Hy (Λ n), Spect f l ∧ ‖freq k - freq l‖ ≲ₛ q ∧
      Ev (‖freq k‖ ≤ K ∧ ‖freq l‖ ≤ K) ∧ ∃ x : Hy (V n),
        (¬ Tiny ‖a (x, qtCenter θ k l)‖) ∨ (¬ Tiny ‖a (x, -qtCenter θ k l)‖)

  /- Basic identities -/

  act_left_mode [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {a : Hy (MSym n I J)} {k : Hy (Λ n)} {v : Hy (I → ℂ)}
      (ha : SymReg q a) (hq : Scale q)
      (hk : ‖freq k‖ ≺ₛ K) (hv : ‖v‖ ≲[poly] 1) :
    act K 0 a (fun x => osc k x • v) ≋
      fun x => osc k x • (a (x, freq k) *ᵥ v)

  act_right_coeff [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)} {k : Hy (Λ n)}
      (ha : SymReg q a) (hq : Scale q) (hf : Safe f)
      (hk : Ev (‖freq k‖ ≤ K)) (j : J) :
    Tiny ‖vanalyze (act K 1 a f) (k, j) -
           vanalyze (fun x => a (x, freq k) *ᵥ f x) (k, j)‖

  act_position [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {m : Hy (V n → Matrix J I ℂ)} {f : Hy (V n → I → ℂ)}
      (hm : Low q m) (hq : Scale q) (θ : ℝ) (hf : Safe f) :
    act K θ (fun z => m z.1) f ≋ fun x => m x *ᵥ f x

  pos_act_left [Freq] {n : ℕ} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      {q : Hy ℝ} {m : Hy (V n → Matrix L J ℂ)}
      {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}
      (hm : Low q m) (ha : SymReg q a) (hq : Scale q) (hf : Safe f) :
    (fun x => m x *ᵥ act K 0 a f x) ≋ act K 0 (fun z => m z.1 * a z) f

  act_diff [Freq] {n : ℕ} {I : Type} [Fintype I]
      [DecidableEq I] {f : Hy (V n → I → ℂ)}
      (θ : ℝ) (hf : Safe f) (d : Fin n) :
    act K θ (fun z => (Complex.I * z.2 d) • 1) f ≋ pd d f

  pd_act [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}
      (ha : SymReg q a) (hq : Scale q) (θ : ℝ) (hf : TReg f) (d : Fin n) :
    Ev (pd d (act K θ a f) = act K θ (px d a) f + act K θ a (pd d f))

  act_left_pd [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      (a : Hy (MSym n I J)) {f : Hy (V n → I → ℂ)}
      (hf : TReg f) (d : Fin n) :
    Ev (act K 0 a (pd d f) = act K 0 (fun z => (Complex.I * z.2 d) • a z) f)

  low_vsynth [Freq] {n : ℕ} {I : Type} [Fintype I]
      {p A : Hy ℝ} {v : Hy (ℝ → FSeq n I)}
      (hp : Scale p) (hA : Tame A)
      (hper : Ev (Function.Periodic v 1))
      (hs : Ev (∀ t, Supported (portBox K) (v t)))
      (hn : ∀ k : Hy (Λ n × I), Nice subpow p A (fun t => v t k))
      (hl : ∀ (k : Hy (Λ n × I)) (t : Hy ℝ), ¬ Tiny ‖v t k‖ → ‖freq k.1‖ ≲ₛ p) :
    Low p (fun y : V (n + 1) => vsynth (v (y 0)) (sp y))

  /- Passing a time family of symbols to spacetime -/

  act_joint_reg [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {a : Hy (ℝ → MSym n I J)} {f : Hy (V (n + 1) → I → ℂ)}
      (ha : SymReg q (asJoint a)) (hq : Scale q) (θ : ℝ) (hf : TReg f) :
    TReg (fun y => act K θ (a (y 0)) (fun x => f (tx (y 0) x)) (sp y))

  act_joint [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {a : Hy (ℝ → MSym n I J)} {f : Hy (V (n + 1) → I → ℂ)}
      (ha : SymReg q (asJoint a)) (hq : Scale q) (θ : ℝ) (hf : Safe f) :
    act K θ (asJoint a) f ≋
      fun y => act K θ (a (y 0)) (fun x => f (tx (y 0) x)) (sp y)

  /- Changing quantization -/

  op_reorder {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      [DecidableEq I] (R s t : ℝ) (a : MSym n I J) :
    op R t (reorder R (t - s) a) = op R s a

  /- Composition -/

  act_comp [Freq] {n : ℕ} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      {q : Hy ℝ} {a : Hy (MSym n J L)} {g : Hy (MSym n I J)}
      {f : Hy (V n → I → ℂ)}
      (ha : SymReg q a) (hg : SymReg q g) (hq : Scale q)
      (r t h : ℝ) (hf : Safe f) :
    act K r a (act K t g f) ≋ act K h (mixed K (.comp r t h) a g) f

  /- Taylor bounds (time families) -/

  tmixed_reg [Freq] {n : ℕ} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      {q t : Hy ℝ} {a : Hy (ℝ → MSym n J L)} {g : Hy (ℝ → MSym n I J)}
      (ha : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TSymReg q a s)
      (hg : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TSymReg q g s)
      (hq : Scale q) (σ : Mix) :
    TSymReg q (fun s => mixed K σ (a s) (g s)) t

  taylor_near [Freq] {n : ℕ} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      {p q t A B : Hy ℝ} {a : Hy (ℝ → MSym n J L)} {g : Hy (ℝ → MSym n I J)}
      {ξ : Hy (V n)}
      (ha : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TSymReg q a s)
      (hg : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TSymReg q g s)
      (hp : Gap p q) (hA : Tame A) (hB : Tame B) (hξ : ‖ξ‖ ≲ K)
      (ha' : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TBandNear p q A a s ξ)
      (hg' : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TBandNear p q B g s ξ)
      (σ : Mix) (m : ℕ) :
    TBandNear p q (A * B * (q / p) ^ m)
      (fun s => mixError K σ m (a s) (g s)) t ξ

  /- Concentration -/

  mixed_concentrated [Freq] {n : ℕ} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      {p q : Hy ℝ} {a : Hy (MSym n J L)} {g : Hy (MSym n I J)}
      (ha : SymReg q a) (hg : SymReg q g) (hp : Gap p q)
      (hc : Concentrated p a ∨ Concentrated p g) (σ : Mix) :
    Concentrated p (mixed K σ a g)

  mixTerm_concentrated [Freq] {n : ℕ} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      {p q : Hy ℝ} {a : Hy (MSym n J L)} {g : Hy (MSym n I J)}
      (ha : SymReg q a) (hg : SymReg q g) (hp : Gap p q)
      (hc : Concentrated p a ∨ Concentrated p g) (σ : Mix) (m : ℕ) :
    Concentrated p (mixTerm σ m a g)

  dustOp_of_mat [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {T : Hy (FOp n I J)}
      (hT : Ev (Box (portBox K) (portBox K) T))
      (h : ∀ (k : Hy (Λ n × J)) (l : Hy (Λ n × I)), Tiny ‖mat T k l‖) :
    DustOp T

  op_dust [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {q : Hy ℝ} {a : Hy (MSym n I J)}
      (ha : SymReg q a) (hq : Scale q) (θ : ℝ)
      (h : ∀ x ξ : Hy (V n), ‖ξ‖ ≲ K → Tiny ‖a (x, ξ)‖) :
    DustOp (op K θ a)

  op_comp_dust [Freq] {n : ℕ} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      {p q : Hy ℝ} {a : Hy (MSym n J L)} {g : Hy (MSym n I J)}
      (ha : SymReg q a) (hg : SymReg q g) (hp : Gap p q)
      (hc : Concentrated p a ∨ Concentrated p g) (r t h : ℝ) :
    DustOp ((op K r a ∘ₗ op K t g) - op K h (mixed K (.comp r t h) a g))

/-! ## Estimates at packet scale -/

class SymbolAPI : Prop where
  /- Fourier atoms. No reliance on hard truncation. -/

  atom_nice {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {p q A R D : Hy ℝ} {a : Hy (MSym n I J)}
      (ha : ∀ x ξ : Hy (V n), GoodAt b p q A a x ξ)
      (hs : Ev (∀ x ξ, a (x, ξ) ≠ 0 → ‖ξ‖ ≤ R))
      (hr : Ev (0 < p ∧ p ≤ R ∧ 4 * R ≤ D)) (hq : Ev (q ≠ 0))
      (d : ℕ) (k : Hy (Λ n)) :
    Nice b q (atomWeight p R D d k * A) (atom D a k)

  sum_atomWeight {n : ℕ}
      {p R D : Hy ℝ} (hr : Ev (0 < p ∧ p ≤ R ∧ 4 * R ≤ D)) (S : Hy (Finset (Λ n))) :
    ∑ k ∈ S, atomWeight p R D (n + 1) k ≲ (R / p) ^ n

  atom_expand [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {p q A R D P : Hy ℝ} {a : Hy (MSym n I J)}
      (ha : ∀ x ξ : Hy (V n), GoodAt subpow p q A a x ξ)
      (hs : Ev (∀ x ξ, a (x, ξ) ≠ 0 → ‖ξ‖ ≤ R))
      (hr : Ev (0 < p ∧ p ≤ R ∧ 4 * R ≤ D ∧ 0 < P))
      (hp : Tame p) (hq : Ev (q ≠ 0)) (hR : Tame R) (hA : Tame A)
      (hP : D / p ≺ₛ P)
      {ξ : Hy (V n)} (hξ : Ev (‖ξ‖ ≤ D / 2)) (x : Hy (V n)) :
    Tiny ‖a (x, ξ) - ∑ k ∈ freqBall n P, osc k (D⁻¹ • ξ) • atom D a k x‖

  act_left_expand [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {p q A R D P : Hy ℝ} {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}
      (ha : ∀ x ξ : Hy (V n), GoodAt subpow p q A a x ξ)
      (hper : Ev (∀ ξ, TPer (fun x => a (x, ξ))))
      (hs : Ev (∀ x ξ, a (x, ξ) ≠ 0 → ‖ξ‖ ≤ R))
      (hr : Ev (0 < p ∧ p ≤ R ∧ 4 * R ≤ D ∧ 0 < P))
      (hp : Scale p) (hq : Scale q) (hR : Tame R) (hA : Tame A)
      (hP : D / p ≺ₛ P) (hf : TReg f) (hcut : R ≺ₛ K ∨ Safe f)
      (hd : ∀ k : Hy (Λ n), Spect f k → Ev (‖freq k‖ ≤ D / 2)) :
    act K 0 a f ≋ fun x => ∑ k ∈ freqBall n P, atom D a k x *ᵥ f (x + D⁻¹ • freq k)

  act_left_expand_short [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {p q A R D : Hy ℝ} {a : Hy (MSym n I J)}
      (ha : ∀ x ξ : Hy (V n), GoodAt subpow p q A a x ξ)
      (hper : Ev (∀ ξ, TPer (fun x => a (x, ξ))))
      (hs : Ev (∀ x ξ, a (x, ξ) ≠ 0 → ‖ξ‖ ≤ R))
      (hr : Ev (0 < p ∧ p ≤ R ∧ 4 * R ≤ D))
      (hp : Scale p) (hq : Scale q) (hR : Tame R) (hA : Tame A) :
    ∃ P : Hy ℝ, Ev (0 < P) ∧ P ≐ₛ D / p ∧
      ∀ f : Hy (V n → I → ℂ),
        TReg f → (R ≺ₛ K ∨ Safe f) →
        (∀ k : Hy (Λ n), Spect f k → Ev (‖freq k‖ ≤ D / 2)) →
        act K 0 a f ≋ fun x => ∑ k ∈ freqBall n P, atom D a k x *ᵥ f (x + D⁻¹ • freq k)

  atom_sum_reg [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {p q A R D : Hy ℝ} {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}
      (ha : ∀ x ξ : Hy (V n), GoodAt subpow p q A a x ξ)
      (hper : Ev (∀ ξ, TPer (fun x => a (x, ξ))))
      (hs : Ev (∀ x ξ, a (x, ξ) ≠ 0 → ‖ξ‖ ≤ R))
      (hr : Ev (0 < p ∧ p ≤ R ∧ 4 * R ≤ D))
      (hp : Scale p) (hq : Scale q) (hR : Tame R) (hA : Tame A)
      (hf : TReg f) (s : Hy (Finset (Λ n))) :
    TReg (fun x => ∑ k ∈ s, atom D a k x *ᵥ f (x + D⁻¹ • freq k))

  /- Left symbols, sharp budgets -/

  left_op [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {p q A : Hy ℝ} {a : Hy (MSym n I J)}
      (ha : BallSym b p q A a)
      (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow) :
    OBd b 1 1 (op K 0 a) A

  left_peak [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {p q A : Hy ℝ} {a : Hy (MSym n I J)}
      (ha : BallSym b p q A a)
      (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow) :
    PeakBd b (op K 0 a) A

  left_point [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {p q A B : Hy ℝ} {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}
      (ha : BallSym b p q A a)
      (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow)
      (hf : TReg f) (hB : Tame B) {x : Hy (V n)}
      (hv : ∀ y : Hy (V n), ‖y - x‖ * p ≲ₛ 1 → ‖f y‖ ≲[b] B) :
    ‖act K 0 a f x‖ ≲[b] A * B

  left_slice [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {X : Hy Type} [Testable X] {t : Tariff b X}
      {p q A B : Hy ℝ} {a : Hy (MSym (n + 1) I J)}
      {f : Family (X → V (n + 1) → I → ℂ)}
      (ha : BallSym b p q A a)
      (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow)
      (hf : ∀ i : Family X, TReg (f i))
      (hB : Tame B) (h : t.SliceCost f B) :
    t.SliceCost (fun i => act K 0 a (f i)) (A * B)

  /- Estimates on packets -/

  act_point [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {p q A B : Hy ℝ} {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}
      (ha : SymReg q a) (hp : Gap p q) (hA : Tame A)
      (hf : BandOn p q A a f) (θ : ℝ)
      (hB : Tame B) {x : Hy (V n)}
      (hv : ∀ y : Hy (V n), ‖y - x‖ * p ≲ₛ 1 → ‖f y‖ ≲ₛ B) :
    ‖act K θ a f x‖ ≲ₛ A * B

  act_field [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {X : Hy Type} [Testable X] {t : Tariff subpow X}
      {p q A B : Hy ℝ} {a : Hy (MSym n I J)}
      {f : Family (X → V n → I → ℂ)}
      (ha : SymReg q a) (hp : Gap p q) (hA : Tame A)
      (hf : ∀ i : Family X, BandOn p q A a (f i)) (θ : ℝ)
      (hB : Tame B) (h : t.FieldCost f B) :
    t.FieldCost (fun i => act K θ a (f i)) (A * B)

  act_slice [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {X : Hy Type} [Testable X] {t : Tariff subpow X}
      {p q A B : Hy ℝ} {a : Hy (MSym (n + 1) I J)}
      {f : Family (X → V (n + 1) → I → ℂ)}
      (ha : SymReg q a) (hp : Gap p q) (hA : Tame A)
      (hf : ∀ i : Family X, BandOn p q A a (f i)) (θ : ℝ)
      (hB : Tame B) (h : t.SliceCost f B) :
    t.SliceCost (fun i => act K θ a (f i)) (A * B)

  /-- Localization by the symbol. -/
  act_point_tiny [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {p q A : Hy ℝ} {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}
      (ha : SymReg q a) (hp : Gap p q) (hA : Tame A)
      (hf : BandOn p q A a f) (θ : ℝ)
      {x : Hy (V n)}
      (hv : ∀ k : Hy (Λ n), Spect f k →
        ∀ y ξ : Hy (V n), ‖y - x‖ * p ≲ₛ 1 → ‖ξ - freq k‖ ≲ₛ q → Tiny ‖a (y, ξ)‖) :
    Tiny ‖act K θ a f x‖

  /- Concentrated symbols -/

  trim [Freq] {n : ℕ}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p q A : Hy ℝ} {a : Hy (PS n → E)}
      (ha : Band p q A a) (hp : Gap p q) (hA : Tame A) (hc : Concentrated p a) :
    ∃ a' : Hy (PS n → E), CompactBand p q A a' ∧
      ∀ x ξ : Hy (V n), ‖ξ‖ ≲ K → Tiny ‖a (x, ξ) - a' (x, ξ)‖

  op_bd [Freq] {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
      {p q A : Hy ℝ} {a : Hy (MSym n I J)}
      (ha : Band p q A a) (hp : Gap p q) (hA : Tame A) (hc : Concentrated p a) (θ : ℝ) :
    OBd subpow 1 1 (op K θ a) A

  op_comp [Freq] {n : ℕ} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      {p q A B : Hy ℝ} {a : Hy (MSym n J L)} {g : Hy (MSym n I J)}
      (ha : Band p q A a) (hg : Band p q B g)
      (hp : Gap p q) (hA : Tame A) (hB : Tame B)
      (hc : Concentrated p a ∨ Concentrated p g) (r t h : ℝ) (m : ℕ) :
    OBd subpow 1 1
      ((op K r a ∘ₗ op K t g) - op K h (mixTaylor (.comp r t h) m a g))
      (A * B * (q / p) ^ m)

  /-- Smooth cutoff to a neighborhood of any set, preserving periods. -/
  neighborhood {n : ℕ}
      (S : Hy (Set (V n))) {R : Hy ℝ} (hR : Ev (0 < R)) :
    ∃ χ : Hy (V n → ℝ), Nice .base R⁻¹ 1 χ ∧
      Ev (∀ x, (x ∈ S → χ x = 1) ∧ (χ x ≠ 0 → ∃ y ∈ S, ‖x - y‖ < R)) ∧
      Ev (∀ v, (∀ x, x + v ∈ S ↔ x ∈ S) → ∀ x, χ (x + v) = χ x)

namespace SymReg
export HardAPI (op_crude mat_visible act_reg act_spect act_left_mode act_right_coeff
  pos_act_left pd_act act_comp act_joint_reg act_joint mixed_concentrated
  mixTerm_concentrated op_dust op_comp_dust)
export SymbolAPI (act_point act_field act_slice act_point_tiny)
end SymReg

namespace Band
export SymbolAPI (trim op_bd op_comp)
end Band

namespace BallSym
export SymbolAPI (left_op left_peak left_point left_slice)
end BallSym

export HardAPI (act_position act_diff act_left_pd op_reorder tmixed_reg taylor_near
  dustOp_of_mat low_vsynth)
export SymbolAPI (atom_nice sum_atomWeight atom_expand act_left_expand act_left_expand_short atom_sum_reg)

/-! ## Lemmas for using the calculus -/

variable {n : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {p q A B t : Hy ℝ} {b : Budget} {ξ : Hy (V n)}
  [Freq]

/-! ### Scale and frequency lemmas -/

theorem High.gap (hp : High p) : Gap p 1 := ⟨hp.scale, .one, hp.large⟩

theorem Gap.high (hp : Gap p q) : High p :=
  ⟨hp.freq.pos, fun h => hp.gap (h.trans hp.slow.lower), hp.freq.upper⟩

theorem Gap.ratio (hp : Gap p q) : q / p ≺ₛ 1 := by
  fgrow [hp.gap]

theorem Scale.norm_cap (hp : Scale p) (hξ : ‖ξ‖ ≲ₛ p) :
    ‖ξ‖ ≲ K := (small_of_gap hξ hp.cap le_rfl).strict.bound

omit [Freq] [NormedSpace ℝ E] in
theorem norm_near_upper {x y : Hy E} (hx : ‖x‖ ≲[b] p) (hy : ‖y - x‖ ≲[b] p) :
    ‖y‖ ≲[b] p := by
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) (hx.add hy)
  intro
  rw [norm_sub_rev]
  exact norm_le_norm_add_norm_sub ..

omit [Freq] [NormedSpace ℝ E] in
theorem norm_near_small {x y : Hy E} (hx : ‖x‖ ≺[b] p) (hy : ‖y - x‖ ≺[b] p) :
    ‖y‖ ≺[b] p := by
  have h : Ev (‖y‖ ≤ ‖x‖ + ‖y - x‖) := .of_forall (by
    intro; rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub ..)
  fgrow [hx, hy, h]

section
variable {f : Hy (V n → E)}

theorem Low.safe_of (hf : Low p f) (hp : p ≺ₛ K) : Safe f :=
  ⟨hf.reg, fun _ hk => small_of_gap (hf.spect hk) hp le_rfl⟩

theorem Low.safe (hf : Low p f) (hp : Scale p) : Safe f := hf.safe_of hp.cap

end

theorem norm_gap_rev {x y : Hy (V n)} (hy : ‖y‖ ≐ₛ p) (h : ‖y - x‖ ≺ₛ p) :
    ‖x‖ ≐ₛ p :=
  norm_of_gap hy (by
    conv_lhs => enter [i]; rw [norm_sub_rev]
    exact h)

/-! ### Frequency neighborhoods -/

section
variable {a : Hy (PS n → E)}

theorem Band.near (ha : Band p q A a) (hξ : ‖ξ‖ ≐ₛ p) : BandNear p q A a ξ :=
  fun x η h => ha.good x η (norm_of_gap hξ h)

theorem BandNear.good (ha : BandNear p q A a ξ) (hp : Ev (p ≠ 0)) (x : Hy (V n)) :
    GoodAt subpow p q A a x ξ :=
  ha x ξ (by simp only [sub_self, norm_zero]; fgrow [hp])

theorem BandNear.extend (ha : BandNear p q A a ξ) :
    TBandNear p q A (fun _ => a) t ξ :=
  fun x η h => (ha x η h).extend

variable {f : Hy (V n → F)}

theorem Band.on_packet (ha : Band p q A a) (hf : Packet p f) (hp : Scale p) :
    BandOn p q A a f :=
  ⟨hf.low.safe hp, fun _ _ _ hk _ _ => ⟨(hf.spect hk).1, ha.near (hf.spect hk)⟩⟩

theorem BandOn.of_low (hf : Low p f) (hp : Scale p)
    (ha : ∀ k : Hy (Λ n), Spect f k → BandNear p q A a (freq k)) :
    BandOn p q A a f :=
  ⟨hf.safe hp, fun k _ _ hk _ _ => ⟨hf.spect hk, ha k hk⟩⟩

theorem Band.on_safe (ha : Band p q A a) (hc : Concentrated p a)
    (hf : Safe f) (hp : Scale p) :
    BandOn p q A a f := by
  refine ⟨hf, fun k x ξ hk hξ hv => ?_⟩
  have he := norm_gap_rev (hc x ξ
    (norm_near_small (hf.spect hk)
      (small_of_gap hξ.bound hp.cap le_rfl)).strict.bound hv) hξ
  exact ⟨he.1, ha.near he⟩

end

section
variable {a : Hy (ℝ → PS n → E)}

theorem TBand.near (ha : TBand p q A a t) (hξ : ‖ξ‖ ≐ₛ p) :
    TBandNear p q A a t ξ :=
  fun x η h => ha.good x η (norm_of_gap hξ h)

theorem TBandNear.good (ha : TBandNear p q A a t ξ) (hp : Ev (p ≠ 0)) (x : Hy (V n)) :
    TGoodAt subpow q p q A a t x ξ :=
  ha x ξ (by simp only [sub_self, norm_zero]; fgrow [hp])

theorem TBandNear.slice (ha : TBandNear p q A a t ξ) :
    BandNear p q A (a t) ξ :=
  fun x η h => (ha x η h).slice

end

/-! ### Concentration calculus -/

theorem visible_ne_zero {E : Type*} [NormedAddCommGroup E] {x : Hy E} (hx : ¬ Tiny ‖x‖) :
    Ev (x ≠ 0) :=
  ev_not.mpr fun he => hx (Tiny.of_zero (he.mono fun he => by rw [he, norm_zero]))

theorem CompactBand.concentrated {a : Hy (PS n → E)} (ha : CompactBand p q A a) :
    Concentrated p a :=
  fun _ _ _ hv => ha.supp (visible_ne_zero hv)

namespace Concentrated

variable {a g : Hy (PS n → E)}
section
omit [NormedSpace ℝ E]

theorem tiny (ha : Concentrated p a) (x ξ : Hy (V n))
    (h : ‖ξ‖ ≲ K) (hn : ¬ ‖ξ‖ ≐ₛ p) :
    Tiny ‖a (x, ξ)‖ :=
  by_contra fun hv => hn (ha x ξ h hv)

theorem congr (ha : Concentrated p a) (he : Ev (a = g)) : Concentrated p g := by
  intro x ξ h hv
  exact ha x ξ h fun ht => hv (ht.of_eq (he.mono fun e => by simp only [e]))

theorem zero : Concentrated p (fun (_ : PS n) => (0 : E)) :=
  fun _ _ _ hv => (hv (by simp only [norm_zero]; exact Tiny.zero)).elim

theorem add (ha : Concentrated p a) (hg : Concentrated p g) : Concentrated p (a + g) :=
  fun x ξ h hv => by_contra fun hn => hv
    (((ha.tiny x ξ h hn).add (hg.tiny x ξ h hn)).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))))

theorem neg (ha : Concentrated p a) : Concentrated p (-a) :=
  fun x ξ h hv => ha x ξ h fun ht => hv (by simpa only [Pi.neg_apply, norm_neg])

theorem sub (ha : Concentrated p a) (hg : Concentrated p g) : Concentrated p (a - g) := by
  simp only [sub_eq_add_neg]; exact ha.add hg.neg

theorem sum {ι : Type*} {S : Finset ι} {a : Hy (ι → PS n → E)}
    (ha : ∀ j ∈ S, Concentrated p (a j)) :
    Concentrated p (∑ j ∈ S, a j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (ha j (Finset.mem_insert_self ..)).add
      (ih fun i hi => ha i (Finset.mem_insert_of_mem hi))

end

theorem map (L : E →L[ℝ] F) (ha : Concentrated p a) :
    Concentrated p (fun z => L (a z)) :=
  fun x ξ h hv => ha x ξ h fun ht => hv ((ht.mul_left (.const ‖L‖)).of_bound
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _))))

end Concentrated

theorem Concentrated.conjTranspose {a : Hy (MSym n I J)} (ha : Concentrated p a) :
    Concentrated p (fun z => (a z)ᴴ) :=
  fun x ξ h hv => ha x ξ h fun ht => hv (by simpa only [Matrix.norm_conjTranspose])

theorem CompactBand.ballSym {a : Hy (PS n → E)} (ha : CompactBand p q A a) :
    BallSym subpow p q A a :=
  ⟨ha.per, ha.good, fun _ _ h => (ha.supp h).1⟩

namespace BallSym

variable {a : Hy (PS n → E)}

omit [Freq] in
theorem mono_budget (ha : BallSym b p q A a) {c : Budget} (h : b ≤ c) :
    BallSym c p q A a :=
  ⟨ha.per, fun x ξ => (ha.good x ξ).mono_budget h, fun _ _ he => (ha.supp he).mono h⟩

omit [Freq] in
theorem radius (ha : BallSym b p q A a) (hp : Ev (0 < p)) :
    ∃ R : Hy ℝ, R ≐[b] p ∧ Ev (p ≤ R) ∧ Ev (∀ x ξ, a (x, ξ) ≠ 0 → ‖ξ‖ ≤ R) := by
  obtain ⟨C, hC, hc, h⟩ := b.uniform (fun z => a z ≠ 0) (fun z => ‖z.2‖) (fun _ => p)
    (fun _ he => ha.supp he)
  have hr : Ev (p ≤ p + C * p) := by
    filter_upwards [hp, hc] with _ hp hc
    exact le_add_of_nonneg_right (mul_nonneg hc.le hp.le)
  refine ⟨p + C * p, ⟨.add .rfl (.mul_left (b.bound_one.mpr hC) .rfl),
    .of_le (hp.mono fun h => h.le) hr⟩, hr, ?_⟩
  filter_upwards [hp, h] with _ hp he x ξ hne
  have he := he (x, ξ) hne
  rw [abs_norm, abs_of_pos hp] at he
  exact he.trans (le_add_of_nonneg_left hp.le)

theorem reg (ha : BallSym subpow p q A a) (hp : Scale p) (hq : Scale q) (hA : Tame A) :
    SymReg q a :=
  ⟨ha.per, A, hA, fun x ξ _ => (ha.good x ξ).rescale hp.tame.nz hq.tame.nz hp.lower .rfl⟩

end BallSym

/-! ### Symbolic Taylor estimates -/

section
omit [Freq]
variable (R : ℝ) (σ : Mix) (m : ℕ) (a : MSym n J L) (g : MSym n I J)

theorem mixTaylor_zero : mixTaylor σ 0 a g = 0 := by
  simp only [mixTaylor, Finset.range_zero, Finset.sum_empty]

theorem mixTaylor_succ :
    mixTaylor σ (m+1) a g = mixTaylor σ m a g + mixTerm σ m a g :=
  Finset.sum_range_succ ..

theorem mixTaylor_one : mixTaylor σ 1 a g = fun z => a z * g z := by
  rw [mixTaylor_succ, mixTaylor_zero, zero_add, mixTerm_zero]

theorem mixError_zero : mixError R σ 0 a g = mixed R σ a g := by
  rw [mixError, mixTaylor_zero, sub_zero]

theorem mixError_succ :
    mixError R σ (m+1) a g = mixError R σ m a g - mixTerm σ m a g := by
  rw [mixError, mixTaylor_succ, ← sub_sub]
  rfl

theorem mixError_reorder [DecidableEq I] (θ : ℝ) (a : MSym n I J) :
    mixError R ⟨-θ, 0, 0, 0⟩ 1 a (fun _ => 1) = reorder R θ a - a := by
  simp only [mixError, mixTaylor_one, Matrix.mul_one, reorder]

end

section
variable {a : Hy (ℝ → MSym n J L)} {g : Hy (ℝ → MSym n I J)}

protected theorem TSymReg.mixTaylor (ha : TSymReg q a t) (hg : TSymReg q g t)
    (hq : Scale q) (σ : Mix) (m : ℕ) :
    TSymReg q (fun s => mixTaylor σ m (a s) (g s)) t := by
  induction m with
  | zero =>
    simp only [mixTaylor_zero]
    exact .zero
  | succ m ih =>
    simp only [mixTaylor_succ]
    exact ih.add (ha.mixTerm hg hq σ m)

protected theorem TBand.mixTaylor (ha : TBand p q A a t) (hg : TBand p q B g t)
    (hp : Gap p q) (σ : Mix) (m : ℕ) :
    TBand p q (A * B) (fun s => mixTaylor σ m (a s) (g s)) t := by
  induction m with
  | zero =>
    simp only [mixTaylor_zero]
    exact .zero
  | succ m ih =>
    simp only [mixTaylor_succ]
    refine ih.add ((ha.mixTerm hg hp.freq hp.slow σ m).mono (.mul_right .rfl ?_))
    simpa only [one_pow] using hp.ratio.bound.pow m

variable [HardAPI]

protected theorem TSymReg.mixError
    (ha : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TSymReg q a s)
    (hg : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TSymReg q g s)
    (hq : Scale q) (σ : Mix) (m : ℕ) :
    TSymReg q (fun s => mixError K σ m (a s) (g s)) t :=
  let he : (t - t) * q ≺ₛ 1 := by simp only [sub_self, zero_mul]; fgrow []
  (tmixed_reg ha hg hq σ).sub ((ha t he).mixTaylor (hg t he) hq σ m)

protected theorem TBand.mixError
    (ha : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TBand p q A a s)
    (hg : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TBand p q B g s)
    (hp : Gap p q) (hA : Tame A) (hB : Tame B) (σ : Mix) (m : ℕ) :
    TBand p q (A * B * (q / p) ^ m) (fun s => mixError K σ m (a s) (g s)) t := by
  have ha' := fun s h => (ha s h).reg
  have hg' := fun s h => (hg s h).reg
  exact ⟨.mixError ha' hg' hp.slow σ m, fun x ξ hξ =>
    (taylor_near ha' hg' hp hA hB (hp.freq.norm_cap hξ.1)
      (fun s h => (ha s h).near hξ) (fun s h => (hg s h).near hξ)
      σ m).good hp.freq.tame.nz x⟩

protected theorem TBand.mixed
    (ha : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TBand p q A a s)
    (hg : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TBand p q B g s)
    (hp : Gap p q) (hA : Tame A) (hB : Tame B) (σ : Mix) :
    TBand p q (A * B) (fun s => mixed K σ (a s) (g s)) t := by
  simpa only [mixError_zero, pow_zero, mul_one] using TBand.mixError ha hg hp hA hB σ 0

variable [DecidableEq I] {a : Hy (ℝ → MSym n I J)}

protected theorem TSymReg.reorder
    (ha : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TSymReg q a s)
    (hq : Scale q) (θ : ℝ) :
    TSymReg q (fun s => reorder K θ (a s)) t :=
  tmixed_reg ha (fun _ _ => .const (.const _)) hq _

protected theorem TBand.reorder
    (ha : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TBand p q A a s)
    (hp : Gap p q) (hA : Tame A) (θ : ℝ) :
    TBand p q A (fun s => reorder K θ (a s)) t :=
  (TBand.mixed ha (fun _ _ => .const (.const _) .one) hp hA .one _).mono
    (by simp only [mul_one]; exact .rfl)

theorem TBand.reorder_sub
    (ha : ∀ s : Hy ℝ, (s - t) * q ≺ₛ 1 → TBand p q A a s)
    (hp : Gap p q) (hA : Tame A) (θ : ℝ) :
    TBand p q (A * (q / p)) (fun s => reorder K θ (a s) - a s) t := by
  simpa only [mixError_reorder, pow_one, mul_one] using
    TBand.mixError (g := fun _ _ => (1 : Matrix I I ℂ)) ha
      (fun _ _ => .const (.const _) .one) hp hA .one ⟨-θ, 0, 0, 0⟩ 1

end

section
variable {a : Hy (MSym n J L)} {g : Hy (MSym n I J)}

protected theorem SymReg.mixTaylor (ha : SymReg q a) (hg : SymReg q g)
    (hq : Scale q) (σ : Mix) (m : ℕ) :
    SymReg q (mixTaylor σ m a g) :=
  (ha.at_zero.mixTaylor hg.at_zero hq σ m).slice

protected theorem Band.mixTaylor (ha : Band p q A a) (hg : Band p q B g)
    (hp : Gap p q) (σ : Mix) (m : ℕ) :
    Band p q (A * B) (mixTaylor σ m a g) :=
  (ha.at_zero.mixTaylor hg.at_zero hp σ m).slice

variable [HardAPI]

protected theorem SymReg.mixError (ha : SymReg q a) (hg : SymReg q g)
    (hq : Scale q) (σ : Mix) (m : ℕ) :
    SymReg q (mixError K σ m a g) :=
  (TSymReg.mixError (t := 0) (fun _ _ => ha.extend) (fun _ _ => hg.extend) hq σ m).slice

protected theorem SymReg.mixed (ha : SymReg q a) (hg : SymReg q g)
    (hq : Scale q) (σ : Mix) :
    SymReg q (mixed K σ a g) :=
  (tmixed_reg (t := 0) (fun _ _ => ha.extend) (fun _ _ => hg.extend) hq σ).slice

protected theorem Band.mixError (ha : Band p q A a) (hg : Band p q B g)
    (hp : Gap p q) (hA : Tame A) (hB : Tame B) (σ : Mix) (m : ℕ) :
    Band p q (A * B * (q / p) ^ m) (mixError K σ m a g) :=
  (TBand.mixError (t := 0) (fun _ _ => ha.extend) (fun _ _ => hg.extend) hp hA hB σ m).slice

protected theorem Band.mixed (ha : Band p q A a) (hg : Band p q B g)
    (hp : Gap p q) (hA : Tame A) (hB : Tame B) (σ : Mix) :
    Band p q (A * B) (mixed K σ a g) :=
  (TBand.mixed (t := 0) (fun _ _ => ha.extend) (fun _ _ => hg.extend) hp hA hB σ).slice

theorem SymReg.mixError_near (ha : SymReg q a) (hg : SymReg q g)
    (hp : Gap p q) (hA : Tame A) (hB : Tame B) (hξ : ‖ξ‖ ≲ K)
    (ha' : BandNear p q A a ξ) (hg' : BandNear p q B g ξ)
    (σ : Mix) (m : ℕ) :
    BandNear p q (A * B * (q / p) ^ m) (mixError K σ m a g) ξ :=
  (taylor_near (t := 0) (fun _ _ => ha.extend) (fun _ _ => hg.extend)
    hp hA hB hξ (fun _ _ => ha'.extend) (fun _ _ => hg'.extend) σ m).slice

theorem SymReg.mixed_near (ha : SymReg q a) (hg : SymReg q g)
    (hp : Gap p q) (hA : Tame A) (hB : Tame B) (hξ : ‖ξ‖ ≲ K)
    (ha' : BandNear p q A a ξ) (hg' : BandNear p q B g ξ) (σ : Mix) :
    BandNear p q (A * B) (mixed K σ a g) ξ := by
  simpa only [mixError_zero, pow_zero, mul_one] using ha.mixError_near hg hp hA hB hξ ha' hg' σ 0

theorem SymReg.mixTaylor_concentrated (ha : SymReg q a) (hg : SymReg q g)
    (hp : Gap p q) (hc : Concentrated p a ∨ Concentrated p g)
    (σ : Mix) (m : ℕ) :
    Concentrated p (mixTaylor σ m a g) :=
  Concentrated.sum (fun j _ => ha.mixTerm_concentrated hg hp hc σ j)

theorem SymReg.mixError_concentrated (ha : SymReg q a) (hg : SymReg q g)
    (hp : Gap p q) (hc : Concentrated p a ∨ Concentrated p g)
    (σ : Mix) (m : ℕ) :
    Concentrated p (mixError K σ m a g) :=
  (ha.mixed_concentrated hg hp hc σ).sub (ha.mixTaylor_concentrated hg hp hc σ m)

variable [DecidableEq I] {a : Hy (MSym n I J)}

protected theorem SymReg.reorder (ha : SymReg q a) (hq : Scale q) (θ : ℝ) :
    SymReg q (reorder K θ a) :=
  ha.mixed (.const (.const _)) hq _

protected theorem Band.reorder (ha : Band p q A a) (hp : Gap p q) (hA : Tame A) (θ : ℝ) :
    Band p q A (reorder K θ a) :=
  (TBand.reorder (t := 0) (fun _ _ => ha.extend) hp hA θ).slice

theorem Band.reorder_sub (ha : Band p q A a) (hp : Gap p q) (hA : Tame A) (θ : ℝ) :
    Band p q (A * (q / p)) (reorder K θ a - a) :=
  (TBand.reorder_sub (t := 0) (fun _ _ => ha.extend) hp hA θ).slice

theorem SymReg.reorder_concentrated (ha : SymReg q a)
    (hp : Gap p q) (hc : Concentrated p a) (θ : ℝ) :
    Concentrated p (reorder K θ a) :=
  ha.mixed_concentrated (.const (.const _)) hp (.inl hc) _

theorem SymReg.reorder_near (ha : SymReg q a)
    (hp : Gap p q) (hA : Tame A) (hξ : ‖ξ‖ ≲ K)
    (ha' : BandNear p q A a ξ) (θ : ℝ) :
    BandNear p q A (reorder K θ a) ξ := by
  simp only [reorder]
  simpa only [mul_one] using ha.mixed_near (g := fun _ => 1)
    (.const (.const _)) hp hA .one hξ ha' (fun _ _ _ => .const (.const _)) ⟨-θ, 0, 0, 0⟩

end

/-! ### Position dependence -/

section

theorem SymReg.speed_x {a : Hy (PS n → E)} (ha : SymReg q a) (hξ : ‖ξ‖ ≲ K) :
    Speed q (fun x => a (x, ξ)) :=
  let ⟨A, hA, h⟩ := ha.reg
  ⟨A, hA, fun x => (h x _ hξ).nice_x⟩

theorem SymReg.low_x [PacketAPI] {a : Hy (PS n → E)} (ha : SymReg q a)
    (hq : Scale q) (hξ : ‖ξ‖ ≲ K) :
    Low q (fun x => a (x, ξ)) :=
  (ha.speed_x hξ).low hq (ha.per.all ξ)

theorem Speed.symReg {f : Hy (V n → E)} (hf : Speed q f) (hper : Ev (TPer f)) :
    SymReg q (fun z => f z.1) :=
  let ⟨A, hA, h⟩ := hf
  ⟨hper.mono (fun h _ => h), A, hA, fun x _ _ => .of_x (h x)⟩

theorem Nice.band_position {f : Hy (V n → E)} (hf : Nice subpow q A f)
    (hper : Ev (TPer f)) (hA : Tame A) :
    Band p q A (fun z => f z.1) :=
  ⟨(hf.speed hA.1).symReg hper, fun x _ _ => .of_x (hf x)⟩

theorem Low.symReg [PacketAPI] [FiniteDimensional ℝ E] {f : Hy (V n → E)}
    (hf : Low q f) (hq : Scale q) :
    SymReg q (fun z => f z.1) :=
  (hf.speed hq).symReg hf.reg.per

end

omit [Freq] in
theorem GoodAt.snd {x : Hy (V n)} (hξ : ‖ξ‖ ≲[b] A) (hp : p ≲[b] A) :
    GoodAt b p q A (fun z => z.2) x ξ := by
  have hi : AllJetAt b 1 (fun z : PS n => z) 0 := .id (.const _)
  have h := hi.snd.const_smul hp
  simp only [mul_one] at h
  exact AllJetAt.add (.const hξ) h

theorem SymReg.snd : SymReg q (fun z : PS n => z.2) :=
  ⟨.of_forall (fun [_] _ => .const _), K, capFreq_tame, fun _ _ h =>
    .snd (subpow.of_bound h) Scale.one.cap.bound⟩

theorem Band.snd : Band p q p (fun z : PS n => z.2) :=
  ⟨.snd, fun _ _ h => .snd h.1 .rfl⟩

/-! ### Action on packets -/

omit [Freq] in
theorem qtCenter_close (θ : ℝ) {k l : Hy (Λ n)}
    (h : ‖freq k - freq l‖ ≲[b] q) :
    ‖qtCenter θ k l - freq l‖ ≲[b] q ∧ ‖qtCenter θ k l - freq k‖ ≲[b] q := by
  have h' : ‖qtCenter θ k l - freq l‖ ≲[b] q := by
    simp only [qtCenter, add_sub_cancel_left, norm_smul, freq_sub]
    exact .mul_left (.const _) h
  refine ⟨h', .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) (h'.add h)⟩
  intro
  rw [← sub_sub_sub_cancel_right (qtCenter θ k l) (freq k) (freq l)]
  exact norm_sub_le ..

section
variable [HardAPI]

omit [Freq] in
theorem act_reorder [DecidableEq I] (R s t : ℝ) (a : MSym n I J) :
    act R t (reorder R (t - s) a) = act R s a := by
  rw [act_eq, act_eq, op_reorder]

namespace SymReg

variable {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}

theorem act_safe (ha : SymReg q a) (hq : Scale q) (θ : ℝ) (hf : Safe f) :
    Safe (act K θ a f) := by
  refine ⟨ha.act_reg hq θ hf.reg, fun k hk => ?_⟩
  obtain ⟨l, hl, h, -⟩ := ha.act_spect hq θ hf.reg hk
  exact norm_near_small (hf.spect hl) (small_of_gap h hq.cap le_rfl)

theorem act_low (ha : SymReg q a) (hq : Scale q) (h : q ≲ₛ p) (θ : ℝ) (hf : Low p f) :
    Low p (act K θ a f) := by
  refine ⟨ha.act_reg hq θ hf.reg, fun k hk => ?_⟩
  obtain ⟨l, hl, he, -⟩ := ha.act_spect hq θ hf.reg hk
  exact norm_near_upper (hf.spect hl) (he.trans h)

theorem act_packed (ha : SymReg q a) (hq : Scale q) (h : q ≺ₛ p)
    (hb : b ≤ subpow) (θ : ℝ) (hf : Packed b p f) :
    Packed b p (act K θ a f) := by
  refine ⟨ha.act_reg hq θ hf.reg, fun k hk => ?_⟩
  obtain ⟨l, hl, he, -⟩ := ha.act_spect hq θ hf.reg hk
  exact norm_of_gap (hf.spect hl) (small_of_gap he h hb)

theorem act_packet (ha : SymReg q a) (hp : Gap p q) (θ : ℝ) (hf : Packet p f) :
    Packet p (act K θ a f) :=
  ha.act_packed hp.slow hp.gap le_rfl θ hf

variable [PacketAPI]

theorem act_foot (ha : SymReg q a) (hq : Scale q) (θ : ℝ) (hf : TReg f)
    {k : Hy (Λ n)} (h : Spect (act K θ a f) k) :
    ∃ (l : Hy (Λ n)) (x ξ : Hy (V n)), Spect f l ∧ ¬ Tiny ‖a (x, ξ)‖ ∧
      ‖ξ‖ ≲ K ∧ ‖ξ - freq l‖ ≲ₛ q ∧
      (‖ξ - freq k‖ ≲ₛ q ∨ ‖ξ + freq k‖ ≲ₛ q) := by
  obtain ⟨l, hl, he, hk, x, hx⟩ := ha.act_spect hq θ hf h
  obtain ⟨h₁, h₂⟩ := qtCenter_close θ he
  have h₃ := qtCenter_bound θ hk.left hk.right
  rcases hx with hx | hx
  · exact ⟨l, x, _, hl, hx, h₃, h₁, .inl h₂⟩
  · refine ⟨-l, x, _, hl.neg_freq, hx, ?_, ?_, .inr ?_⟩
    · simpa only [norm_neg]
    · simpa only [freq_neg, ← neg_sub', norm_neg]
    · simpa only [← sub_neg_eq_add, ← neg_sub', norm_neg]

theorem act_packet_of_concentrated (ha : SymReg q a) (hp : Gap p q)
    (hc : Concentrated p a) (θ : ℝ) (hf : TReg f) :
    Packet p (act K θ a f) := by
  refine ⟨ha.act_reg hp.slow θ hf, fun k hk => ?_⟩
  obtain ⟨l, x, ξ, -, hx, hξ, -, h⟩ := ha.act_foot hp.slow θ hf hk
  have hξ := hc x ξ hξ hx
  rcases h with h|h
  · exact norm_gap_rev hξ (small_of_gap h hp.gap le_rfl)
  · simp only [← sub_neg_eq_add] at h
    simpa only [norm_neg] using norm_gap_rev hξ (small_of_gap h hp.gap le_rfl)

theorem act_zero_near (ha : SymReg q a) (hq : Scale q) (θ : ℝ) (hf : TReg f)
    (hv : ∀ k : Hy (Λ n), Spect f k →
      ∀ x ξ : Hy (V n), ‖ξ‖ ≲ K → ‖ξ - freq k‖ ≲ₛ q → Tiny ‖a (x, ξ)‖) :
    act K θ a f ≋ 0 := by
  refine (ha.act_reg hq θ hf).fuzz_iff.mpr fun k hk => ?_
  obtain ⟨l, x, ξ, hl, hx, hξ, h, -⟩ := ha.act_foot hq θ hf hk
  exact hx (hv l hl x ξ hξ h)

theorem act_fuzz (ha : SymReg q a) (hq : Scale q) (θ : ℝ) {g : Hy (V n → I → ℂ)}
    (hf : TReg f) (hg : TReg g) (he : f ≋ g) :
    act K θ a f ≋ act K θ a g := by
  apply Fuzz.sub_zero_iff.mp
  simp only [← map_sub]
  exact ha.act_zero_near hq θ (hf.sub hg) fun k hk =>
    ((hf.sub hg).fuzz_iff.mp (Fuzz.sub_zero_iff.mpr he) k hk).elim

theorem act_fuzz_near {g : Hy (MSym n I J)} (ha : SymReg q a) (hg : SymReg q g)
    (hq : Scale q) (θ : ℝ) (hf : TReg f)
    (hv : ∀ k : Hy (Λ n), Spect f k → ∀ x ξ : Hy (V n), ‖ξ‖ ≲ K →
      ‖ξ - freq k‖ ≲ₛ q → Tiny ‖a (x, ξ) - g (x, ξ)‖) :
    act K θ a f ≋ act K θ g f := by
  apply Fuzz.sub_zero_iff.mp
  simp only [← LinearMap.sub_apply, ← map_sub]
  exact (ha.sub hg).act_zero_near hq θ hf hv

theorem act_joint_low {a : Hy (ℝ → MSym n I J)} {f : Hy (V (n + 1) → I → ℂ)}
    (ha : SymReg q (asJoint a)) (hq : Scale q) (h : q ≲ₛ p) (hp : p ≺ₛ K)
    (θ : ℝ) (hf : Low p f) :
    Low p (fun y => act K θ (a (y 0)) (fun x => f (tx (y 0) x)) (sp y)) :=
  (ha.act_low hq h θ hf).fuzz (ha.act_joint_reg hq θ hf.reg)
    (ha.act_joint hq θ (hf.safe_of hp))

theorem act_left_zero (ha : SymReg q a) (hq : Scale q) (hf : TReg f)
    (hv : ∀ k : Hy (Λ n), Spect f k → Ev (‖freq k‖ ≤ K) →
      ∀ x : Hy (V n), Tiny ‖a (x, freq k)‖) :
    act K 0 a f ≋ 0 := by
  refine (ha.act_reg hq 0 hf).fuzz_iff.mpr fun k hk => ?_
  obtain ⟨l, hl, -, hc, x, hx⟩ := ha.act_spect hq 0 hf hk
  simp only [qtCenter, zero_smul, add_zero] at hx
  rcases hx with hx | hx
  · exact hx (hv l hl hc.right x)
  · have he := hv (-l) hl.neg_freq (by simpa only [freq_neg, norm_neg] using hc.right) x
    exact hx (by simpa only [freq_neg] using he)

theorem act_left_fuzz {g : Hy (MSym n I J)} (ha : SymReg q a) (hg : SymReg q g)
    (hq : Scale q) (hf : TReg f)
    (hv : ∀ k : Hy (Λ n), Spect f k → Ev (‖freq k‖ ≤ K) →
      ∀ x : Hy (V n), Tiny ‖a (x, freq k) - g (x, freq k)‖) :
    act K 0 a f ≋ act K 0 g f := by
  apply Fuzz.sub_zero_iff.mp
  simp only [← LinearMap.sub_apply, ← map_sub]
  exact (ha.sub hg).act_left_zero hq hf hv

end SymReg
end

/-! ### Time families and spacetime -/

section
omit [Freq]
variable {Z : Type*}

theorem periodic_slice {f : V (n + 1) → Z} (hf : TPer f) :
    Function.Periodic (fun t x => f (tx t x)) 1 := by
  intro t
  funext x
  simpa only [gridCons, ← tx_add, Int.cast_one, grid_zero, add_zero]
    using hf (tx t x) (Fin.cons 1 0)

theorem tper_tx {f : ℝ → V n → Z}
    (ht : Function.Periodic f 1) (hx : ∀ t, TPer (f t)) :
    TPer (fun y => f (y 0) (sp y)) := by
  intro y k
  have h : f (y 0 + (k 0 : ℝ)) = f (y 0) := by
    simpa only [zsmul_eq_mul, mul_one] using ht.zsmul (k 0) (y 0)
  change f (y 0 + (k 0 : ℝ)) (sp y + grid (Fin.tail k)) = _
  rw [h, hx]

variable {Z : Type}

theorem per_asJoint_iff {a : ℝ → PS n → Z} :
    (∀ η, TPer (fun y => asJoint a (y, η))) ↔
      Function.Periodic a 1 ∧ ∀ t ξ, TPer (fun x => a t (x, ξ)) := by
  constructor
  · intro h
    constructor
    · intro t
      funext z
      simpa only [asJoint, tx_zero, sp_tx] using
        congrFun (periodic_slice (h (tx 0 z.2)) t) z.1
    · intro t ξ
      simpa only [asJoint, tx_zero, sp_tx] using slicePer (h (tx 0 ξ)) t
  · rintro ⟨ht, hx⟩ η
    exact tper_tx (fun t => by rw [ht]) (fun t => hx t (sp η))

end

section
variable {a : Hy (ℝ → PS n → E)}

omit [Freq] in
theorem good_asJoint {y η : Hy (V (n + 1))} :
    GoodAt b p q A (asJoint a) y η ↔ TGoodAt b q p q A a (y 0) (sp y) (sp η) := by
  constructor
  · intro h
    have hi : AllJetAt b 1 (fun z : ℝ × PS n => z) 0 := .id (.const _)
    let L := (txCLE n).toContinuousLinearMap
    have hj : AllJetAt b 1
        (fun z : ℝ × PS n => (tx z.1 z.2.1, tx 0 z.2.2)) 0 :=
      ((hi.fst.prodMk hi.snd.fst).map L).prodMk
        ((AllJetAt.zero.prodMk hi.snd.snd).map L)
    have h' := hj.comp_left (g := fun z => asJoint a (y + q⁻¹ • z.1, η + p • z.2)) (by
      simp only [Prod.fst_zero, Prod.snd_zero, tx_zero_zero]
      exact h)
    simp only [asJoint, sp_add, sp_smul, sp_tx] at h'
    exact h'
  · intro h
    have hi : AllJetAt b 1 (fun z : PS (n + 1) => z) 0 := .id (.const _)
    have hj : AllJetAt b 1
        (fun z : PS (n + 1) => (z.1 0, sp z.1, sp z.2)) 0 :=
      (hi.fst.apply 0).prodMk
        ((hi.fst.map (spCLM n)).prodMk (hi.snd.map (spCLM n)))
    exact hj.comp_left h.jet

theorem symReg_asJoint_iff :
    SymReg q (asJoint a) ↔
      Ev (Function.Periodic a 1) ∧ Ev (∀ s ξ, TPer (fun x => a s (x, ξ))) ∧
      ∃ A : Hy ℝ, Tame A ∧ ∀ (s : Hy ℝ) (x ξ : Hy (V n)),
        ‖ξ‖ ≲ K → TGoodAt subpow q 1 q A a s x ξ := by
  constructor
  · rintro ⟨hp, A, hA, h⟩
    simp only [per_asJoint_iff] at hp
    refine ⟨hp.left, hp.right, A, hA, fun s x ξ hξ => ?_⟩
    simpa only [good_asJoint, tx_zero, sp_tx] using
      h (tx s x) (tx 0 ξ) (by simp only [norm_tx, norm_zero, max_eq_right (norm_nonneg _)]; exact hξ)
  · rintro ⟨ht, hx, A, hA, h⟩
    refine ⟨?_, A, hA, fun y η hη => good_asJoint.mpr (h _ _ _
      (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le _))) hη))⟩
    simpa only [per_asJoint_iff] using ht.and hx

theorem SymReg.of_joint (ha : SymReg q (asJoint a)) (t : Hy ℝ) :
    TSymReg q a t :=
  let ⟨_, hp, A, hA, h⟩ := symReg_asJoint_iff.mp ha
  ⟨hp, A, hA, h t⟩

theorem near_asJoint {η : Hy (V (n + 1))}
    (ha : ∀ s : Hy ℝ, TBandNear p q A a s (sp η)) :
    BandNear p q A (asJoint a) η :=
  fun _ η' h => good_asJoint.mpr (ha _ _ _
    (fun h' => h (h'.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le (η'-η)))))))

theorem on_asJoint [PacketAPI] (ha : ∀ s : Hy ℝ, TBand p q A a s)
    {f : Hy (V (n + 1) → F)} (hf : Low p f)
    (hs : ∀ s : Hy ℝ, Packet p (fun x => f (tx s x))) (hp : Scale p) :
    BandOn p q A (asJoint a) f :=
  .of_low hf hp fun _ hk => near_asJoint fun s =>
    (ha s).near (hf.reg.packed_slice_iff.mp hs _ hk)

/-- For a family with full bounds (not necessarily compact). -/
theorem band_asJoint
    (ht : Ev (Function.Periodic a 1)) (hx : Ev (∀ s ξ, TPer (fun x => a s (x, ξ))))
    (ha : ∀ (s : Hy ℝ) (x ξ : Hy (V n)), TGoodAt subpow q p q A a s x ξ)
    (hp : Scale p) (hq : Scale q) (hA : Tame A) :
    Band p q A (asJoint a) :=
  ⟨symReg_asJoint_iff.mpr ⟨ht, hx, A, hA, fun s x ξ _ =>
      (ha s x ξ).rescale hq.tame.nz hp.tame.nz hq.tame.nz .rfl hp.lower .rfl⟩,
    fun _ _ _ => good_asJoint.mpr (ha _ _ _)⟩

theorem TCompactBand.band_joint (ha : ∀ s : Hy ℝ, TCompactBand p q A a s)
    (ht : Ev (Function.Periodic a 1))
    (hp : Scale p) (hq : Scale q) (hA : Tame A) :
    Band p q A (asJoint a) :=
  band_asJoint ht (ha 0).per (fun s => (ha s).good) hp hq hA

end

/-! ### Dust in finite boxes -/

section
variable {X Y : Hy Type}

theorem Dust.point {x : Family (Arr X)} (h : Dust x) (i : Family X) :
    Tiny ‖x i‖ := by
  rw [tiny_iff_little]
  simpa using h.coord i

namespace DustOp
variable {T : Family (Op X Y)}

theorem tiny_norm (h : DustOp T) : Tiny (bdNorm 1 1 T) :=
  tiny_iff_little.mpr h.norm

theorem point (h : DustOp T) (j : Family Y) (i : Family X) :
    Tiny ‖mat T j i‖ := by
  rw [tiny_iff_little]
  simpa using h.mat_le j i

theorem pay (h : DustOp T) (hA : Tame A) : OBd b 1 1 T A :=
  RBd.iff.mpr ⟨h.maps, b.of_bound (h.tiny_norm.rel hA).strict.bound⟩

end DustOp
end

omit [Fintype I] in
theorem VSoft.of_box {x : Hy (FSeq n I)} {R : Hy ℝ}
    (hs : Ev (Supported (portBox R) x)) (hR : R ≲[poly] 1) (hx : OBall poly 1 x 1) :
    VSoft x := by
  refine .of_supported (fun k i => ?_) fun k i he => ?_
  · simpa using hx.coord (k, i)
  · refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hR
    exact (hs.and he).mono fun h => by_contra fun hn => h.2 (h.1 (k, i) hn)

omit [Fintype I] in
theorem VSoft.of_cap {x : Hy (FSeq n I)}
    (hs : Ev (Supported (portBox K) x)) (hx : OBall poly 1 x 1) :
    VSoft x :=
  of_box hs capFreq_tame.1 hx

section
variable [PacketAPI]

theorem VSoft.fuzz_vsynth {x : Hy (FSeq n I)} (hs : VSoft x) :
    vsynth x ≋ 0 ↔ Dust x :=
  hs.reg_vsynth.fuzz_vector.trans ⟨fun h => h.congr hs.vanalyze_vsynth,
    fun h => h.congr (hs.vanalyze_vsynth.mono fun e => e.symm)⟩

theorem Dust.vsynth_cap {x : Hy (FSeq n I)} (hx : Dust x)
    (hs : Ev (Supported (portBox K) x)) :
    vsynth x ≋ 0 :=
  (VSoft.of_cap hs hx.bound).fuzz_vsynth.mpr hx

variable {T : Hy (FOp n I J)} {f : Hy (V n → I → ℂ)}

theorem TReg.realize_cap (hf : TReg f)
    (hs : Ev (OutSupp (portBox K) T)) (h : OBd poly 1 1 T 1) :
    TReg (realize T f) := by
  simp only [realize_apply]
  exact (VSoft.of_cap (hs.mono fun h => h.write _) (h.ap_one hf.vsoft.ball)).reg_vsynth

theorem DustOp.realize_cap (h : DustOp T)
    (hs : Ev (OutSupp (portBox K) T)) (hf : TReg f) :
    realize T f ≋ 0 := by
  simp only [realize_apply]
  exact Dust.vsynth_cap (h.ap_one hf.vsoft.ball) (hs.mono fun h => h.write _)

end

section
variable {S : Hy (Set (Λ n × I))} {f : Hy (V n → I → ℂ)}

omit [Fintype I] in
theorem VSoft.proj {x : Hy (FSeq n I)} (hx : VSoft x)
    (S : Hy (Set (Λ n × I))) : VSoft (projOp S x) := by
  classical
  refine hx.of_le fun k i => .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro
  rw [projOp_apply]
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

variable [PacketAPI]

theorem TReg.realize_proj (hf : TReg f) (S : Hy (Set (Λ n × I))) :
    TReg (realize (projOp S) f) := by
  simp only [realize_apply]
  exact (hf.vsoft.proj S).reg_vsynth

theorem TReg.vanalyze_proj (hf : TReg f) (S : Hy (Set (Λ n × I))) :
    Ev (vanalyze (realize (projOp S) f) = projOp S (vanalyze f)) := by
  simp only [realize_apply]
  exact (hf.vsoft.proj S).vanalyze_vsynth

theorem TReg.fuzz_proj (hf : TReg f)
    (hs : ∀ k : Hy (Λ n), Spect f k → ∀ i : I, Ev ((k, i) ∈ S)) :
    realize (projOp S) f ≋ f := by
  apply Fuzz.sub_zero_iff.mp
  have hr := (hf.realize_proj S).sub hf
  rw [hr.fuzz_vector, hr.vsoft.dust_iff]
  simp only [map_sub, Pi.sub_apply]
  intro k i
  by_cases h : Ev ((k, i) ∈ S)
  · refine Tiny.of_zero ?_
    filter_upwards [h, hf.vanalyze_proj S] with _ h e
    rw [e, projOp_mem _ h, sub_self, norm_zero]
  have ht : Tiny ‖vanalyze f (k, i)‖ :=
    by_contra fun hn => h (hs k (spect_vector.mpr ⟨i, .inl hn⟩) i)
  refine ht.of_eq ?_
  filter_upwards [ev_not.mpr h, hf.vanalyze_proj S] with _ h e
  rw [e, projOp_notMem _ h, zero_sub, norm_neg]

theorem TReg.dust_proj (hf : TReg f)
    (hs : ∀ k : Hy (Λ n), Spect f k → ∀ i : I, Ev ((k, i) ∈ S)) :
    Dust (projOp S (vanalyze f) - vanalyze f) :=
  (((hf.realize_proj S).fuzz_dist hf).mp (hf.fuzz_proj hs)).congr
    ((hf.vanalyze_proj S).mono fun e => by simp only [e])

omit [PacketAPI] in
theorem Safe.le_cap (hf : Safe f) {k : Hy (Λ n)} (hk : Spect f k) :
    Ev (‖freq k‖ ≤ K) := by
  filter_upwards [(hf.spect hk).strict.lt, capFreq_pos] with _ h hp
  rw [abs_norm, abs_of_pos hp] at h
  exact h.le

theorem Safe.fuzz_hard (hf : Safe f) : realize (hard K) f ≋ f := by
  simp only [hard_eq]
  exact hf.reg.fuzz_proj fun _ hk _ => hf.le_cap hk

end

/-! ### Pseudolocality; sharp left actions -/

section
variable [SymbolAPI]
variable {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}

theorem SymReg.act_point_tiny_of_input (ha : SymReg q a)
    (hp : Gap p q) (hA : Tame A) (hf : BandOn p q A a f)
    (θ : ℝ) {x : Hy (V n)}
    (hv : ∀ y : Hy (V n), ‖y - x‖ * p ≲ₛ 1 → Tiny ‖f y‖) :
    Tiny ‖act K θ a f x‖ := by
  refine tiny_of_decay hp.ratio hA.1 fun m => ?_
  conv_rhs => enter [i]; rw [mul_comm]
  have hr := (hp.slow.tame.div hp.freq.tame).pow m
  exact ha.act_point hp hA hf θ hr fun y h => (hv y h).small hr

theorem BallSym.left_point_tiny (ha : BallSym subpow p q A a)
    (hp : Scale p) (hq : Scale q) (hA : Tame A)
    (hf : TReg f) {x : Hy (V n)}
    (hv : ∀ y : Hy (V n), ‖y - x‖ * p ≲ₛ 1 → Tiny ‖f y‖) :
    Tiny ‖act K 0 a f x‖ := by
  refine tiny_of_decay Freq.high.gap.ratio hA.1 fun m => ?_
  conv_rhs => enter [i]; rw [mul_comm]
  have hr := (Tame.one.div Freq.tame).pow m
  exact ha.left_point hp hq hA le_rfl hf hr fun y h => (hv y h).small hr

variable {X : Hy Type} {t : Tariff b X} {f : Family (X → V n → I → ℂ)}

omit [SymbolAPI] in
theorem Tariff.FieldCost.by_op (h : t.FieldCost f A) {θ : Hy ℝ}
    (hop : OBd b 1 1 (op K θ a) B) (hB : Ev (B ≠ 0)) :
    t.FieldCost (fun i => act K θ a (f i)) (B * A) := by
  unfold FieldCost
  simp only [vanalyze_act]
  exact h.cost.map hop hB

theorem BallSym.left_field (ha : BallSym b p q A a)
    (hp : Scale p) (hq : Scale q) (hA : Tame A) (hb : b ≤ subpow)
    (h : t.FieldCost f B) :
    t.FieldCost (fun i => act K 0 a (f i)) (A * B) :=
  h.by_op (ha.left_op hp hq hA hb) hA.nz

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
