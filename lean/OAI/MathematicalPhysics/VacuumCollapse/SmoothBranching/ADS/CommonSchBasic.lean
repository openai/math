module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Rapid decrease: basic estimates

We use ordinary functions on real normed spaces (`Rapid f` = Schwartz); compare
`SchwartzMap`. `spn n f` controls derivatives through order `n` with weight
`(1 + ‖x‖) ^ n`. `SpBound n f C` is the actual estimate;
when using `spn` to give estimates, always supply Schwartz data since
the supremum is real-valued (`Rapid.bound`).

The spaces here are small (`Type`). `RapidFam` = bounded family, `RapLim` =
convergence, `RapOp` = continuous real-linear operation, `RapObs` = same
with normed target, all restricted to Schwartz data; no conditions at all
on an operator off the space.

Also basic Cartesian, Fourier (`SFT`), and complex square-integral conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Filter MeasureTheory
open scoped ContDiff SchwartzMap FastInstances Topology

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Joint derivative and weight bound. -/
def SpBound (n : ℕ) (f : E → F) (C : ℝ) : Prop :=
  ∀ i ≤ n, ∀ x, (1 + ‖x‖)^n * ‖iteratedFDeriv ℝ i f x‖ ≤ C

def spn (n : ℕ) (f : E → F) : ℝ := sInf {C | SpBound n f C}

structure Rapid (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  decay (n : ℕ) : ∃ C, SpBound n f C

structure RapidFam {I : Type*} (f : I → E → F) : Prop where
  rapid (i : I) : Rapid (f i)
  bounded (n : ℕ) : ∃ C : ℝ, ∀ i, spn n (f i) ≤ C

structure RapLim {I : Type*} (f : I → E → F) (l : Filter I) (g : E → F) : Prop where
  rapid : Rapid g
  eventually : ∀ᶠ i in l, Rapid (f i)
  tends (n : ℕ) : Tendsto (fun i ↦ spn n (f i - g)) l (𝓝 0)

structure RapOp (T : (E → F) → G → H) : Prop where
  rapid ⦃f⦄ : Rapid f → Rapid (T f)
  add ⦃f g⦄ : Rapid f → Rapid g → T (f + g) = T f + T g
  smul (r : ℝ) ⦃f⦄ : Rapid f → T (r • f) = r • T f
  bound (n : ℕ) : ∃ m C, 0 < C ∧ ∀ ⦃f⦄, Rapid f → spn n (T f) ≤ C * spn m f

structure RapObs (T : (E → F) → G) : Prop where
  add ⦃f g⦄ : Rapid f → Rapid g → T (f + g) = T f + T g
  smul (r : ℝ) ⦃f⦄ : Rapid f → T (r • f) = r • T f
  bound : ∃ m C, 0 < C ∧ ∀ ⦃f⦄, Rapid f → ‖T f‖ ≤ C * spn m f

/-! ## Estimates -/

variable {f g : E → F} {i k m n : ℕ} {C D : ℝ}

namespace SpBound

theorem mono (h : SpBound n f C) (hle : C ≤ D) : SpBound n f D :=
  fun i hi x ↦ (h i hi x).trans hle

theorem lower (h : SpBound n f C) (hm : m ≤ n) : SpBound m f C :=
  fun i hi x ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hm) (norm_nonneg _)).trans
      (h i (hi.trans hm) x)

theorem norm_bound (h : SpBound n f C) (x : E) :
    (1 + ‖x‖)^n * ‖f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le _) x

theorem norm_le (h : SpBound n f C) (x : E) : ‖f x‖ ≤ C := by
  simpa only [pow_zero, one_mul] using (h.lower (Nat.zero_le _)).norm_bound x

theorem nonneg (h : SpBound n f C) : 0 ≤ C :=
  (norm_nonneg _).trans (h.norm_le 0)

theorem spn_le (h : SpBound n f C) : spn n f ≤ C :=
  csInf_le ⟨0, fun _ h => nonneg h⟩ h

end SpBound

theorem spn_nonneg (n : ℕ) (f : E → F) : 0 ≤ spn n f := by
  unfold spn
  rcases ({C | SpBound n f C} : Set ℝ).eq_empty_or_nonempty with he|h
  · rw [he, Real.sInf_empty]
  · exact le_csInf h fun _ h => SpBound.nonneg h

open Lean Meta Qq Mathlib.Meta.Positivity in
/-- Positivity for `spn`. -/
@[positivity spn _ _]
meta def evalSpn : PositivityExt where
  eval {u α} _ p? e :=
    match p? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(@spn _ _ $i $j $k $l $n $f) =>
      assertInstancesCommute
      pure (.nonnegative q(spn_nonneg $n $f))
    | _, _, _ => throwError "not spn"

namespace Rapid

protected theorem continuous (hf : Rapid f) : Continuous f := hf.smooth.continuous

protected theorem differentiable (hf : Rapid f) : Differentiable ℝ f :=
  hf.smooth.differentiable (by simp)

theorem bound (hf : Rapid f) (n : ℕ) : SpBound n f (spn n f) :=
  fun i hi x ↦ le_csInf (hf.decay n) (fun _ h ↦ (show SpBound n f _ from h) i hi x)

theorem norm_bound (hf : Rapid f) (n : ℕ) (x : E) :
    (1 + ‖x‖)^n * ‖f x‖ ≤ spn n f :=
  (hf.bound n).norm_bound x

theorem norm_le (hf : Rapid f) (n : ℕ) (x : E) : ‖f x‖ ≤ spn n f :=
  (hf.bound n).norm_le x

theorem spn_mono (hf : Rapid f) (hm : m ≤ n) : spn m f ≤ spn n f :=
  ((hf.bound n).lower hm).spn_le

theorem spn_le_iff (hf : Rapid f) : spn n f ≤ C ↔ SpBound n f C :=
  ⟨(hf.bound n).mono, SpBound.spn_le⟩

theorem pow_bound (hf : Rapid f) (hi : i ≤ n) (hk : k ≤ n) (x : E) :
    ‖x‖^k * ‖iteratedFDeriv ℝ i f x‖ ≤ spn n f :=
  le_trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k).trans
      (pow_le_pow_right₀ (by simp) hk)) (norm_nonneg _)) (hf.bound n i hi x)

theorem norm_iter_le (hf : Rapid f) (hi : i ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ spn n f := by
  simpa only [pow_zero, one_mul] using hf.pow_bound hi (Nat.zero_le _) x

protected def bundle (hf : Rapid f) : 𝓢(E, F) :=
  ⟨f, hf.smooth, fun k i => ⟨_, hf.pow_bound (le_max_right k i) (le_max_left k i)⟩⟩

@[simp] theorem coe_bundle (hf : Rapid f) : (hf.bundle : E → F) = f := rfl

theorem hasTemperateGrowth (hf : Rapid f) : Function.HasTemperateGrowth f :=
  hf.bundle.hasTemperateGrowth

theorem integrable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [μ.HasTemperateGrowth] (hf : Rapid f) :
    Integrable f μ := hf.bundle.integrable

theorem smooth_nat (hf : Rapid f) (i : ℕ) : ContDiff ℝ i f :=
  hf.smooth.of_le (WithTop.coe_le_coe.mpr le_top)

end Rapid

theorem rapid_of_schwartz (s : 𝓢(E, F)) : Rapid s :=
  ⟨s.smooth', fun n ↦ ⟨_, fun _ hi ↦ SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (n,n)) le_rfl hi s⟩⟩

theorem rapid_of_compact (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Rapid f :=
  rapid_of_schwartz (hc.toSchwartzMap hf)

theorem schwartz_seminorm_le_spn (s : 𝓢(E, F)) (hk : k ≤ n) (hi : i ≤ n) :
    SchwartzMap.seminorm ℝ k i s ≤ spn n s :=
  SchwartzMap.seminorm_le_bound ℝ k i s (spn_nonneg ..)
    ((rapid_of_schwartz s).pow_bound hi hk)

theorem spn_le_schwartz_seminorm (n : ℕ) (s : 𝓢(E, F)) :
    spn n s ≤ 2^n * ((Finset.Iic (n,n)).sup
      fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) s :=
  SpBound.spn_le (fun _ hi ↦ SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (n,n)) le_rfl hi s)

/-! ## Linearity -/

theorem rapid_zero : Rapid (0 : E → F) :=
  rapid_of_schwartz (0 : 𝓢(E, F))

@[simp] theorem spn_zero (n : ℕ) : spn n (0 : E → F) = 0 :=
  le_antisymm (SpBound.spn_le (fun _ _ x => by simp)) (spn_nonneg ..)

theorem Rapid.spn_eq_zero (hf : Rapid f) (n : ℕ) : spn n f = 0 ↔ f = 0 := by
  refine ⟨fun h => funext fun x => ?_, fun h => h ▸ spn_zero n⟩
  exact norm_le_zero_iff.mp ((hf.norm_le n x).trans h.le)

@[simp] theorem spn_neg (n : ℕ) (f : E → F) : spn n (-f) = spn n f := by
  simp only [spn, SpBound, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]

theorem spn_sub_comm (n : ℕ) (f g : E → F) : spn n (f - g) = spn n (g - f) := by
  rw [← spn_neg, neg_sub]

namespace Rapid

protected theorem add (hf : Rapid f) (hg : Rapid g) : Rapid (f + g) :=
  rapid_of_schwartz (hf.bundle + hg.bundle)

theorem spn_add (hf : Rapid f) (hg : Rapid g) (n : ℕ) :
    spn n (f + g) ≤ spn n f + spn n g := by
  apply SpBound.spn_le
  intro i hi x
  rw [iteratedFDeriv_add (hf.smooth_nat i) (hg.smooth_nat i), Pi.add_apply]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)) ?_
  rw [mul_add]
  exact add_le_add (hf.bound n i hi x) (hg.bound n i hi x)

protected theorem neg (hf : Rapid f) : Rapid (-f) :=
  rapid_of_schwartz (-hf.bundle)

protected theorem sub (hf : Rapid f) (hg : Rapid g) : Rapid (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem spn_sub (hf : Rapid f) (hg : Rapid g) (n : ℕ) :
    spn n (f - g) ≤ spn n f + spn n g := by
  simpa only [spn_neg, ← sub_eq_add_neg] using hf.spn_add hg.neg n

section

variable {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

protected theorem smul (hf : Rapid f) (r : 𝕜) : Rapid (r • f) :=
  rapid_of_schwartz (r • hf.bundle)

private theorem spn_smul_le (hf : Rapid f) (r : 𝕜) (n : ℕ) :
    spn n (r • f) ≤ ‖r‖ * spn n f := by
  apply SpBound.spn_le
  intro i hi x
  rw [iteratedFDeriv_const_smul_apply (hf.smooth_nat i).contDiffAt]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_smul_le ..) (by positivity)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.bound n i hi x) (norm_nonneg _)

theorem spn_smul (hf : Rapid f) (r : 𝕜) (n : ℕ) :
    spn n (r • f) = ‖r‖ * spn n f := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  apply le_antisymm (hf.spn_smul_le r n)
  have h := (hf.smul r).spn_smul_le r⁻¹ n
  rw [inv_smul_smul₀ hr, norm_inv] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hr)).mp h

end

end Rapid

variable {I : Type*}

theorem rapid_sum {f : I → E → F} {s : Finset I}
    (hf : ∀ i ∈ s, Rapid (f i)) : Rapid (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact rapid_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem rapid_sum' {f : I → E → F} {s : Finset I}
    (hf : ∀ i ∈ s, Rapid (f i)) : Rapid (fun x ↦ ∑ i ∈ s, f i x) := by
  simpa only [← Finset.sum_apply] using rapid_sum hf

theorem spn_sum {f : I → E → F} {s : Finset I}
    (hf : ∀ i ∈ s, Rapid (f i)) (n : ℕ) :
    spn n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, spn n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, spn_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h (j) (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    exact ((hf i (Finset.mem_insert_self ..)).spn_add (rapid_sum h) n).trans
      (add_le_add le_rfl (ih h))

namespace Rapid

theorem post (hf : Rapid f) (L : F →L[ℝ] G) : Rapid (fun x ↦ L (f x)) :=
  rapid_of_schwartz (SchwartzMap.postcompCLM L hf.bundle)

theorem spn_post (hf : Rapid f) (L : F →L[ℝ] G) (n : ℕ) :
    spn n (fun x ↦ L (f x)) ≤ ‖L‖ * spn n f := by
  apply SpBound.spn_le
  intro i hi x
  refine le_trans (mul_le_mul_of_nonneg_left
    (L.norm_iteratedFDeriv_comp_left (hf.smooth_nat i).contDiffAt le_rfl) (by positivity)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.bound n i hi x) (norm_nonneg _)

section conjugation

open scoped ComplexConjugate

protected theorem «conj» {f : E → ℂ} (hf : Rapid f) : Rapid (fun x ↦ conj (f x)) :=
  hf.post Complex.conjCLE.toContinuousLinearMap

private theorem spn_conj_le {f : E → ℂ} (hf : Rapid f) (n : ℕ) :
    spn n (fun x ↦ conj (f x)) ≤ spn n f := by
  have h : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  refine (hf.spn_post Complex.conjCLE.toContinuousLinearMap n).trans ?_
  exact mul_le_of_le_one_left (spn_nonneg ..) h

theorem spn_conj {f : E → ℂ} (hf : Rapid f) (n : ℕ) :
    spn n (fun x ↦ conj (f x)) = spn n f := by
  refine le_antisymm (hf.spn_conj_le n) ?_
  simpa only [starRingEnd_self_apply] using hf.conj.spn_conj_le n

end conjugation

end Rapid

/-! ## Derivatives -/

theorem SpBound.fderiv (h : SpBound (n+1) f C) : SpBound n (fderiv ℝ f) C := by
  intro i hi x
  rw [norm_iteratedFDeriv_fderiv]
  refine le_trans ?_ (h (i+1) (Nat.succ_le_succ hi) x)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (Nat.le_succ n)) (norm_nonneg _)

namespace Rapid

protected theorem fderiv (hf : Rapid f) : Rapid (fderiv ℝ f) :=
  ⟨hf.smooth.fderiv_right (by simp), fun n ↦ ⟨_, (hf.bound (n+1)).fderiv⟩⟩

theorem spn_fderiv (hf : Rapid f) (n : ℕ) :
    spn n (fderiv ℝ f) ≤ spn (n+1) f :=
  (hf.bound (n+1)).fderiv.spn_le

theorem fderiv_apply (hf : Rapid f) (v : E) : Rapid (fun x ↦ fderiv ℝ f x v) :=
  hf.fderiv.post (ContinuousLinearMap.apply ℝ F v)

theorem spn_fderiv_apply (hf : Rapid f) (v : E) (n : ℕ) :
    spn n (fun x ↦ fderiv ℝ f x v) ≤ ‖v‖ * spn (n+1) f := by
  refine (hf.fderiv.spn_post (ContinuousLinearMap.apply ℝ F v) n).trans ?_
  refine mul_le_mul ?_ (hf.spn_fderiv n) (spn_nonneg ..) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L ↦ ?_
  rw [mul_comm]; exact L.le_opNorm v

end Rapid

/-! ## Convergence -/

namespace RapLim

variable {a b : I → E → F} {l : Filter I}

protected theorem const (hf : Rapid f) : RapLim (fun _ ↦ f) l f :=
  ⟨hf, .of_forall (fun _ ↦ hf), fun n => by simpa only [sub_self, spn_zero] using
    (tendsto_const_nhds : Tendsto (fun _ ↦ (0:ℝ)) l _)⟩

theorem tendsto_apply (ha : RapLim a l f) (x : E) :
    Tendsto (fun i ↦ a i x) l (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (ha.tends 0)
  filter_upwards [ha.eventually] with i hi
  rw [norm_norm]
  exact (hi.sub ha.rapid).norm_le _ x

theorem unique [l.NeBot] (ha : RapLim a l f) (hb : RapLim a l g) : f = g :=
  funext fun x ↦ tendsto_nhds_unique (ha.tendsto_apply x) (hb.tendsto_apply x)

theorem congr (ha : RapLim a l f) (he : a =ᶠ[l] b) : RapLim b l f := by
  refine ⟨ha.rapid, ?_, fun n => (ha.tends n).congr' ?_⟩
  · filter_upwards [he, ha.eventually] with i hi hi'
    exact hi ▸ hi'
  · filter_upwards [he] with i hi
    rw [hi]

protected theorem add (ha : RapLim a l f) (hb : RapLim b l g) :
    RapLim (fun i ↦ a i + b i) l (f + g) := by
  refine ⟨ha.rapid.add hb.rapid, ?_, fun n ↦ ?_⟩
  · filter_upwards [ha.eventually, hb.eventually] with i hi hj using hi.add hj
  · have h := (ha.tends n).add (hb.tends n)
    rw [add_zero] at h
    refine squeeze_zero' (.of_forall (fun _ ↦ spn_nonneg ..)) ?_ h
    filter_upwards [ha.eventually, hb.eventually] with i hi hj
    rw [add_sub_add_comm]
    exact (hi.sub ha.rapid).spn_add (hj.sub hb.rapid) _

protected theorem neg (ha : RapLim a l f) : RapLim (fun i ↦ -a i) l (-f) := by
  refine ⟨ha.rapid.neg, ha.eventually.mono (fun _ h ↦ h.neg), fun n ↦ ?_⟩
  refine (ha.tends n).congr (fun i => ?_)
  rw [neg_sub_neg, spn_sub_comm]

protected theorem sub (ha : RapLim a l f) (hb : RapLim b l g) :
    RapLim (fun i ↦ a i - b i) l (f - g) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

end RapLim

/-! ## Operations -/

private theorem additive_sum {M : Type*} [AddCommGroup M] {T : (E → F) → M}
    (hT : ∀ ⦃u v⦄, Rapid u → Rapid v → T (u + v) = T u + T v)
    {a : I → E → F} {s : Finset I} (ha : ∀ i ∈ s, Rapid (a i)) :
    T (∑ i ∈ s, a i) = ∑ i ∈ s, T (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hT rapid_zero rapid_zero
    rw [add_zero] at h
    rw [Finset.sum_empty, Finset.sum_empty]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | insert i s hi ih =>
    have ha' := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
        hT (ha i (Finset.mem_insert_self ..)) (rapid_sum ha'), ih ha']

variable {J K : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {a : I → E → F} {l : Filter I}

namespace RapOp

variable {T : (E → F) → G → H}

theorem zero (hT : RapOp T) : T 0 = 0 := by
  simpa only [zero_smul] using hT.smul 0 rapid_zero

theorem neg (hT : RapOp T) (hf : Rapid f) : T (-f) = -T f := by
  simpa only [neg_one_smul] using hT.smul (-1) hf

theorem sub (hT : RapOp T) (hf : Rapid f) (hg : Rapid g) : T (f - g) = T f - T g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hT.add hf hg.neg, hT.neg hg]

theorem sum (hT : RapOp T) {s : Finset I} (ha : ∀ i ∈ s, Rapid (a i)) :
    T (∑ i ∈ s, a i) = ∑ i ∈ s, T (a i) := additive_sum hT.add ha

theorem comp {S : (J → K) → E → F} (hT : RapOp T) (hS : RapOp S) :
    RapOp (fun f ↦ T (S f)) where
  rapid _ hf := hT.rapid (hS.rapid hf)
  add _ _ hf hg := by rw [hS.add hf hg, hT.add (hS.rapid hf) (hS.rapid hg)]
  smul r _ hf := by rw [hS.smul r hf, hT.smul r (hS.rapid hf)]
  bound n := by
    obtain ⟨k,C,hC,h⟩ := hT.bound n
    obtain ⟨m,D,hD,h'⟩ := hS.bound k
    refine ⟨m,C*D,mul_pos hC hD, fun f hf => (h (hS.rapid hf)).trans ?_⟩
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h' hf) hC.le

theorem lim (hT : RapOp T) (ha : RapLim a l f) :
    RapLim (fun i ↦ T (a i)) l (T f) := by
  refine ⟨hT.rapid ha.rapid, ha.eventually.mono (fun _ h ↦ hT.rapid h), fun n ↦ ?_⟩
  obtain ⟨m,C,_,h⟩ := hT.bound n
  have e := (ha.tends m).const_mul C
  rw [mul_zero] at e
  refine squeeze_zero' (.of_forall (fun _ ↦ spn_nonneg ..)) ?_ e
  filter_upwards [ha.eventually] with i hi
  rw [← hT.sub hi ha.rapid]
  exact h (hi.sub ha.rapid)

theorem fam (hT : RapOp T) (ha : RapidFam a) :
    RapidFam (fun i ↦ T (a i)) := by
  refine ⟨fun i ↦ hT.rapid (ha.rapid i), fun n ↦ ?_⟩
  obtain ⟨m,C,hC,h⟩ := hT.bound n
  obtain ⟨D,hD⟩ := ha.bounded m
  exact ⟨C*D, fun i ↦ (h (ha.rapid i)).trans (mul_le_mul_of_nonneg_left (hD i) hC.le)⟩

end RapOp

namespace RapObs

variable {T : (E → F) → G}

theorem zero (hT : RapObs T) : T 0 = 0 := by
  simpa only [zero_smul] using hT.smul 0 rapid_zero

theorem neg (hT : RapObs T) (hf : Rapid f) : T (-f) = -T f := by
  simpa only [neg_one_smul] using hT.smul (-1) hf

theorem sub (hT : RapObs T) (hf : Rapid f) (hg : Rapid g) : T (f - g) = T f - T g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hT.add hf hg.neg, hT.neg hg]

theorem sum (hT : RapObs T) {s : Finset I} (ha : ∀ i ∈ s, Rapid (a i)) :
    T (∑ i ∈ s, a i) = ∑ i ∈ s, T (a i) := additive_sum hT.add ha

theorem comp {S : (J → K) → E → F} (hT : RapObs T) (hS : RapOp S) :
    RapObs (fun f ↦ T (S f)) where
  add _ _ hf hg := by rw [hS.add hf hg, hT.add (hS.rapid hf) (hS.rapid hg)]
  smul r _ hf := by rw [hS.smul r hf, hT.smul r (hS.rapid hf)]
  bound := by
    obtain ⟨k,C,hC,h⟩ := hT.bound
    obtain ⟨m,D,hD,h'⟩ := hS.bound k
    refine ⟨m,C*D,mul_pos hC hD, fun f hf => (h (hS.rapid hf)).trans ?_⟩
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h' hf) hC.le

theorem lim (hT : RapObs T) (ha : RapLim a l f) :
    Tendsto (fun i ↦ T (a i)) l (𝓝 (T f)) := by
  obtain ⟨m,C,_,h⟩ := hT.bound
  have e := (ha.tends m).const_mul C
  rw [mul_zero] at e
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall (fun _ ↦ norm_nonneg _)) ?_ e
  filter_upwards [ha.eventually] with i hi
  rw [← hT.sub hi ha.rapid]
  exact h (hi.sub ha.rapid)

end RapObs

theorem rapObs_eval (x : E) : RapObs (fun f : E → F ↦ f x) where
  add _ _ _ _ := rfl
  smul _ _ _ := rfl
  bound := ⟨0,1,zero_lt_one, fun _ hf => by rw [one_mul]; exact hf.norm_le 0 x⟩

theorem rapOp_id : RapOp (fun f : E → F ↦ f) where
  rapid _ hf := hf
  add _ _ _ _ := rfl
  smul _ _ _ := rfl
  bound n := ⟨n,1,zero_lt_one, fun _ _ => by rw [one_mul]⟩

theorem rapOp_post (L : F →L[ℝ] G) : RapOp (fun (f : E → F) x ↦ L (f x)) where
  rapid _ hf := hf.post L
  add _ _ _ _ := funext fun _ ↦ L.map_add _ _
  smul _ _ _ := funext fun _ ↦ L.map_smul _ _
  bound n := ⟨n, ‖L‖+1, by positivity, fun _ hf =>
    (hf.spn_post L n).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (spn_nonneg ..))⟩

theorem rapOp_fderiv : RapOp (fun f : E → F ↦ fderiv ℝ f) where
  rapid _ hf := hf.fderiv
  add _ _ hf hg := funext fun x ↦ fderiv_add (hf.differentiable x) (hg.differentiable x)
  smul r _ hf := funext fun x ↦ fderiv_const_smul (hf.differentiable x) r
  bound n := ⟨n+1,1,zero_lt_one, fun _ hf => by rw [one_mul]; exact hf.spn_fderiv n⟩

theorem rapOp_fderiv_apply (v : E) : RapOp (fun (f : E → F) x ↦ fderiv ℝ f x v) :=
  (rapOp_post (ContinuousLinearMap.apply ℝ F v)).comp rapOp_fderiv

end

open MeasureTheory
open scoped ContDiff FastInstances

/-! ## Cartesian conventions

For Fourier analysis we use `E` like `Fin n → ℝ` and products thereof,
with Lebesgue volume, sup norm, and also the Euclidean pairing. To use
general lemmas introduce `Cartesian E`: fixed continuous linear coordinates.
`CartesianVol E`: volume matches Lebesgue volume in these coordinates.
-/

class Cartesian (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Idx : Type
  [fin : Fintype Idx]
  coords : E ≃L[ℝ] Idx → ℝ
  pairing (x y : E) : ℝ
  pairing_eq (x y : E) : pairing x y = coords x ⬝ᵥ coords y

attribute [instance_reducible, instance] Cartesian.fin
export Cartesian (pairing pairing_eq)

class CartesianVol (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Cartesian E] [MeasureSpace E] : Prop where
  mp : MeasurePreserving (Cartesian.coords (E := E)) volume volume

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Cartesian E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Cartesian F]
    {ι : Type} [Fintype ι]

namespace Cartesian

instance : Cartesian (ι → ℝ) where
  Idx := ι
  coords := .refl ..
  pairing := dotProduct
  pairing_eq _ _ := rfl

instance : CartesianVol (ι → ℝ) := ⟨MeasurePreserving.id _⟩

instance : Cartesian ℝ where
  Idx := Unit
  coords := (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm
  pairing := (· * ·)
  pairing_eq x y := by rw [dotProduct, Fintype.sum_unique]; rfl

instance : CartesianVol ℝ := ⟨(volume_preserving_funUnique Unit ℝ).symm⟩

instance : Cartesian (E × F) where
  Idx := Idx E ⊕ Idx F
  coords := (coords.prodCongr coords).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ ↦ ℝ)).symm
  pairing x y := pairing x.1 y.1 + pairing x.2 y.2
  pairing_eq x y := by
    rw [pairing_eq, pairing_eq]
    conv => rhs; rw [dotProduct, Fintype.sum_sum_type]
    rfl

theorem coords_pi (x : ι → ℝ) : coords x = x := rfl
theorem coords_real (x : ℝ) (i : Unit) : coords x i = x := rfl
theorem coords_inl (x : E × F) (i : Idx E) : coords x (Sum.inl i) = coords x.1 i := rfl
theorem coords_inr (x : E × F) (i : Idx F) : coords x (Sum.inr i) = coords x.2 i := rfl

variable (E) in
theorem fd : FiniteDimensional ℝ E :=
  coords.symm.toLinearEquiv.finiteDimensional

variable [MeasureSpace E] [CartesianVol E] [BorelSpace E]

variable (E) in
theorem mp_symm : MeasurePreserving (coords (E := E)).symm volume volume :=
  MeasurePreserving.symm (coords (E := E)).toHomeomorph.toMeasurableEquiv CartesianVol.mp

variable (E) in
theorem haar : Measure.IsAddHaarMeasure (volume : Measure E) := by
  rw [← (mp_symm E).map_eq]
  let e := (coords (E := E)).symm
  exact Measure.isAddHaarMeasure_map volume e.toLinearMap.toAddMonoidHom
    e.continuous e.surjective e.toHomeomorph.map_cocompact.le

instance [MeasureSpace F] [CartesianVol F] [BorelSpace F] : CartesianVol (E × F) := by
  have := fd E; have := haar E
  have := fd F; have := haar F
  exact ⟨(volume_measurePreserving_sumPiEquivProdPi_symm _).comp
    ((CartesianVol.mp (E := E)).prod (CartesianVol.mp (E := F)))⟩

end Cartesian

/-! Optional instance shortcuts. `open scoped ADS.CartVolume`
allows e.g. `Rapid.integrable` on Cartesian products. -/

namespace CartVolume

variable [MeasureSpace E] [CartesianVol E] [BorelSpace E]

scoped instance (priority := 1001) : Measure.IsAddHaarMeasure (volume : Measure E) :=
  Cartesian.haar _

scoped instance (priority := 1001) : (volume : Measure E).HasTemperateGrowth :=
  have := Cartesian.fd E
  inferInstance

end CartVolume

theorem pairing_real (x y : ℝ) : pairing x y = x * y := rfl

theorem pairing_pi (x y : ι → ℝ) : pairing x y = x ⬝ᵥ y := rfl

theorem pairing_prod (x y : E × F) :
    pairing x y = pairing x.1 y.1 + pairing x.2 y.2 := rfl

theorem pairing_comm (x y : E) : pairing x y = pairing y x := by
  rw [pairing_eq, pairing_eq, dotProduct_comm]

theorem pairing_nonneg (x : E) : 0 ≤ pairing x x := by
  rw [pairing_eq, dotProduct]
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

@[simp] theorem pairing_self_eq_zero (x : E) : pairing x x = 0 ↔ x = 0 := by
  rw [pairing_eq, dotProduct_self_eq_zero, map_eq_zero_iff _ Cartesian.coords.injective]

@[simp] theorem pairing_zero (x : E) : pairing x 0 = 0 := by simp [pairing_eq]
@[simp] theorem zero_pairing (x : E) : pairing 0 x = 0 := by rw [pairing_comm, pairing_zero]

theorem pairing_add (x y z : E) : pairing x (y+z) = pairing x y + pairing x z := by
  simp only [pairing_eq, map_add, dotProduct_add]

theorem add_pairing (x y z : E) : pairing (x+y) z = pairing x z + pairing y z := by
  simp only [pairing_eq, map_add, add_dotProduct]

theorem pairing_smul (r : ℝ) (x y : E) : pairing x (r • y) = r * pairing x y := by
  simp only [pairing_eq, map_smul, dotProduct_smul, smul_eq_mul]

theorem smul_pairing (r : ℝ) (x y : E) : pairing (r • x) y = r * pairing x y := by
  simp only [pairing_eq, map_smul, smul_dotProduct, smul_eq_mul]

def pairingL : E →L[ℝ] E →L[ℝ] ℝ :=
  have := Cartesian.fd E
  LinearMap.toContinuousLinearMap <|
    LinearMap.toContinuousLinearMap.toLinearMap.comp <|
      LinearMap.mk₂ ℝ pairing add_pairing smul_pairing pairing_add pairing_smul

@[simp] theorem pairingL_apply (x y : E) : pairingL x y = pairing x y := rfl

namespace Cartesian

open Classical in
def unitVec (i : Idx E) : E := coords.symm (Pi.single i 1)

theorem coords_unitVec [DecidableEq (Idx E)] (i : Idx E) :
    coords (unitVec i) = Pi.single i 1 := by
  simp only [unitVec, ContinuousLinearEquiv.apply_symm_apply]
  congr
  exact Subsingleton.elim ..

theorem unitVec_pairing (i : Idx E) (x : E) : pairing (unitVec i) x = coords x i := by
  classical
  rw [pairing_eq, coords_unitVec, single_dotProduct, one_mul]

theorem sum_unitVec (x : E) : ∑ i, coords x i • unitVec i = x := by
  classical
  apply coords.injective
  simp only [map_sum, map_smul, coords_unitVec]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

end Cartesian

/-- Symmetric Fourier normalization. -/
def sftConst (X : Type) [AddCommMonoid X] [Module ℝ X] : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Module.finrank ℝ X

/-- Fourier convention on Cartesian spaces. -/
def SFT [MeasureSpace E] (f : E → ℂ) (ξ : E) : ℂ :=
  sftConst E * ∫ x, Complex.exp (-Complex.I * pairing ξ x) * f x

def iSFT [MeasureSpace E] (f : E → ℂ) (x : E) : ℂ := SFT f (-x)

/-! ## Complex square integral conventions -/

open scoped ComplexConjugate

/-- Raw inner product of complex functions (linear in the second slot). -/
def ip2 {X : Type} [MeasureSpace X] (f g : X → ℂ) : ℂ :=
  ∫ x, conj (f x) * g x

def norm2 {X : Type} [MeasureSpace X] (f : X → ℂ) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
