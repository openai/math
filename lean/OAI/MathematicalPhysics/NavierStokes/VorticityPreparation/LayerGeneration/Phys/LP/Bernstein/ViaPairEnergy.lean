module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.WeightedFrameEstimate
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.NormEstimates.Triangle


open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.LP.Bernstein

open Filter Set
open scoped Topology ContDiff FastVector

open scoped FastVorticity

variable {K : Type} [RCLike K] {p : TierBudgets} {n : ℕ} {s : Segment} {L : ℝ}
  {ν : ℝ → K} {v : Field (V 3 K)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedSpace K E] {u F : Field E}

/-- Viscous wind and regularity, allowing small imaginary drift. -/
structure Wind (p : TierBudgets) (n : ℕ) (s : Segment) (L : ℝ) (ν : ℝ → K)
    (v : Field (V 3 K)) : Prop where
  seg : s.Good
  period : L ∈ Icc (1 : ℝ) (p.tierBudget 280000)
  regν : BRCOn ν s.I
  diff : ∀ t ∈ s.I,
    ‖ν t - ((p.V⁻¹ ^ 2 : ℝ) : K)‖ ≤ p.V⁻¹ ^ 2 / p.tierBudget 159000
  reg : CxRPer (n + 1 : ℕ) L v s.I
  div : ∀ t ∈ s.I, coordDivergence (v t) = 0
  im : ∀ t ∈ s.I, ∀ x, ‖imVec K (v t x)‖ ≤ 2 * p.V⁻¹ / p.tierBudget 0

lemma Wind.Lpos (h : Wind p n s L ν v) : 0 < L := zero_lt_one.trans_le h.period.1

lemma Wind.down (h : Wind p n s L ν v) {m} (hm : m ≤ n) :
    Wind p m s L ν v := { h with
  reg := h.reg.of_le (by exact_mod_cast Nat.succ_le_succ hm) }

/-- Inhomogeneous passive row (field u with source F). -/
structure Row (p : TierBudgets) (n : ℕ) (s : Segment) (L : ℝ) (ν : ℝ → K)
    (v : Field (V 3 K)) (F u : Field E) : Prop where
  wind : Wind p n s L ν v
  reg : CxPer (n + 2 : ℕ) L u s.I
  force : CxRPer n L F s.I
  eqn : Passive ν v F u s.I

namespace Row

variable (h : Row p n s L ν v F u)
include h

lemma down {m} (hm : m ≤ n) : Row p m s L ν v F u := {
  wind := h.wind.down hm
  reg := h.reg.of_le (by exact_mod_cast Nat.add_le_add_right hm 2)
  force := h.force.of_le (by exact_mod_cast hm)
  eqn := h.eqn }

lemma restrict {s' : Segment} (hs : s'.Good) (hsub : s'.I ⊆ s.I) :
    Row p n s' L ν v F u where
  wind := ⟨hs, h.wind.period, h.wind.regν.mono hsub, fun t ht => h.wind.diff t (hsub ht),
    h.wind.reg.mono hsub, fun t ht => h.wind.div t (hsub ht), fun t ht => h.wind.im t (hsub ht)⟩
  reg := h.reg.mono hsub
  force := h.force.mono hsub
  eqn := h.eqn.trEq.mono hsub

private lemma regR : CxRPer (n + 2 : ℕ) L u s.I :=
  h.reg.cxRPer h.wind.Lpos isCompact_Icc

private lemma rhs : CxRPer n L
    (fun t x => ν t • coordLaplacian (u t) x - advect (v t) (u t) x + F t x) s.I :=
  IsTransport.advect.rhs h.wind.Lpos h.wind.regν h.wind.reg h.regR h.force
    (by simp) (by simp)

private lemma track : Track s L u :=
  let h0 := h.down (Nat.zero_le _)
  ⟨h0.reg.of_le (by decide), _, limited h.wind.Lpos h0.rhs, h.eqn⟩

end Row

/-- Take one spatial derivative. -/
lemma Row.partial [CompleteSpace E] (h : Row p (n + 1) s L ν v F u) (i) :
    Row p n s L ν v
      (fun t x => partialDeriv i (F t) x - advect (partialDeriv i (v t)) (u t) x)
      (fun t => partialDeriv i (u t)) := by
  have hL := h.wind.Lpos
  refine ⟨h.wind.down n.le_succ, h.reg.lin hL (.partialDeriv ℝ i) (by simp; exact le_rfl), ?_, ?_⟩
  · have hv : CxRPer (n + 1 : ℕ) L (fun t => partialDeriv i (v t)) s.I :=
      h.wind.reg.lin hL (.partialDeriv ℝ i) (by simp)
    exact (h.force.lin hL (.partialDeriv ℝ i) (by simp)).sub
      (hv.bil h.regR hL .advect (by simp) (by simp)) hL
  · have g := h.down (show 1 ≤ _ by omega)
    refine (HasDtR.lin g.eqn.trEq.hasDtR hL (.partialDeriv ℝ i) (g.reg.of_le (by decide)) g.rhs).congr
      (fun _ _ => rfl) ?_
    intro t ht
    have hu := (g.reg.slice t ht).smooth
    have hv := (g.wind.reg.slice t ht).smooth
    ext x
    have hq := (contDiff_coordLaplacian hu (by decide)).differentiable one_ne_zero x
    have hd := hq.const_smul (ν t)
    have ha := (contDiff_advect hv hu (by decide)).differentiable (by decide) x
    have hf := (g.force.slice t ht).smooth.differentiable (by decide) x
    beta_reduce
    rw [partialDeriv_add i
      (by exact hd.sub ha) hf, partialDeriv_sub i (by exact hd) ha, partialDeriv_const_smul, partialDeriv_coordLaplacian i hu.contDiffAt,
      partialDeriv_advect i (hv.differentiable (by decide) x) (hu.of_le (by decide)).contDiffAt]
    abel

/-- Scale by an affine function of time. -/
private lemma Row.rescale (h : Row p n s L ν v F u)
    (c : ℝ → ℝ) (d : ℝ) (hc : ∀ t, HasDerivAt c d t) :
    Row p n s L ν v (fun t x => c t • F t x + d • u t x)
      (fun t x => c t • u t x) := by
  have hL := h.wind.Lpos
  have hr : ContinuousOn c s.I := fun t _ => (hc t).continuousAt.continuousWithinAt
  refine ⟨h.wind, h.reg.smul_time hr,
    (h.force.smul_time (.of_continuousOn hr isCompact_Icc) hL).add
      ((h.regR.of_le (by simp)).smul_time (.const d) hL) hL, ?_⟩
  intro x
  refine ⟨hr.smul (h.eqn x).cont, fun t ht => ?_⟩
  refine ((hc t).hasDerivWithinAt.smul ((h.eqn x).deriv t ht)).congr_deriv ?_
  beta_reduce
  rw [coordLaplacian_const_smul, smul_comm (ν t)]
  simp only [advect, partialDeriv_const_smul, smul_comm _ (c t), ← Finset.smul_sum]
  simp only [smul_add, smul_sub]
  abel

open Energy

private lemma adv_le {u : R3 → E} {x M} (h : ∀ i, ‖partialDeriv i u x‖ ≤ M) (v : R3 → V 3 K) :
    ‖advect v u x‖ ≤ 3 * ‖v x‖ * M := by
  refine (norm_sum_le_of_le _ (n := fun _ => ‖v x‖ * M)
    (fun i _ => ?_)).trans ?_
  · pay [h i, PiLp.norm_apply_le (v x) i]
  · simp [mul_assoc]

/-- Test this row. Given a vector-valued flux g in direction i, pay
for g itself in diffusion, only F − (1/V)∂ᵢg in reaction. -/
private lemma Row.flux (h : Row p n s L ν v F u) {t}
    (ht : t ∈ Ico s.a s.b) (i : Fin 3) {g : R3 → E} (hg : SpatiallyPeriodic 1 L g) :
    ∃ J, (∀ j, SpatiallyPeriodic 1 L (J j)) ∧
      ∀ x A, Amplitude p.V⁻¹ u t x A →
        ‖g x‖ ≤ A / p.tierBudget 1001 →
        ‖F t x - p.V⁻¹ • partialDeriv i g x‖ ≤ 1e-20 * A →
        Budget (bankRoom p 500) p.V⁻¹ u J t x (drift (v t) x) A := by
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨d, he, hd⟩ := Lens.diff_factor (p := p) (σ := p.V⁻¹) (ν := ν t) (c := 1)
    (by rw [Algebra.smul_def, mul_one]; exact h.wind.diff t ht')
  let j₀ j x := d • p.V⁻¹ • partialDeriv j (u t) x
  let e : Fin 3 → ℝ := fun j => if j = i then 1 else 0
  have hj (j) : SpatiallyPeriodic 1 L (j₀ j) :=
    ((((h.down (Nat.zero_le _)).reg.slice t ht').lin h.wind.Lpos
      (.partialDeriv ℝ j) (by decide)).smul p.V⁻¹).smul d
  refine ⟨_, fun j => (hj j).add (hg.smul (e j)), ?_⟩
  intro x A hu hs hf
  have hA := (norm_nonneg _).trans hu.field
  constructor
  · intro j
    rw [add_sub_right_comm]
    unfold j₀
    rw [show ∀ y : E, d • y - y = (d - 1) • y from fun y => by rw [sub_smul, one_smul]]
    payfund [hd, hA, hu.grad j, hs, show ‖e j‖ ≤ 1 by unfold e; split <;> simp,
      show (bankRoom p 500).q = (8e6 * p.tierBudget 500)⁻¹ by rfl]
  · have hdv (j) : p.V⁻¹ • partialDeriv j (fun x => j₀ j x + e j • g x) x =
        ν t • partialDeriv j (partialDeriv j (u t)) x + p.V⁻¹ • e j • partialDeriv j g x := by
      rw [partialDeriv_add j ((hj j).smooth.differentiable one_ne_zero x)
        ((hg.smul (e j)).smooth.differentiable one_ne_zero x)]
      unfold j₀
      rw [partialDeriv_const_smul, partialDeriv_const_smul, partialDeriv_const_smul, smul_add, he,
        smul_comm d, smul_assoc, smul_assoc]
    simp_rw [hdv, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [show ∑ j, e j • partialDeriv j g x = partialDeriv i g x by simp [e, ite_smul]]
    rw [swept h.eqn.trEq.hasDtR ht, ← coordLaplacian]
    rw [show ν t • coordLaplacian (u t) x - advect (v t)
      (u t) x + F t x + advect (drift (v t)) (u t) x -
        (ν t • coordLaplacian (u t) x + p.V⁻¹ • partialDeriv i g x) =
        F t x - p.V⁻¹ • partialDeriv i g x - advect (mist (v t)) (u t) x by
      unfold mist; rw [advect_sub_left, advect_ofRealVec]; abel]
    have hb (j) : ‖partialDeriv j (u t) x‖ ≤ p.V * A := by payfund [hu.grad j]
    refine (real_inner_le_norm ..).trans ?_
    payfund [hu.field, hA, hf, adv_le hb (mist (v t)), mist_le (v t) x, h.wind.im t ht' x]

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : R3 → X} {A B : ℝ}

/-- Short for global jet bound at viscosity length. -/
abbrev J (p : TierBudgets) (n : ℕ) (f : R3 → X) (A : ℝ) :=
  JetBoundOn n 1 p.V⁻¹ f univ A

lemma J.norm (h : J p n f A) (x) : ‖f x‖ ≤ A := (h x trivial).norm_le

@[scoped trop_rule] lemma cost (p : TierBudgets) (n) :
    pdCost n 1 p.V⁻¹ = (n + 1 : ℝ) * p.V := by simp [pdCost]

lemma J.partial (h : J p (n + 1) f A) (i) :
    J p n (partialDeriv i f) (pdCost n 1 p.V⁻¹ * A) :=
  h.partialDeriv i (by payfund [])

lemma J.column {w : R3 → V 3 K} (h : J p n (jacobian w) A) (i) :
    J p n (partialDeriv i w) A := by
  rw [show partialDeriv i w = fun y => jacobian w y
    (unitVec i) from funext fun y => (jacobian_unitVec ..).symm]
  intro y hy
  exact (h y hy).map_of_le_one
    ((ContinuousLinearMap.apply K _ (unitVec i)).restrictScalars ℝ)
    (opNorm_le_one_iff.mpr (fun A => norm_column_le A i))

/-- Reassemble next jet from partial derivatives. -/
lemma J.next (hc : ContDiff ℝ (n + 1 : ℕ) f) (h : ∀ x, ‖f x‖ ≤ A)
    (hd : ∀ i, J p n (partialDeriv i f) B) :
    J p (n + 1) f (A + p.V⁻¹ * (3 * B)) := by
  intro x _
  have hd' := JetBoundAt.d_of_partialDeriv (fun i => hd i x trivial)
  refine (hd'.of_fderiv hc.contDiffAt).weaken ?_
  rw [max_eq_right (by payfund [])]
  push_cast; gcongr; exact h x

lemma J.base (hc : Continuous f) (h : ∀ x, ‖f x‖ ≤ A) : J p 0 f A :=
  fun x _ => ⟨(contDiff_zero.mpr hc).contDiffAt, by simpa using h x⟩

end

/-- Inputs at a given time. B prices field, G prices strain. Need two
orders higher on field as well, but with poor budget. -/
structure Pack (p : TierBudgets) (n : ℕ) (v : Field (V 3 K)) (F u : Field E) (G B t : ℝ) : Prop where
  jac : J p n (jacobian (v t)) G
  force : J p n (F t) (G * B)
  value : J p n (u t) B
  crude : J p (n + 2) (u t) (p.tierBudget 299500 * B)

variable {G B : ℝ}

/-- Price differentiated row, allowing fixed loss (besides inverse radius). -/
lemma Pack.partial {t} (h : Pack p (n + 1) v F u G B t)
    (hG : 1 ≤ G) (hB : 0 < B) (hn : (n : ℝ) ≤ p.tierBudget 0) (i) :
    Pack p n v
      (fun t x => partialDeriv i (F t) x - advect (partialDeriv i (v t)) (u t) x)
      (fun t => partialDeriv i (u t)) G (p.tierBudget 1 * p.V * B) t := by
  refine ⟨h.jac.order n.le_succ, ((h.force.partial i).sub
    (((h.jac.column i).order n.le_succ).advect h.value (by payfund []))).weaken ?_,
    (h.value.partial i).weaken ?_, (h.crude.partial i).weaken ?_⟩
  · push_cast; payfund [hn, hG, hB]
  · payfund [hn, hB]
  · rw [cost]
    push_cast
    payfund [hn, hB]

variable [CompleteSpace E]

/-- From sup bounds gain one derivative after cooldown.
Run pair test on row and derivative multiplied by time-since-start. -/
private lemma Row.gradient (h : Row p 1 s L ν v F u)
    (len : (p.tierBudget 120001)⁻¹ ≤ s.b - s.a)
    (hG : 1 ≤ G) (hB : 0 < B)
    (hp : ∀ t ∈ s.I, Pack p 0 v F u G B t) (i x) :
    ‖partialDeriv i (u s.b) x‖ ≤ p.tierBudget 120002 * p.V * G ^ 2 * B := by
  let c := (p.tierBudget 1002 * G * B)⁻¹
  let d := (p.V * p.tierBudget 1003 * G ^ 2 * B)⁻¹
  let e t := (t - s.a) * d
  have hs := h.wind.seg
  have he (t) (ht : t ∈ s.I) : |e t| ≤ d := by
    have ha : 0 ≤ t - s.a := sub_nonneg.mpr ht.1
    have hb : t - s.a ≤ 1 := (sub_le_self _ hs.lo).trans (ht.2.trans hs.hi)
    unfold e
    payfund [ha, hb, hG, hB]
  have hf := h.rescale (fun _ => c) 0 (fun t => hasDerivAt_const t c)
  have hg := (h.partial i).rescale e d (fun t => by
    simpa using ((hasDerivAt_id' t).sub_const s.a).mul_const d)
  suffices ‖e s.b • partialDeriv i (u s.b) x‖ ≤ 1 by unfold e at this; payfund [this, len, hG, hB]
  have hL : L ∈ Icc (bankRoom p 500).M⁻¹ (bankRoom p 500).M := by
    change L ∈ Icc (p.bond 500)⁻¹ (p.bond 500)
    constructor <;> payfund [h.wind.period.1, h.wind.period.2]
  refine (pair_bound (σ := p.V⁻¹) hs hL ⟨hf.track, ?_, ?_⟩ ⟨hg.track, ?_, ?_⟩ ?_
    s.b ⟨hs.le, le_rfl⟩ x).2
  · intro y
    payfund [hG, hB, (hp s.a ⟨le_rfl, hs.le⟩).value.norm y]
  · intro _ t ht y j
    rw [partialDeriv_const_smul]
    have hj := ((hp _ (Ico_subset_Icc_self ht)).crude.partial j).norm y
    norm_num [cost] at hj
    payfund [hG, hB, hj, show (bankRoom p 500).M = p.bond 500 from rfl]
  · intro y
    simp [e]
  · intro _ t ht y j
    rw [partialDeriv_const_smul]
    have hj := (((hp _ (Ico_subset_Icc_self ht)).crude.partial i).partial j).norm y
    norm_num [cost] at hj
    payfund [he _ (Ico_subset_Icc_self ht), hG, hB, hj, show (bankRoom p 500).M = p.bond 500 from rfl]
  · intro t ht
    have ht' := Ico_subset_Icc_self ht
    -- First row source c F paying directly; second row e ∂ᵢF goes in flux.
    obtain ⟨J, hJ, hj⟩ := hf.flux ht i .zero
    obtain ⟨K', hK, hk⟩ := hg.flux ht i ((h.force.slice t ht').smul (p.V * e t))
    obtain ⟨hv, hz⟩ := drift_ok ((h.wind.reg.slice t ht').of_le (by decide)) (h.wind.div t ht')
    refine ⟨_, J, K', hv, hz, hJ, hK, ?_⟩
    intro y A hA h₁ h₂
    have hb := (hp t ht').force.norm y
    have he' := he t ht'
    refine ⟨hj y A h₁ (by payfund [hA]) ?_, hk y A h₂ (by payfund [hA, hB, hG, he', hb]) ?_⟩
    · simp only [partialDeriv_const, smul_zero, sub_zero, zero_smul, add_zero]
      payfund [hA, hG, hB, hb]
    · rw [partialDeriv_const_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ (p.pos 250000).ne',
        one_mul, smul_sub, add_sub_right_comm, sub_sub_cancel_left]
      -- Remaining second-row forcing: drift commutator and d ∂ᵢu.
      -- Price derivatives of u from first row dissipation.
      have hu (j) : ‖partialDeriv j (u t) y‖ ≤ p.V * A / c := by
        have h₀ := h₁.grad j
        rw [partialDeriv_const_smul] at h₀
        payfund [hA, hG, hB, h₀]
      payfund [hA, hG, hB, he', hu i, adv_le hu
        (partialDeriv i (v t)), ((hp t ht').jac.column i).norm y]

/-- Exponential per derivative. -/
def loss (p : TierBudgets) (n : ℕ) := p.tierBudget 121000 ^ (n + 1)

@[scoped trop_rule] lemma loss_min (p : TierBudgets) (n) :
    Tropical.Trop.Trigger (loss p n) (p.tierBudget 121000 ≤ loss p n) :=
  le_self_pow₀ (by payfund []) (by omega)

lemma loss_succ (p : TierBudgets) (n) :
    loss p (n + 1) = loss p n * p.tierBudget 121000 :=
  pow_succ ..

/-- Gain from order n to n+1 in one step, for fixed order
(reinserted costs are allowed to grow with n). -/
lemma Row.gain (h : Row p (n + 1) s L ν v F u)
    (len : (p.tierBudget 120001)⁻¹ ≤ s.b - s.a)
    (hG : 1 ≤ G) (hB : 0 < B)
    (hp : ∀ t ∈ s.I, Pack p n v F u G B t) (hn : (n : ℝ) ≤ p.tierBudget 0) :
    J p (n + 1) (u s.b) (loss p n * G ^ 2 * B) := by
  induction n generalizing u F B with
  | zero =>
    have hb : s.b ∈ s.I := ⟨h.wind.seg.le, le_rfl⟩
    have hu := (h.reg.slice _ hb).smooth
    refine (J.next (hu.of_le (by decide)) (hp _ hb).value.norm
      (fun i => J.base (contDiff_partialDeriv hu i (show (1 : ℕ∞ω) + 1 ≤ _ by decide)).continuous
        (h.gradient len hG hB hp i))).weaken ?_
    payfund [hG, hB]
  | succ n ih =>
    have hb : s.b ∈ s.I := ⟨h.wind.seg.le, le_rfl⟩
    have hn' : (n : ℝ) ≤ p.tierBudget 0 := (Nat.cast_le.mpr n.le_succ).trans hn
    refine (J.next ((h.reg.slice _ hb).smooth.of_le (by simp)) (hp _ hb).value.norm
      (fun i => ih (h.partial i)
        (by payfund [hB]) (fun t ht => (hp t ht).partial hG hB hn' i) hn')).weaken ?_
    payfund [hG, hB, loss_succ p n]

end VorticityPreparation.LayerGeneration.Phys.LP.Bernstein

end

end OAI.MathematicalPhysics.NavierStokes
