module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
public import OAI.Analysis.Fourier.RectangularTorus.Integral
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton

/-! # Transport-diffusion equations

`TransportEquation B` is the common form of `VorticityEquation`, `Impulses` and `Passive`, using an abstract Lie
derivative `B`. We give basic operations and regularity of the right-hand side.

Examples:
* `IncompressibleFlow.Vorticity.VorticityEquation.zero`, `IncompressibleFlow.Vorticity.VorticityEquation.add`, `IncompressibleFlow.Vorticity.VorticityEquation.add_hom` (the last for homogeneous equations)
* `IncompressibleFlow.Vorticity.VorticityEquation.difference` for comparisons of chambers
* `IncompressibleFlow.Vorticity.BUCLin.biotSavart`, `IncompressibleFlow.Vorticity.CxRPer.induced` for the chamber velocity
* `IncompressibleFlow.Vorticity.Impulses.curl`, `IncompressibleFlow.Vorticity.Passive.grad`: exterior derivative intertwines Lie transports

We first justify differentiating time histories in BUC, under the corresponding `CxRPer`
assumption (see `IncompressibleFlow.Vorticity.HasDtR.hasDerivR_toBUC`). This allows us to commute time differentiation
with any `BUCLin` operation (`IncompressibleFlow.Vorticity.HasDtR.lin`).

Also `IncompressibleFlow.Vorticity.samplePair.time` (time derivative of a pairing).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff NormEstimates.FastNormed FastVector

namespace Vorticity

open scoped FastVorticity

/-! ## Differentiating into BUC -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

variable {k : ℕ}

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U G : ℝ → BUC k X E}

theorem HasDerivR.hasDtR {I : Set ℝ} (h : HasDerivR U G I) :
    HasDtR (fun t => ⇑(U t)) (fun t => ⇑(G t)) I :=
  fun x => h.map (BUC.evalCLM ℝ x)

variable [CompleteSpace E]

theorem HasDtR.hasDerivR
    (hu : HasDtR (fun t => ⇑(U t)) (fun t => ⇑(G t)) (Icc a b))
    (hg : BRCOn G (Icc a b)) :
    HasDerivR U G (Icc a b) := by
  obtain ⟨V, hV, e⟩ := hg.exists_primitive (U a)
  refine hV.congr (fun _ ht => ?_) (eqOn_refl ..)
  ext x
  exact (hu x).eqOn_of_same_deriv (HasDerivR.hasDtR hV x)
    (eqOn_refl ..) (DFunLike.congr_fun e.symm x) ht

end

variable {d : ℕ} {L : ℝ} {u g : ℝ → V d → E}

theorem HasDtR.hasDerivR_toBUC [CompleteSpace E]
    (hu : HasDtR u g (Icc a b)) (hc : CxPer k L u (Icc a b))
    (hg : CxRPer k L g (Icc a b)) (hL : 0 < L) :
    HasDerivR (fun t => toBUC k (u t)) (fun t => toBUC k (g t)) (Icc a b) :=
  HasDtR.hasDerivR (hu.congr (hc.coe_toBUC hL) (hg.coe_toBUC hL)) (hg.brcOn_toBUC hL)

/-! ## Commutation -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {𝕜 : Type} [RCLike 𝕜]

theorem HasDtR.functional [CompleteSpace E] (hu : HasDtR u g (Icc a b))
    (hc : CxPer k L u (Icc a b)) (hg : CxRPer k L g (Icc a b)) (hL : 0 < L)
    (T : BUC k (V d) E →L[ℝ] F) (A : (V d → E) → F) (he : ∀ f, T f = A ⇑f) :
    HasDerivR (fun t => A (u t)) (fun t => A (g t)) (Icc a b) := by
  refine ((HasDtR.hasDerivR_toBUC hu hc hg hL).map T).congr (fun t ht => ?_) (fun t ht => ?_)
  · simp only [he, hc.coe_toBUC hL t ht]
  · simp only [he, hg.coe_toBUC hL t ht]

theorem HasDtR.lin [CompleteSpace E] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {D : (V d → E) → V d → F} (hu : HasDtR u g (Icc a b)) (hL : 0 < L)
    (h : BUCLin 𝕜 k D) (hc : CxPer k L u (Icc a b)) (hg : CxRPer k L g (Icc a b)) :
    HasDtR (fun t => D (u t)) (fun t => D (g t)) (Icc a b) := by
  intro x
  exact HasDtR.functional hu (hc.of_le (by simp)) (hg.of_le (by simp)) hL
    (((BUC.evalCLM 𝕜 x).comp (h.lift 0)).restrictScalars ℝ) (fun f => D f x) (fun _ => rfl)

theorem BUC.norm_perAvg_le (hL : 0 < L) (f : BUC k (V d) E) :
    ‖perAvg L ⇑f‖ ≤ ‖f‖ :=
  norm_perAvg_le_const hL (fun x _ => f.norm_apply_le x)

section

variable (𝕜) [NormedSpace 𝕜 E]

def BUC.perAvgCLM (hL : 0 < L) : BUC k (V d) E →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun f => perAvg L ⇑f
      map_add' := fun f g => perAvg_add (continuous_integrableOn_perBox (hf := f.continuous) L)
        (continuous_integrableOn_perBox (hf := g.continuous) L)
      map_smul' := fun c f => perAvg_smul L c ⇑f }
    1 (fun f => (BUC.norm_perAvg_le (f := f) hL).trans (one_mul _).ge)

@[simp] theorem BUC.perAvgCLM_apply (hL : 0 < L) (f : BUC k (V d) E) :
    perAvgCLM 𝕜 hL f = perAvg L ⇑f := rfl

end

theorem HasDtR.perAvg [CompleteSpace E] (hu : HasDtR u g (Icc a b)) (hL : 0 < L)
    (hc : CxPer 0 L u (Icc a b)) (hg : CxRPer 0 L g (Icc a b)) :
    HasDerivR (fun t => perAvg L (u t)) (fun t => perAvg L (g t)) (Icc a b) :=
  HasDtR.functional hu (k := 0) hc hg hL (BUC.perAvgCLM ℝ hL) _ (fun _ => rfl)

namespace samplePair

variable {m m' : ℝ → R3 → V 3 𝕜}

theorem time {J J' : ℝ → R3 → V 3 𝕜} (hL : 0 < L)
    (hm : CxPer 0 L m (Icc a b)) (hm' : CxRPer 0 L m' (Icc a b))
    (dm : HasDtR m m' (Icc a b))
    (hj : CxPer 0 L J (Icc a b)) (hj' : CxRPer 0 L J' (Icc a b))
    (dj : HasDtR J J' (Icc a b)) :
    HasDerivR (fun t => samplePair L (m t) (J t))
      (fun t => samplePair L (m' t) (J t) + samplePair L (m t) (J' t)) (Icc a b) := by
  let T : BUC 0 R3 𝕜 →L[ℝ] 𝕜 := L ^ 3 • BUC.perAvgCLM ℝ hL
  let X := BUC 0 R3 (V 3 𝕜)
  let B : X →L[ℝ] X →L[ℝ] BUC 0 R3 𝕜 :=
    BUC.bilinCLM ((dotCLM 𝕜).bilinearRestrictScalars ℝ)
  have e (x y) : T (B x y) = samplePair L x y :=
    (integral_perBox_eq hL (fun z => dot (x z) (y z))).symm
  have h := (HasDtR.hasDerivR_toBUC dm hm hm' hL).bilin (HasDtR.hasDerivR_toBUC dj hj hj' hL) B
  refine (h.map T).congr ?_ ?_ <;> intro t ht <;>
    dsimp only [X] at e B ⊢ <;>
    simp only [map_add, e, hm.coe_toBUC hL t ht, hm'.coe_toBUC hL t ht,
      hj.coe_toBUC hL t ht, hj'.coe_toBUC hL t ht]

theorem time_left {J : R3 → V 3 𝕜} (hL : 0 < L)
    (hm : CxPer 0 L m (Icc a b)) (hm' : CxRPer 0 L m' (Icc a b))
    (dm : HasDtR m m' (Icc a b))
    (hj : SpatiallyPeriodic 0 L J) :
    HasDerivR (fun t => samplePair L (m t) J) (fun t => samplePair L (m' t) J) (Icc a b) := by
  simpa [samplePair] using time hL hm hm' dm hj.cxPer .zero (.const _ _)

end samplePair

end

/-! ## Basic algebra -/

section

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- Lie transport of the form “advection + fixed bilinear stretching term”.
Unlike `IsTrAdv`, the stretching operator is hidden. -/
def IsTransport (B : (V d → V d 𝕜) → (V d → E) → V d → E) : Prop :=
  ∃ Z, IsTrAdv B Z

variable {B : (V d → V d 𝕜) → (V d → E) → V d → E}

theorem IsTransport.bucBil (h : IsTransport B) : BUCBil 𝕜 1 1 B :=
  let ⟨_, h⟩ := h
  (IsTrAdv.bucBil h)

theorem IsTransport.lieOne : IsTransport (lieOne (𝕜 := 𝕜) (d := d)) := ⟨_, lieOne_op⟩

theorem IsTransport.lieTwo : IsTransport (lieTwo (𝕜 := 𝕜) (d := d)) := ⟨_, lieTwo_op⟩

theorem IsTransport.advect : IsTransport (advect (𝕜 := 𝕜) (d := d) (E := E)) := ⟨_, advect_op⟩

variable {I : Set ℝ} {ν ν' : ℝ → 𝕜}
variable {v v' : ℝ → V d → V d 𝕜} {F F' u u' : ℝ → V d → E}

namespace TransportEquation

theorem congr_F (h : TransportEquation B ν v F u I) (hF : EqOn F' F I) :
    TransportEquation B ν v F' u I :=
  h.congr (fun _ _ => rfl) (fun _ _ => rfl) hF (fun _ _ => rfl)

theorem zero (hB : IsTransport B) : TransportEquation B ν v 0 0 I := by
  obtain ⟨_, hB⟩ := hB
  refine (HasDtR.const 0 I).congr (fun _ _ => rfl) (fun t _ => funext fun x => ?_)
  simp [coordLaplacian_zero, hB.zero_right]

theorem add (h : TransportEquation B ν v F u I) (h' : TransportEquation B ν v F' u' I)
    (hB : IsTransport B)
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t)) (hu' : ∀ t ∈ I, ContDiff ℝ 2 (u' t)) :
    TransportEquation B ν v (fun t x => F t x + F' t x) (fun t x => u t x + u' t x) I := by
  obtain ⟨_, hB⟩ := hB
  refine (h.hasDtR.add h'.hasDtR).congr (fun _ _ => rfl) (fun t ht => funext fun x => ?_)
  have hf := (hu t ht).contDiffAt (x := x)
  have hg := (hu' t ht).contDiffAt (x := x)
  simp only [Pi.add_apply]
  rw [coordLaplacian_add hf hg, hB.add_right _ (hf.differentiableAt (by decide))
    (hg.differentiableAt (by decide)), smul_add]
  abel

theorem const_smul (h : TransportEquation B ν v F u I) (hB : IsTransport B) (c : 𝕜) :
    TransportEquation B ν v (fun t x => c • F t x) (fun t x => c • u t x) I := by
  obtain ⟨_, hB⟩ := hB
  refine (h.hasDtR.map (c • ContinuousLinearMap.id ℝ E)).congr
    (fun _ _ => rfl) (fun t _ => funext fun x => ?_)
  simp [coordLaplacian_const_smul, hB.const_smul_right, smul_add, smul_sub, smul_comm (ν t) c]

theorem neg (h : TransportEquation B ν v F u I) (hB : IsTransport B) :
    TransportEquation B ν v (fun t x => -F t x) (fun t x => -u t x) I := by
  simpa only [neg_one_smul] using h.const_smul hB (-1)

theorem sub (h : TransportEquation B ν v F u I) (h' : TransportEquation B ν v F' u' I)
    (hB : IsTransport B)
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t)) (hu' : ∀ t ∈ I, ContDiff ℝ 2 (u' t)) :
    TransportEquation B ν v (fun t x => F t x - F' t x) (fun t x => u t x - u' t x) I := by
  simp only [sub_eq_add_neg]
  exact h.add (h'.neg hB) hB hu (fun t ht => (hu' t ht).neg)

theorem change_coeff (h : TransportEquation B ν' v' F u I) (hB : IsTransport B) (ν : ℝ → 𝕜)
    (hv : ∀ t ∈ I, ContDiff ℝ 1 (v t)) (hv' : ∀ t ∈ I, ContDiff ℝ 1 (v' t)) :
    TransportEquation B ν v (fun t x => F t x + B (v t - v' t)
      (u t) x - (ν t - ν' t) • coordLaplacian (u t) x) u I := by
  obtain ⟨_, hB⟩ := hB
  refine h.hasDtR.congr (fun _ _ => rfl) (fun t ht => funext fun x => ?_)
  dsimp
  rw [sub_smul, hB.sub_left_pi ((hv _ ht).differentiable (by decide) x)
    ((hv' _ ht).differentiable (by decide) x)]
  abel

theorem difference' (h : TransportEquation B ν v F u I) (h' : TransportEquation B ν' v' F' u' I)
    (hB : IsTransport B)
    (hv : ∀ t ∈ I, ContDiff ℝ 1 (v t)) (hv' : ∀ t ∈ I, ContDiff ℝ 1 (v' t))
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t)) (hu' : ∀ t ∈ I, ContDiff ℝ 2 (u' t)) :
    TransportEquation B ν v (fun t x =>
      F t x - F' t x - B (v t - v' t) (u' t) x + (ν t - ν' t) • coordLaplacian (u' t) x)
      (fun t x => u t x - u' t x) I := by
  refine (h.sub (h'.change_coeff hB ν hv hv') hB hu hu').congr_F
    (fun t _ => funext fun x => ?_)
  dsimp
  abel

theorem difference (h : TransportEquation B ν v F u I) (h' : TransportEquation B ν v' F' u' I)
    (hB : IsTransport B)
    (hv : ∀ t ∈ I, ContDiff ℝ 1 (v t)) (hv' : ∀ t ∈ I, ContDiff ℝ 1 (v' t))
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t)) (hu' : ∀ t ∈ I, ContDiff ℝ 2 (u' t)) :
    TransportEquation B ν v (fun t x => F t x - F' t x - B (v t - v' t) (u' t) x)
      (fun t x => u t x - u' t x) I := by
  simpa only [sub_self, zero_smul, add_zero] using h.difference' h' hB hv hv' hu hu'

end TransportEquation

theorem IsTransport.rhs {L : ℝ} {k i j : ℕ∞ω} (h : IsTransport B)
    (hL : 0 < L) (hn : BRCOn ν I) (hv : CxRPer i L v I)
    (hu : CxRPer j L u I) (hF : CxRPer k L F I)
    (hi : k + 1 ≤ i) (hj : k + 2 ≤ j) (hk : k ≤ ∞ := by per_order) :
    CxRPer k L (fun t x => ν t • coordLaplacian (u t) x - B (v t) (u t) x + F t x) I :=
  let ha := (hu.lin hL (.coordLaplacian 𝕜) hj hk).smul_time hn hL
  let hb := hv.bil hu hL h.bucBil hi ((add_le_add_right (by decide) k).trans hj) hk
  (ha.sub hb hL).add hF hL

/-! ## Specializations -/

variable {v v' : ℝ → R3 → V 3 𝕜}

variable {F F' u u' : ℝ → R3 → V 3 𝕜}

namespace VorticityEquation

theorem congr_F (h : VorticityEquation ν v F u I) (hF : EqOn F' F I) :
    VorticityEquation ν v F' u I := h.trEq.congr_F hF

theorem zero : VorticityEquation ν v 0 0 I := TransportEquation.zero .lieTwo

theorem const_smul (h : VorticityEquation ν v F u I) (c : 𝕜) :
    VorticityEquation ν v (fun t x => c • F t x) (fun t x => c • u t x) I :=
  h.trEq.const_smul .lieTwo c

theorem const_smul_hom (h : VorticityEquation ν v 0 u I) (c : 𝕜) :
    VorticityEquation ν v 0 (fun t x => c • u t x) I :=
  (h.const_smul c).congr_F (fun _ _ => funext fun _ => (smul_zero c).symm)

theorem add (h : VorticityEquation ν v F u I) (h' : VorticityEquation ν v F' u' I)
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t)) (hu' : ∀ t ∈ I, ContDiff ℝ 2 (u' t)) :
    VorticityEquation ν v (fun t x => F t x + F' t x) (fun t x => u t x + u' t x) I :=
  h.trEq.add h'.trEq .lieTwo hu hu'

theorem add_hom (h : VorticityEquation ν v 0 u I) (h' : VorticityEquation ν v 0 u' I)
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t)) (hu' : ∀ t ∈ I, ContDiff ℝ 2 (u' t)) :
    VorticityEquation ν v 0 (fun t x => u t x + u' t x) I :=
  (h.add h' hu hu').congr_F (fun _ _ => funext fun _ => (add_zero 0).symm)

theorem sub (h : VorticityEquation ν v F u I) (h' : VorticityEquation ν v F' u' I)
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t)) (hu' : ∀ t ∈ I, ContDiff ℝ 2 (u' t)) :
    VorticityEquation ν v (fun t x => F t x - F' t x) (fun t x => u t x - u' t x) I :=
  h.trEq.sub h'.trEq .lieTwo hu hu'

theorem sub_hom (h : VorticityEquation ν v 0 u I) (h' : VorticityEquation ν v 0 u' I)
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t)) (hu' : ∀ t ∈ I, ContDiff ℝ 2 (u' t)) :
    VorticityEquation ν v 0 (fun t x => u t x - u' t x) I :=
  (h.sub h' hu hu').congr_F (fun _ _ => funext fun _ => (sub_zero 0).symm)

theorem difference (h : VorticityEquation ν v F u I) (h' : VorticityEquation ν v' F' u' I)
    (hv : ∀ t ∈ I, ContDiff ℝ 1 (v t)) (hv' : ∀ t ∈ I, ContDiff ℝ 1 (v' t))
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t)) (hu' : ∀ t ∈ I, ContDiff ℝ 2 (u' t)) :
    VorticityEquation ν v (fun t x => F t x - F' t x - lieTwo (v t - v' t) (u' t) x)
      (fun t x => u t x - u' t x) I :=
  h.trEq.difference h'.trEq .lieTwo hv hv' hu hu'

end VorticityEquation

end

/-! ## Exterior derivative -/

section

variable {𝕜 : Type} [RCLike 𝕜] {a b L : ℝ} {ν : ℝ → 𝕜}

/-- Transport-diffusion equations pass to the image under a first-order intertwiner of
the transport operators. We use three spare derivatives on the unknown itself, and
bounded, right-continuous coefficients to justify taking derivatives. -/
theorem TransportEquation.intertwine {d : ℕ} {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
    {D : (V d → E) → V d → G} {A : Fin d → E →L[𝕜] G} {C : ℝ}
    {v : ℝ → V d → V d 𝕜} {F w : ℝ → V d → E}
    {B : (V d → V d 𝕜) → (V d → E) → V d → E}
    {B' : (V d → V d 𝕜) → (V d → G) → V d → G}
    (h : TransportEquation B ν v F w (Icc a b)) (hL : 0 < L) (hν : BRCOn ν (Icc a b))
    (hv : CxRPer 2 L v (Icc a b)) (hF : CxRPer 1 L F (Icc a b)) (hw : CxPer 3 L w (Icc a b))
    (hB : IsTransport B) (hD : IsDiffOp D A C)
    (hint : ∀ {u f x}, ContDiffAt ℝ 2 u x → ContDiffAt ℝ 2 f x → D (B u f) x = B' u (D f) x) :
    TransportEquation B' ν v (fun t => D (F t)) (fun t => D (w t)) (Icc a b) := by
  have hr := hB.rhs hL hν hv (hw.cxRPer hL isCompact_Icc) hF le_rfl le_rfl
  refine (HasDtR.lin h.hasDtR hL (IsDiffOp.bucLin hD)
    (hw.of_le (by decide)) hr).congr (eqOn_refl ..) ?_
  intro t ht
  funext x
  obtain ⟨_, hB⟩ := hB
  have h₁ := (hv.slice t ht).smooth.contDiffAt (x := x)
  have h₃ := (hw.slice t ht).smooth.contDiffAt (x := x)
  have h₂ := h₃.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  have hl : DifferentiableAt ℝ (fun y => ν t • coordLaplacian (w t) y) x :=
    ((contDiffAt_coordLaplacian h₃ le_rfl).differentiableAt one_ne_zero).const_smul (ν t)
  have hb := (contDiffAt_trAdv (hu := h₁) hB h₂ le_rfl).differentiableAt one_ne_zero
  dsimp only
  rw [hD.add (hl.fun_sub hb) ((hF.slice t ht).smooth.differentiable one_ne_zero x),
    hD.sub hl hb, hD.const_smul, hD.coordLaplacian_comm h₃, hint h₁ h₂]

variable {v : ℝ → R3 → V 3 𝕜}

/-- Gradient takes the passive scalar equation to the impulse equation. -/
theorem Passive.grad {F w : ℝ → R3 → 𝕜} (hL : 0 < L) (hν : BRCOn ν (Icc a b))
    (hv : CxRPer 2 L v (Icc a b)) (hF : CxRPer 1 L F (Icc a b)) (hw : CxPer 3 L w (Icc a b))
    (h : Passive ν v F w (Icc a b)) :
    Impulses ν v (fun t => grad (F t)) (fun t => grad (w t)) (Icc a b) :=
  h.trEq.intertwine hL hν hv hF hw .advect grad_op
    (fun hu hf => (lieOne_grad (hu.differentiableAt (by decide)) hf).symm)

/-- Curl takes the impulse equation to the vorticity equation. -/
theorem Impulses.curl {F w : ℝ → R3 → V 3 𝕜} (hL : 0 < L) (hν : BRCOn ν (Icc a b))
    (hv : CxRPer 2 L v (Icc a b)) (hF : CxRPer 1 L F (Icc a b)) (hw : CxPer 3 L w (Icc a b))
    (h : Impulses ν v F w (Icc a b)) :
    VorticityEquation ν v (fun t => curl (F t)) (fun t => curl (w t)) (Icc a b) :=
  h.trEq.intertwine hL hν hv hF hw .lieOne curl_op curl_lieOne

end

/-! ## Chamber velocity

The chamber operator `bs` (locally Biot–Savart) on BUC, yielding the regularity of `induced`.
-/

variable {𝕜 : Type} [RCLike 𝕜]

theorem chamber_biotSavart_shift (L : ℝ) (f : R3 → V 3 𝕜) (a x : R3) :
    biotSavart L (fun y => f (a + y)) x = biotSavart L f (a + x) := by
  simpa [biotSavart_eq_conv, kconv] using integral_add_left_eq_self (μ := volume)
    (fun y => bsKernel L (a + x - y) (f y)) a

/-- Uniform constant at every order, for the chamber Biot–Savart operator. -/
def chamberBSC : ℝ := shellC 3 * newtonC

variable [KernelTheory] {L : ℝ} {k : ℕ}

theorem chamberBSC_pos : 0 < chamberBSC := mul_pos shellC_pos newtonC_pos

theorem BUCLin.biotSavart (hL : 0 < L) : BUCLin 𝕜 0 (biotSavart (𝕜 := 𝕜) L) where
  shift := chamber_biotSavart_shift L
  lifts _ := ⟨BUC.liftCLM
    { toFun := fun f => PotentialTheory.BiotSavart.biotSavart L ⇑f
      map_add' := fun f g => biotSavart_add f.continuous g.continuous (.inl hL)
      map_smul' := fun c f => biotSavart_smul c ⇑f L }
    _ (fun f => JetBoundOn.biotSavart f.jetOn hL)
      (fun f => chamber_biotSavart_shift L ⇑f), fun _ => rfl⟩

def BUC.bsCLM (hL : 0 < L) :
    BUC k R3 (V 3 𝕜) →L[𝕜] BUC k R3 (V 3 𝕜) := (BUCLin.biotSavart hL).lift k

@[simp] theorem BUC.coe_bsCLM (hL : 0 < L) (f : BUC k R3 (V 3 𝕜)) :
    ⇑(bsCLM hL f) = biotSavart L ⇑f := rfl

theorem BUC.norm_bsCLM_apply_le (hL : 0 < L) (f : BUC k R3 (V 3 𝕜)) :
    ‖bsCLM hL f‖ ≤ chamberBSC * L * ‖f‖ := BUC.norm_le_iff.mpr (JetBoundOn.biotSavart f.jetOn hL)

theorem SpatiallyPeriodic.bcNorm_biotSavart_le {f : R3 → V 3 𝕜}
    (hf : SpatiallyPeriodic k L f) (hL : 0 < L) :
    bcNorm k (biotSavart L f) ≤ chamberBSC * L * bcNorm k f :=
  BUC.norm_bsCLM_apply_le hL (hf.buc hL)

variable {j : ℕ∞ω} {H w : ℝ → R3 → V 3 𝕜} {I : Set ℝ}

theorem SpatiallyPeriodic.biotSavart {f : R3 → V 3 𝕜} (hf : SpatiallyPeriodic j L f) (hL : 0 < L)
    (hj : j ≤ ∞ := by per_order) : SpatiallyPeriodic j L (biotSavart L f) :=
  hf.lin0 hL (BUCLin.biotSavart hL) hj

theorem CxPer.biotSavart (hw : CxPer j L w I) (hL : 0 < L)
    (hj : j ≤ ∞ := by per_order) : CxPer j L (fun t => biotSavart L (w t)) I :=
  hw.lin0 hL (BUCLin.biotSavart hL) hj

theorem CxPer.induced (hH : CxPer j L H I) (hw : CxPer j L w I)
    (hL : 0 < L) (hj : j ≤ ∞ := by per_order) :
    CxPer j L (Vorticity.induced L H w) I :=
  hH.add (hw.biotSavart hL hj)

theorem CxRPer.biotSavart (hw : CxRPer j L w I) (hL : 0 < L)
    (hj : j ≤ ∞ := by per_order) : CxRPer j L (fun t => biotSavart L (w t)) I :=
  hw.lin0 hL (BUCLin.biotSavart hL) hj

theorem CxRPer.induced (hH : CxRPer j L H I) (hw : CxRPer j L w I)
    (hL : 0 < L) (hj : j ≤ ∞ := by per_order) :
    CxRPer j L (Vorticity.induced L H w) I :=
  hH.add (hw.biotSavart hL hj) hL

theorem CxRPer.induced_of_cxPer (hH : CxRPer j L H I) (hw : CxPer j L w I)
    (hL : 0 < L) (hI : IsCompact I) (hj : j ≤ ∞ := by per_order) :
    CxRPer j L (Vorticity.induced L H w) I :=
  hH.induced (hw.cxRPer hL hI) hL hj

theorem MeasPer.biotSavart (hw : MeasPer k L w I) (hL : 0 < L) (hI : MeasurableSet I) :
    MeasPer k L (fun t => biotSavart L (w t)) I :=
  hw.lin hL hI (BUCLin.biotSavart hL) (le_refl _)

theorem MeasPer.induced (hH : MeasPer k L H I) (hw : MeasPer k L w I)
    (hL : 0 < L) (hI : MeasurableSet I) :
    MeasPer k L (Vorticity.induced L H w) I :=
  hH.add (hw.biotSavart hL hI) hL

variable {σ : ℝ → 𝕜}

theorem CxRPer.inducedSpeed (hH : CxRPer j L H I) (hw : CxRPer j L w I)
    (hL : 0 < L) (hs : BRCOn σ I) (hj : j ≤ ∞ := by per_order) :
    CxRPer j L (Vorticity.inducedSpeed L σ H w) I :=
  hH.add ((hw.biotSavart hL hj).smul_time hs hL) hL

theorem MeasPer.inducedSpeed (hH : MeasPer k L H I) (hw : MeasPer k L w I)
    (hL : 0 < L) (hs : HistOn σ I) (hI : MeasurableSet I) :
    MeasPer k L (Vorticity.inducedSpeed L σ H w) I :=
  hH.add ((hw.biotSavart hL hI).smul_time hs hL) hL

end Vorticity

end

end OAI.Analysis.IncompressibleFlow
