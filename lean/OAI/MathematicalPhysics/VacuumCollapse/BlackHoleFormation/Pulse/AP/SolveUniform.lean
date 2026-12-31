module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveBoxLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StrongNear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinFiber

/-!
# Compact uniformity on the spin bundle

Transfer eventual assertions through neighborhoods of a compact
footprint to a single collar. Use positive dilation equivariance;
the compactness test is on unit spinors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section Uniform

variable {Y ι : Type*} [TopologicalSpace Y]
  {K : Set Y} {l : Filter ι}

lemma uniform_spin {S : Set (ℝ × ℝ)} {P : ι → Y → Pt → Prop}
    (hK : IsCompact K) (hS : IsCompact S)
    (h : ∀ x ∈ K ×ˢ S ×ˢ {u : Q | u ≠ 0}, ∀ᶠ z in l ×ˢ 𝓝 x,
      ∀ r : ℝ, 0 < r → P z.1 z.2.1 (Pt.turn r z.2.2)) :
    ∃ V ∈ 𝓝ˢ S, ∀ᶠ y in l ×ˢ 𝓝ˢ K, ∀ p ∈ V ×ˢ {u : Q | u ≠ 0}, P y.1 y.2 p := by
  let U := {u | qsq u = 1}
  have hU : IsCompact U := isCompact_qsq
  have H : ∀ᶠ z in (l ×ˢ 𝓝ˢ K) ×ˢ 𝓝ˢ S ×ˢ 𝓝ˢ U,
      ∀ r : ℝ, 0 < r → P z.1.1 z.1.2 (Pt.turn r z.2) := by
    have H' : ∀ᶠ z in l ×ˢ 𝓝ˢ K ×ˢ 𝓝ˢ S ×ˢ 𝓝ˢ U,
        ∀ r : ℝ, 0 < r → P z.1 z.2.1 (Pt.turn r z.2.2) := by
      rw [← hS.nhdsSet_prod_eq hU, ← hK.nhdsSet_prod_eq (hS.prod hU)]
      exact (hK.prod (hS.prod hU)).mem_prod_nhdsSet_of_forall fun x hx =>
        h x ⟨hx.1, hx.2.1, ne_zero_of_qsq hx.2.2⟩
    exact tendsto_prodAssoc.eventually H'
  obtain ⟨A, hA, W, hW, e⟩ := eventually_prod_iff.mp H
  obtain ⟨V, hV, T, hT, d⟩ := eventually_prod_iff.mp hW
  refine ⟨{x | V x}, hV, hA.mono ?_⟩
  intro y hy p hp
  obtain ⟨r, hr, mem⟩ := exists_smul_qsq_real hp.2
  have h₁ := e hy (d hp.1 (hT.self_of_nhdsSet _ mem)) _ (inv_pos.mpr hr)
  simpa only [Pt.turn, Pt.u, Complex.ofReal_inv,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne')] using h₁

lemma Box.Tidy.uniform {B : Box} (hB : B.Tidy)
    {P : ι → Y → Pt → Prop} (hK : IsCompact K)
    (h : ∀ x ∈ K ×ˢ B.set, ∀ᶠ z in l ×ˢ 𝓝 x,
      ∀ r : ℝ, 0 < r → P z.1 z.2.1 (z.2.2.turn r)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ y in l ×ˢ 𝓝ˢ K, ∀ p ∈ (B.fatten δ).set, P y.1 y.2 p := by
  rw [B.set_eq] at h
  obtain ⟨V, hV, h⟩ := uniform_spin hK hB.compact h
  filter_upwards [hB.collar hV] with δ hδ
  rw [Box.set_eq]
  exact h.mono fun _ hy p hp => hy p ⟨hδ hp.1, hp.2⟩

lemma Box.Tidy.uniform_fixed {B : Box} (hB : B.Tidy)
    {P : Y → Pt → Prop} (hK : IsCompact K)
    (h : ∀ x ∈ K ×ˢ B.set, ∀ᶠ y in 𝓝 x, ∀ r : ℝ, 0 < r → P y.1 (y.2.turn r)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ y in 𝓝ˢ K, ∀ p ∈ (B.fatten δ).set, P y p :=
  (hB.uniform (P := fun _ => P) (l := pure ()) hK
    (fun x hx => tendsto_snd.eventually (h x hx))).mono
      fun _ hy => (tendsto_const_pure.prodMk tendsto_id).eventually hy

end Uniform

/-- Invariance under positive dilation of the spinor. -/
def RadialSpin {α : Sort*} (f : Pt → α) : Prop :=
  ∀ p : Pt, p.u ≠ 0 → ∀ r : ℝ, 0 < r → f (p.turn r) = f p

lemma IsInv.radialSpin {α : Sort*} {f : Pt → α} (h : IsInv f) : RadialSpin f :=
  fun p hp r hr => h p hp _ (by exact_mod_cast hr.ne')

section Joint
open SmoothBranching SmoothBranching.Extensions
variable {Y E ι : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω} {y : Y} {p : Pt} {r : ℝ}

private def invTurn (r : ℝ) (z : Y × Pt) : Y × Pt :=
  (z.1, z.2.turn ((r⁻¹ : ℝ) : ℂ))

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
private lemma invTurn_eq (hr : 0 < r) :
    invTurn r (y, p.turn r) = (y, p) := by
  have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [invTurn, Pt.turn, Pt.u, inv_smul_smul₀ h, -Complex.coe_smul]

private lemma cd_invTurn : ContDiffAt ℝ n (invTurn r) (y, p.turn r) :=
  contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (contDiffAt_snd.snd.const_smul ((r⁻¹ : ℝ) : ℂ)))

omit [NormedSpace ℝ Y] in
private lemma nzt (hp : p.u ≠ 0) (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (y, p.turn r), z.2.u ≠ 0 :=
  continuousAt_snd.snd.eventually_ne (smul_ne_zero (by exact_mod_cast hr.ne') hp)

lemma contDiffAt_joint_turn {f : Y × Pt → E}
    (cd : ContDiffAt ℝ n f (y, p))
    (rf : ∀ᶠ y' in 𝓝 y, RadialSpin (fun q => f (y', q)))
    (hp : p.u ≠ 0) (hr : 0 < r) :
    ContDiffAt ℝ n f (y, p.turn r) := by
  rw [← invTurn_eq hr] at cd
  refine (cd.comp _ cd_invTurn).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually rf, nzt hp hr] with z rf nz
  exact (rf _ nz _ (inv_pos.mpr hr)).symm

lemma tendsCAt_joint_turn {f : ι → Y × Pt → E} {f₀ : Y × Pt → E} {l : Filter ι}
    (t : TendsCAt n l f f₀ (y, p))
    (rf : ∀ᶠ y' in l ×ˢ 𝓝 y, RadialSpin (fun q => f y'.1 (y'.2, q)))
    (rf₀ : ∀ᶠ y' in 𝓝 y, RadialSpin (fun q => f₀ (y', q)))
    (hp : p.u ≠ 0) (hr : 0 < r) :
    TendsCAt n l f f₀ (y, p.turn r) := by
  rw [← invTurn_eq hr] at t
  refine (cd_invTurn.tendsCAt.andThen t).congr ?_ ?_
  · filter_upwards [(tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)).eventually rf,
      tendsto_snd.eventually (nzt hp hr)] with z rf nz
    exact rf _ nz _ (inv_pos.mpr hr)
  · filter_upwards [continuousAt_fst.eventually rf₀, nzt hp hr] with z rf nz
    exact rf _ nz _ (inv_pos.mpr hr)

end Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
