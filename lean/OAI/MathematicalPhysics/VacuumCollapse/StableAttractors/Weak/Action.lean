module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import Mathlib.MeasureTheory.Integral.Bochner.Set -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Finite-order estimates and smooth action of weak distributions

We present ordinary distributions as linear actions on test functions,
continuous in the sense that on any test compactum some finite-order
estimate holds (`Action`). Pointwise boundedness of such functionals
implies equicontinuity. Consequently weak representatives give such
actions, with finite-order estimates uniform even before taking the limit.

Families (`ParamAction`) act smoothly on smoothly varying tests.
This also applies to a single distribution acting on a family of tests,
a convenience in many integral formulae.

This file presents a small API; see also the implementation file
`Weak/Bounds`, including further tools.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false
set_option linter.unusedSectionVars false -- standard finite dimensional setting throughout

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology
open Internal -- internal

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FDReal W]
variable {D S : Set E} {A : Type}

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {L : A → (E → V) → W}

/-- Uniform boundedness principle on test functions. -/
theorem equibounded
    (h : ∀ a, Action D (L a))
    (hb : ∀ ⦃φ⦄, Test D φ → ∃ C, ∀ a, ‖L a φ‖ ≤ C)
    (hc : IsCompact S) (hs : S ⊆ D) :
    Equibounded S L := /-impl-/
  uniform_bound h hc hs (fun _ t => hb (t.mono hs))

theorem Action.mono {T : (E → V) → W} (h : Action D T) (hs : S ⊆ D) :
    Action S T := /-impl-/
  ⟨h.toTestLinear.mono hs, fun c d => h.bd c (d.trans hs)⟩

theorem action_of_tendsto {F : ℕ → (E → V) → W} {T : (E → V) → W}
    (h : ∀ n, Action D (F n))
    (ht : ∀ ⦃φ⦄, Test D φ → Tendsto (fun n => F n φ) atTop (𝓝 (T φ))) :
    Action D T := /-impl-/
  (limit_bound h ht).1

end

variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {s : Set P}

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {L : A → P → (E → V) → W} {φ : P × E → V}
include κ

/-- Action derivatives are actions. -/
theorem ParamAction.pds (h : ParamAction s D L) (hs : IsOpen s) (w : List κ) :
    ParamAction s D (fun a p φ => StableAttractors.pds w (fun q => L a q φ) p) := /-impl-/ by
  induction w with
  | nil => exact h
  | cons i _ ih => exact ih.pd hs i

/-- Smooth action on moving tests (also with an auxiliary family index). -/
theorem ParamAction.test_family (h : ParamAction s D L) (hs : IsOpen s)
    (hφ : TestFamily s D φ) :
    UniformOn s (fun a p => L a p (fun y => φ (p, y))) := /-impl-/ by
  refine ⟨smooth_act h hs hφ, fun c r w => ?_⟩
  obtain ⟨S, k, d, g⟩ := hφ.localize
  obtain ⟨m, C, _, b⟩ := act_bound h hs c r k d w
  obtain ⟨B, _, jet⟩ := g.jet_bound hs c r m w.length
  exact ⟨C * B, fun a p hp => b g a p hp fun v hv => jet v hv p hp⟩

theorem ParamAction.pd_test (h : ParamAction s D L) (hs : IsOpen s)
    (hφ : TestFamily s D φ) (a : A) {p} (hp : p ∈ s) (i : κ) :
    StableAttractors.pd i (fun q => L a q (fun y => φ (q, y))) p =
      StableAttractors.pd i (fun q => L a q (fun y => φ (p, y))) p +
        L a p (fun y => StableAttractors.pd i (fun q => φ (q, y)) p) := /-impl-/
  pd_act h hs hφ a hp i

variable {T : (E → V) → W}

theorem Action.smooth_test (h : Action D T) (hs : IsOpen s) (hφ : TestFamily s D φ) :
    COn ⊤ (fun p => T (fun y => φ (p, y))) s := /-impl-/
  smooth_act h.constFamily hs hφ ()

theorem Action.pd_test (h : Action D T) (hs : IsOpen s) (hφ : TestFamily s D φ)
    {p} (hp : p ∈ s) (i : κ) :
    pd i (fun q => T (fun y => φ (q, y))) p = T (fun y => pd i (fun q => φ (q, y)) p) := /-impl-/ by
  simpa only [pd_const, zero_add] using h.constFamily.pd_test hs hφ () hp i

theorem Action.pds_test (h : Action D T) (hs : IsOpen s) (hφ : TestFamily s D φ)
    {p} (hp : p ∈ s) (w : List κ) :
    pds w (fun q => T (fun y => φ (q, y))) p = T (cut φ w p) := /-impl-/ by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    rw [pds_cons]
    have e := pd_congr i (eventually_of_mem (hs.mem_nhds hp) (fun _ => ih))
    exact e.trans (h.pd_test hs (hφ.cut hs w) hp i)

variable [MeasureSpace P] [BorelSpace P] [IsAxesVolume P]

theorem Action.integral_test (h : Action D T)
    (hφ : Test (Set.univ ×ˢ D) φ) :
    (∫ p, T (fun y => φ (p, y))) = T (fun y => ∫ p, φ (p, y)) := /-impl-/ by
  have := IsAxesVolume.haar P
  have k : IsCompact (tsupport φ) := hφ.compact
  have g : TestFamily Set.univ D φ :=
    ⟨fun _ _ => hφ.smooth.contDiffAt, _, k.image continuous_snd,
      Set.image_subset_iff.mpr (fun _ hz => (hφ.supp hz).2),
      fun p _ y hy => ⟨(p, y), subset_tsupport _ hy, rfl⟩⟩
  let R := Prod.fst '' tsupport φ
  have z p (hp : p ∉ R) y : φ (p, y) = 0 :=
    by_contra fun hy => hp ⟨(p, y), subset_tsupport _ hy, rfl⟩
  have zT p (hp : p ∉ R) : T (fun y => φ (p, y)) = 0 :=
    (congrArg T (funext (z p hp))).trans h.toTestLinear.zero
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zT,
    h.integral_compact isOpen_univ g (k.image continuous_fst) (Set.subset_univ _)]
  exact congrArg T (funext fun y =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => z p hp y)

end

/-! ### Actions and estimates from representatives -/

variable [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]

theorem action_probe {f : E → W} (hf : COn ⊤ f D) : Action D (probe f) := /-impl-/
  (action_opProbe hf).pull (ContinuousLinearMap.lsmul ℝ ℝ)

theorem Valid.equibounded {u : 𝒲 (E → W)} (h : Valid D u)
    (hc : IsCompact S) (hs : S ⊆ D) :
    Equibounded S (fun n => probe (seq u n)) := /-impl-/
  (limit_bound (fun n => action_probe (@h.smooth ⟨n⟩))
    (fun _ => h.pair_tendsto)).2 hc hs

theorem Valid.action {u : 𝒲 (E → W)} (h : Valid D u) :
    Action D (pair u) := /-impl-/
  action_of_tendsto
    (fun n => action_probe (@h.smooth ⟨n⟩)) (fun _ => h.pair_tendsto)

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]

theorem Valid.opAction {u : 𝒲 (E → V)} (h : Valid D u) :
    Action D (opPair (W := W) u) := /-impl-/
  action_of_tendsto
    (fun n => action_opProbe (@h.smooth ⟨n⟩)) (fun _ => h.opPair_tendsto)

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FDReal V]

theorem Valid.cAction {u : 𝒲 (E → V)} (h : Valid D u) :
    Action D (cPair u) := /-impl-/
  h.opAction.pull (ContinuousLinearMap.lsmul ℝ ℂ)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
